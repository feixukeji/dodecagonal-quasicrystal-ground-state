"""Exact real arithmetic in towers of square roots over Q.

A number is a dictionary {frozenset(root indices): Fraction}.  Root number i is the
positive square root of RADICANDS[i], and RADICANDS[i] only involves roots with smaller
index.  The zero test is exact (see is_zero).  Interval arithmetic (Arb, through
python-flint) is only used to prove that a number is *not* zero and to find the sign of
numbers already known to be non-zero.
"""
from fractions import Fraction
from flint import arb, fmpq, ctx

ctx.prec = 200
RADICANDS = []          # radicand of the i-th square root
_RAD_INDEX = {}
_RAD_BALL = {}


class X:
    __slots__ = ('t',)

    def __init__(self, t=None):
        self.t = {k: v for k, v in (t or {}).items() if v != 0}

    @staticmethod
    def of(v):
        if isinstance(v, X):
            return v
        return X({frozenset(): Fraction(v)})

    def __add__(self, o):
        o = X.of(o)
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return X(r)
    __radd__ = __add__

    def __neg__(self):
        return X({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-X.of(o))

    def __rsub__(self, o):
        return X.of(o) + (-self)

    def __mul__(self, o):
        o = X.of(o)
        r = X()
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                common = k1 & k2
                term = X({k1 ^ k2: v1 * v2})
                for i in sorted(common, reverse=True):
                    term = term * RADICANDS[i]
                r = r + term
        return r
    __rmul__ = __mul__

    def top(self):
        return max((i for k in self.t for i in k), default=None)

    def split(self, i):
        """self = a + b*sqrt(RADICANDS[i]) with a, b free of root i."""
        a = {k: v for k, v in self.t.items() if i not in k}
        b = {k - {i}: v for k, v in self.t.items() if i in k}
        return X(a), X(b)

    def ball(self):
        s = arb(0)
        for k, v in self.t.items():
            term = arb(fmpq(v.numerator, v.denominator))
            for i in k:
                term *= rad_ball(i)
            s += term
        return s

    def is_zero(self):
        if not self.t:
            return True
        b_ = self.ball()
        if b_ > 0 or b_ < 0:          # the ball excludes 0: proved non-zero
            return False
        i = self.top()
        if i is None:
            return False              # a non-zero rational number
        a, b = self.split(i)
        if b.is_zero():
            return a.is_zero()
        if not (a * a - b * b * RADICANDS[i]).is_zero():
            return False
        # a^2 = b^2 c with b != 0 and c > 0, hence a != 0, and
        # a + b sqrt(c) = 0 if and only if sign(a) = -sign(b).
        return a.sign() == -b.sign()

    def sign(self):
        """-1, 0 or 1."""
        if self.is_zero():
            return 0
        prec = ctx.prec
        try:
            while True:
                b_ = self.ball()
                if b_ > 0:
                    return 1
                if b_ < 0:
                    return -1
                ctx.prec *= 2
                _RAD_BALL.clear()
                assert ctx.prec < 100000
        finally:
            ctx.prec = prec
            _RAD_BALL.clear()

    def inv(self):
        assert not self.is_zero()
        i = self.top()
        if i is None:
            return X.of(1 / self.t[frozenset()])
        a, b = self.split(i)
        if b.is_zero():
            return a.inv()
        n = a * a - b * b * RADICANDS[i]
        if n.is_zero():               # sqrt(c) lies in the smaller field: self = 2a
            return (a * 2).inv()
        return (a - b * X({frozenset([i]): Fraction(1)})) * n.inv()

    def __truediv__(self, o):
        return self * X.of(o).inv()

    def eq(self, o):
        return (self - o).is_zero()


def rad_ball(i):
    if i not in _RAD_BALL:
        _RAD_BALL[i] = RADICANDS[i].ball().sqrt()
    return _RAD_BALL[i]


def sqrt(c):
    """Square root of a non-negative number."""
    c = X.of(c)
    s = c.sign()
    assert s >= 0, 'square root of a negative number'
    if s == 0:
        return X()
    key = frozenset((tuple(sorted(k)), v) for k, v in c.t.items())
    if key not in _RAD_INDEX:
        _RAD_INDEX[key] = len(RADICANDS)
        RADICANDS.append(c)
    return X({frozenset([_RAD_INDEX[key]]): Fraction(1)})


SQRT3 = sqrt(3)
