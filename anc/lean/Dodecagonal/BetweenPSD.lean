import Dodecagonal.BetweenPts

/-! # Positivity of the one-dimensional certificate (generated case list) -/

namespace Dodecagonal.Between
open Real

/-- A symmetric `3 × 3` matrix that is entrywise `ε`-close to a rational matrix `R` with
`R - 3ε` positive (leading minors) is positive semidefinite. -/
lemma psd3 {A B C D E F ε : ℝ} (h1 : 0 < A - 3 * ε) (h2 : 0 < (A - 3 * ε) * (B - 3 * ε) - D ^ 2)
    (h3 : 0 ≤ (A - 3 * ε) * ((B - 3 * ε) * (C - 3 * ε) - F ^ 2) - D * (D * (C - 3 * ε) - E * F)
      + E * (D * F - (B - 3 * ε) * E))
    {a b c d e f : ℝ} (ha : |a - A| ≤ ε) (hb : |b - B| ≤ ε) (hc : |c - C| ≤ ε) (hd : |d - D| ≤ ε)
    (he : |e - E| ≤ ε) (hf : |f - F| ≤ ε) (x y z : ℝ) :
    0 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z) := by
  rw [abs_le] at *
  generalize hA : A - 3 * ε = A' at *
  generalize hB : B - 3 * ε = B' at *
  generalize hC : C - 3 * ε = C' at *
  have key : 0 ≤ A' * x ^ 2 + B' * y ^ 2 + C' * z ^ 2 + 2 * D * (x * y) + 2 * E * (x * z)
      + 2 * F * (y * z) := by
    have h4 : 0 < A' * (A' * B' - D ^ 2) := mul_pos h1 h2
    refine nonneg_of_mul_nonneg_right (a := A' * (A' * B' - D ^ 2)) ?_ h4
    have : A' * (A' * B' - D ^ 2) * (A' * x ^ 2 + B' * y ^ 2 + C' * z ^ 2 + 2 * D * (x * y)
        + 2 * E * (x * z) + 2 * F * (y * z)) = (A' * B' - D ^ 2) * (A' * x + D * y + E * z) ^ 2
        + ((A' * B' - D ^ 2) * y + (A' * F - D * E) * z) ^ 2
        + A' * (A' * (B' * C' - F ^ 2) - D * (D * C' - E * F) + E * (D * F - B' * E)) * z ^ 2 := by
      ring
    rw [this]
    have := mul_nonneg h1.le h3
    positivity
  have hε : 0 ≤ ε := by linarith [ha.1, ha.2]
  have offd : ∀ u v g G : ℝ, -ε ≤ g - G ∧ g - G ≤ ε → -(ε * (u ^ 2 + v ^ 2)) ≤ 2 * (g - G) * (u * v) := by
    intro u v g G hg
    have h5 : |2 * (g - G) * (u * v)| ≤ ε * (u ^ 2 + v ^ 2) := by
      have h6 : |g - G| ≤ ε := abs_le.2 hg
      have h7 : 2 * |u * v| ≤ u ^ 2 + v ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg (u * v), abs_nonneg (g - G), mul_le_mul h6 h7 (by positivity) hε]
    linarith [neg_abs_le (2 * (g - G) * (u * v))]
  have o1 := offd x y d D hd
  have o2 := offd x z e E he
  have o3 := offd y z f F hf
  have d1 : -(ε * x ^ 2) ≤ (a - A) * x ^ 2 := by nlinarith [sq_nonneg x, ha.1]
  have d2 : -(ε * y ^ 2) ≤ (b - B) * y ^ 2 := by nlinarith [sq_nonneg y, hb.1]
  have d3 : -(ε * z ^ 2) ≤ (c - C) * z ^ 2 := by nlinarith [sq_nonneg z, hc.1]
  subst hA hB hC
  nlinarith [key, o1, o2, o3, d1, d2, d3]

lemma psd2 {B C F ε : ℝ} (h1 : 0 < B - 3 * ε) (h3 : 0 ≤ (B - 3 * ε) * (C - 3 * ε) - F ^ 2)
    {b c f : ℝ} (hb : |b - B| ≤ ε) (hc : |c - C| ≤ ε) (hf : |f - F| ≤ ε) (y z : ℝ) :
    0 ≤ b * y ^ 2 + c * z ^ 2 + 2 * f * (y * z) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hb
  have := psd3 (A := 1 + 3 * ε) (B := B) (C := C) (D := 0) (E := 0) (F := F) (ε := ε) (by linarith)
    (by nlinarith) (by nlinarith) (a := 1 + 3 * ε) (d := 0) (e := 0) (by simpa using hε) hb hc
    (by simpa using hε) (by simpa using hε) hf 0 y z
  linarith

/-- The quadratic form at `t`. -/
noncomputable def form (t x y z : ℝ) : ℝ :=
  gS t * x ^ 2 + gL t * y ^ 2 + (gM t + fD t) / 2 * z ^ 2 + 2 * fC t * (x * y) + 2 * fA t * (x * z)
    + 2 * fB t * (y * z)

noncomputable def gform (t x y z : ℝ) : ℝ :=
  genS t * x ^ 2 + genL t * y ^ 2 + (genM t + genD t) / 2 * z ^ 2 + 2 * genC t * (x * y)
    + 2 * genA t * (x * z) + 2 * genB t * (y * z)

/-- `z ≠ 0` only if short-long pairs exist at `t`, and so on. -/
structure Exist (t x y z : ℝ) : Prop where
  hx : x ≠ 0 → t ≤ 4
  hy : y ≠ 0 → t ≤ 1493 / 100
  hz : z ≠ 0 → 217 / 250 ≤ t ∧ t ≤ 43 / 5

lemma form_0 {x y z : ℝ} (h : Exist (pt 0) x y z) : 0 ≤ form (pt 0) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 0) - fD (pt 0)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_0
  have eA : fA (pt 0) = genA (pt 0) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 0) = genB (pt 0) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 0) = genC (pt 0) + ((-9233/10000 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 0) = genD (pt 0) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 0) = genS (pt 0) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 0) = genL (pt 0) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 0) = genM (pt 0) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 0 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1, (hz h).2]
  refine ⟨?_, fun h => absurd rfl h⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 153043/100000) (C := 214673/100000) (F := 36949/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y

lemma form_1 {x y z : ℝ} (h : Exist (pt 1) x y z) : 0 ≤ form (pt 1) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 1) - fD (pt 1)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_1
  have eA : fA (pt 1) = genA (pt 1) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 1) = genB (pt 1) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 1) = genC (pt 1) + ((-4629/5000 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 1) = genD (pt 1) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 1) = genS (pt 1) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 1) = genL (pt 1) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 1) = genM (pt 1) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 1 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1, (hz h).2]
  refine ⟨?_, fun h => absurd rfl h⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 6107/4000) (C := 214441/100000) (F := 18343/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y

lemma form_2 {x y z : ℝ} (h : Exist (pt 2) x y z) : 0 ≤ form (pt 2) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 2) - fD (pt 2)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_2
  have eA : fA (pt 2) = genA (pt 2) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 2) = genB (pt 2) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 2) = genC (pt 2) + (genD (5 + 2 * √3) - (166/625 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 2) = genD (pt 2) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 2) = genS (pt 2) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 2) = genL (pt 2) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 2) = genM (pt 2) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 2 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1, (hz h).2]
  refine ⟨?_, fun h => absurd rfl h⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 75241/50000) (C := 213061/100000) (F := 28161/20000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y

lemma form_3 {x y z : ℝ} (h : Exist (pt 3) x y z) : 0 ≤ form (pt 3) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 3) - fD (pt 3)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_3
  have eA : fA (pt 3) = genA (pt 3) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 3) = genB (pt 3) + (genB (4 + √3) - (2719/5000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 3) = genC (pt 3) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 3) = genD (pt 3) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 3) = genS (pt 3) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 3) = genL (pt 3) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 3) = genM (pt 3) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 3 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 4167/3125) (B := 202279/100000) (C := 77873/50000) (D := 151487/100000) (E := 125571/100000) (F := 22007/12500) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_4 {x y z : ℝ} (h : Exist (pt 4) x y z) : 0 ≤ form (pt 4) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 4) - fD (pt 4)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_4
  have eA : fA (pt 4) = genA (pt 4) + (genA (3) - (219/500 : ℝ)) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 4) = genB (pt 4) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 4) = genC (pt 4) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 4) = genD (pt 4) + ((8007/10000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 4) = genS (pt 4) + ((143/2500 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 4) = genL (pt 4) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 4) = genM (pt 4) + ((173/500 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 4 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 34763/25000) (B := 202271/100000) (C := 213071/100000) (D := 75739/50000) (E := 167707/100000) (F := 20447/12500) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_5 {x y z : ℝ} (h : Exist (pt 5) x y z) : 0 ≤ form (pt 5) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 5) - fD (pt 5)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_5
  have eA : fA (pt 5) = genA (pt 5) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 5) = genB (pt 5) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 5) = genC (pt 5) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 5) = genD (pt 5) + ((293/2500 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 5) = genS (pt 5) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 5) = genL (pt 5) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 5) = genM (pt 5) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 5 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 13329/10000) (B := 40449/20000) (C := 40391/25000) (D := 151447/100000) (E := 125527/100000) (F := 163539/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_6 {x y z : ℝ} (h : Exist (pt 6) x y z) : 0 ≤ form (pt 6) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 6) - fD (pt 6)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_6
  have eA : fA (pt 6) = genA (pt 6) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 6) = genB (pt 6) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 6) = genC (pt 6) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 6) = genD (pt 6) + ((166/625 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 6) = genS (pt 6) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 6) = genL (pt 6) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 6) = genM (pt 6) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 6 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 66519/50000) (B := 202087/100000) (C := 42197/25000) (D := 151259/100000) (E := 125323/100000) (F := 4083/2500) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_7 {x y z : ℝ} (h : Exist (pt 7) x y z) : 0 ≤ form (pt 7) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 7) - fD (pt 7)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_7
  have eA : fA (pt 7) = genA (pt 7) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 7) = genB (pt 7) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 7) = genC (pt 7) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 7) = genD (pt 7) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 7) = genS (pt 7) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 7) = genL (pt 7) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 7) = genM (pt 7) + ((-91/200 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 7 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 26557/20000) (B := 201927/100000) (C := 132561/100000) (D := 151069/100000) (E := 31279/25000) (F := 1631/1000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_8 {x y z : ℝ} (h : Exist (pt 8) x y z) : 0 ≤ form (pt 8) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 8) - fD (pt 8)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_8
  have eA : fA (pt 8) = genA (pt 8) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 8) = genB (pt 8) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 8) = genC (pt 8) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 8) = genD (pt 8) + (genC (2 - √3) - (1011/1250 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 8) = genS (pt 8) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 8) = genL (pt 8) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 8) = genM (pt 8) + ((1769/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 8 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 16579/12500) (B := 201831/100000) (C := 106659/50000) (D := 30191/20000) (E := 124991/100000) (F := 81483/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_9 {x y z : ℝ} (h : Exist (pt 9) x y z) : 0 ≤ form (pt 9) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 9) - fD (pt 9)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_9
  have eA : fA (pt 9) = genA (pt 9) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 9) = genB (pt 9) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 9) = genC (pt 9) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 9) = genD (pt 9) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 9) = genS (pt 9) + ((-883/5000 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 9) = genL (pt 9) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 9) = genM (pt 9) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 9 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 6847/6250) (B := 198421/100000) (C := 7549/5000) (D := 146899/100000) (E := 6029/5000) (F := 79123/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_10 {x y z : ℝ} (h : Exist (pt 10) x y z) : 0 ≤ form (pt 10) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 10) - fD (pt 10)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_10
  have eA : fA (pt 10) = genA (pt 10) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 10) = genB (pt 10) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 10) = genC (pt 10) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 10) = genD (pt 10) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 10) = genS (pt 10) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 10) = genL (pt 10) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 10) = genM (pt 10) + ((-903/2000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 10 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 7907/6250) (B := 9899/5000) (C := 127861/100000) (D := 1171/800) (E := 12001/10000) (F := 157637/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_11 {x y z : ℝ} (h : Exist (pt 11) x y z) : 0 ≤ form (pt 11) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 11) - fD (pt 11)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_11
  have eA : fA (pt 11) = genA (pt 11) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 11) = genB (pt 11) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 11) = genC (pt 11) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 11) = genD (pt 11) + (genC (2) - (3371/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 11) = genS (pt 11) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 11) = genL (pt 11) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 11) = genM (pt 11) + ((507/2000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 11 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 12601/10000) (B := 39533/20000) (C := 97543/50000) (D := 73/50) (E := 59801/50000) (F := 393/250) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_12 {x y z : ℝ} (h : Exist (pt 12) x y z) : 0 ≤ form (pt 12) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 12) - fD (pt 12)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_12
  have eA : fA (pt 12) = genA (pt 12) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 12) = genB (pt 12) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 12) = genC (pt 12) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 12) = genD (pt 12) + ((4377/10000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 12) = genS (pt 12) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 12) = genL (pt 12) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 12) = genM (pt 12) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 12 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 61719/50000) (B := 196047/100000) (C := 169933/100000) (D := 36019/25000) (E := 117509/100000) (F := 1937/1250) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_13 {x y z : ℝ} (h : Exist (pt 13) x y z) : 0 ≤ form (pt 13) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 13) - fD (pt 13)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_13
  have eA : fA (pt 13) = genA (pt 13) + (genA (4) / 2) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 13) = genB (pt 13) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 13) = genC (pt 13) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 13) = genD (pt 13) + ((1761/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 13) = genS (pt 13) + ((1923/10000 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 13) = genL (pt 13) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 13) = genM (pt 13) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 13 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 14121/10000) (B := 195129/100000) (C := 41131/25000) (D := 28597/20000) (E := 3/2) (F := 15369/10000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_14 {x y z : ℝ} (h : Exist (pt 14) x y z) : 0 ≤ form (pt 14) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 14) - fD (pt 14)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_14
  have eA : fA (pt 14) = genA (pt 14) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 14) = genB (pt 14) + (genB (5 + 2 * √3) - (151/2000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 14) = genC (pt 14) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 14) = genD (pt 14) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 14) = genS (pt 14) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 14) = genL (pt 14) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 14) = genM (pt 14) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 14 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 6027/5000) (B := 194223/100000) (C := 29159/20000) (D := 141907/100000) (E := 2303/2000) (F := 39349/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_15 {x y z : ℝ} (h : Exist (pt 15) x y z) : 0 ≤ form (pt 15) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 15) - fD (pt 15)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_15
  have eA : fA (pt 15) = genA (pt 15) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 15) = genB (pt 15) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 15) = genC (pt 15) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 15) = genD (pt 15) + (genC (3) - (7361/10000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 15) = genS (pt 15) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 15) = genL (pt 15) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 15) = genM (pt 15) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 15 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 118801/100000) (B := 19313/10000) (C := 165169/100000) (D := 70303/50000) (E := 22747/20000) (F := 75461/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_16 {x y z : ℝ} (h : Exist (pt 16) x y z) : 0 ≤ form (pt 16) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 16) - fD (pt 16)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_16
  have eA : fA (pt 16) = genA (pt 16) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 16) = genB (pt 16) + (genB (2) - (5271/5000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 16) = genC (pt 16) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 16) = genD (pt 16) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 16) = genS (pt 16) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 16) = genL (pt 16) + ((146/625 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 16) = genM (pt 16) + ((227/625 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 16 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 23213/20000) (B := 13423/6250) (C := 160477/100000) (D := 138559/100000) (E := 111507/100000) (F := 921/500) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_17 {x y z : ℝ} (h : Exist (pt 17) x y z) : 0 ≤ form (pt 17) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 17) - fD (pt 17)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_17
  have eA : fA (pt 17) = genA (pt 17) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 17) = genB (pt 17) + ((151/2000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 17) = genC (pt 17) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 17) = genD (pt 17) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 17) = genS (pt 17) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 17) = genL (pt 17) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 17) = genM (pt 17) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 17 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 5029/5000) (B := 36333/20000) (C := 32571/25000) (D := 31743/25000) (E := 12363/12500) (F := 35651/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_18 {x y z : ℝ} (h : Exist (pt 18) x y z) : 0 ≤ form (pt 18) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 18) - fD (pt 18)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_18
  have eA : fA (pt 18) = genA (pt 18) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 18) = genB (pt 18) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 18) = genC (pt 18) + (genD (4 + √3) - (4377/10000 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 18) = genD (pt 18) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 18) = genS (pt 18) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 18) = genL (pt 18) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 18) = genM (pt 18) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 18 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 48841/50000) (B := 89921/50000) (C := 128031/100000) (D := 65389/50000) (E := 19309/20000) (F := 13253/10000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_19 {x y z : ℝ} (h : Exist (pt 19) x y z) : 0 ≤ form (pt 19) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 19) - fD (pt 19)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_19
  have eA : fA (pt 19) = genA (pt 19) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 19) = genB (pt 19) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 19) = genC (pt 19) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 19) = genD (pt 19) + ((-899/2500 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 19) = genS (pt 19) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 19) = genL (pt 19) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 19) = genM (pt 19) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 19 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 18727/20000) (B := 11081/6250) (C := 53453/50000) (D := 4871/4000) (E := 93251/100000) (F := 64503/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_20 {x y z : ℝ} (h : Exist (pt 20) x y z) : 0 ≤ form (pt 20) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 20) - fD (pt 20)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_20
  have eA : fA (pt 20) = genA (pt 20) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 20) = genB (pt 20) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 20) = genC (pt 20) + ((-1333/5000 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 20) = genD (pt 20) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 20) = genS (pt 20) + ((-1923/10000 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 20) = genL (pt 20) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 20) = genM (pt 20) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 20 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 7379/10000) (B := 176909/100000) (C := 15551/12500) (D := 18931/20000) (E := 92751/100000) (F := 128471/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_21 {x y z : ℝ} (h : Exist (pt 21) x y z) : 0 ≤ form (pt 21) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 21) - fD (pt 21)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_21
  have eA : fA (pt 21) = genA (pt 21) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 21) = genB (pt 21) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 21) = genC (pt 21) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 21) = genD (pt 21) + (genC (4) / 2) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 21) = genS (pt 21) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 21) = genL (pt 21) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 21) = genM (pt 21) + ((1911/10000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 21 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 4539/5000) (B := 351/200) (C := 31343/20000) (D := 119639/100000) (E := 90927/100000) (F := 3163/2500) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_22 {x y z : ℝ} (h : Exist (pt 22) x y z) : 0 ≤ form (pt 22) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 22) - fD (pt 22)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_22
  have eA : fA (pt 22) = genA (pt 22) + ((219/500 : ℝ)) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 22) = genB (pt 22) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 22) = genC (pt 22) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 22) = genD (pt 22) + ((4041/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 22) = genS (pt 22) + ((883/5000 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 22) = genL (pt 22) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 22) = genM (pt 22) + ((1897/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 22 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 13181/12500) (B := 173617/100000) (C := 179723/100000) (D := 117401/100000) (E := 132293/100000) (F := 24783/20000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_23 {x y z : ℝ} (h : Exist (pt 23) x y z) : 0 ≤ form (pt 23) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 23) - fD (pt 23)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_23
  have eA : fA (pt 23) = genA (pt 23) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 23) = genB (pt 23) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 23) = genC (pt 23) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 23) = genD (pt 23) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 23) = genS (pt 23) + ((-143/2500 : ℝ)) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 23) = genL (pt 23) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 23) = genM (pt 23) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 23 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 18987/25000) (B := 169767/100000) (C := 115587/100000) (D := 56411/50000) (E := 83511/100000) (F := 23717/20000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_24 {x y z : ℝ} (h : Exist (pt 24) x y z) : 0 ≤ form (pt 24) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 24) - fD (pt 24)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_24
  have eA : fA (pt 24) = genA (pt 24) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 24) = genB (pt 24) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 24) = genC (pt 24) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 24) = genD (pt 24) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 24) = genS (pt 24) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 24) = genL (pt 24) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 24) = genM (pt 24) + ((-1733/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 24 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 8033/10000) (B := 6757/4000) (C := 3038/3125) (D := 5591/5000) (E := 41211/50000) (F := 5871/5000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_25 {x y z : ℝ} (h : Exist (pt 25) x y z) : 0 ≤ form (pt 25) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 25) - fD (pt 25)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_25
  have eA : fA (pt 25) = genA (pt 25) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 25) = genB (pt 25) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 25) = genC (pt 25) + ((-2243/5000 : ℝ)) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 25) = genD (pt 25) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 25) = genS (pt 25) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 25) = genL (pt 25) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 25) = genM (pt 25) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 25 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  refine ⟨?_, fun _ => by linarith⟩
  exact psd3 (A := 61957/100000) (B := 31473/20000) (C := 25067/25000) (D := 13303/25000) (E := 16867/25000) (F := 5071/5000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma form_26 {x y z : ℝ} (h : Exist (pt 26) x y z) : 0 ≤ form (pt 26) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 26) - fD (pt 26)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_26
  have eA : fA (pt 26) = genA (pt 26) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 26) = genB (pt 26) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 26) = genC (pt 26) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 26) = genD (pt 26) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 26) = genS (pt 26) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 26) = genL (pt 26) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 26) = genM (pt 26) + ((-3681/10000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 26 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 7501/5000) (C := 72789/100000) (F := 22813/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_27 {x y z : ℝ} (h : Exist (pt 27) x y z) : 0 ≤ form (pt 27) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 27) - fD (pt 27)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_27
  have eA : fA (pt 27) = genA (pt 27) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 27) = genB (pt 27) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 27) = genC (pt 27) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 27) = genD (pt 27) + ((7361/10000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 27) = genS (pt 27) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 27) = genL (pt 27) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 27) = genM (pt 27) + ((3681/10000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 27 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 287/200) (C := 138351/100000) (F := 20557/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_28 {x y z : ℝ} (h : Exist (pt 28) x y z) : 0 ≤ form (pt 28) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 28) - fD (pt 28)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_28
  have eA : fA (pt 28) = genA (pt 28) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 28) = genB (pt 28) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 28) = genC (pt 28) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 28) = genD (pt 28) + ((-107/1250 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 28) = genS (pt 28) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 28) = genL (pt 28) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 28) = genM (pt 28) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 28 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 1703/1250) (C := 34947/50000) (F := 3609/5000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_29 {x y z : ℝ} (h : Exist (pt 29) x y z) : 0 ≤ form (pt 29) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 29) - fD (pt 29)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_29
  have eA : fA (pt 29) = genA (pt 29) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 29) = genB (pt 29) + ((2719/5000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 29) = genC (pt 29) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 29) = genD (pt 29) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 29) = genS (pt 29) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 29) = genL (pt 29) + ((8039/10000 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 29) = genM (pt 29) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 29 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 10737/5000) (C := 71839/100000) (F := 15493/12500) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_30 {x y z : ℝ} (h : Exist (pt 30) x y z) : 0 ≤ form (pt 30) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 30) - fD (pt 30)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_30
  have eA : fA (pt 30) = genA (pt 30) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 30) = genB (pt 30) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 30) = genC (pt 30) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 30) = genD (pt 30) + ((3371/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 30) = genS (pt 30) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 30) = genL (pt 30) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 30) = genM (pt 30) + ((1733/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 30 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 62297/50000) (C := 110829/100000) (F := 2803/5000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_31 {x y z : ℝ} (h : Exist (pt 31) x y z) : 0 ≤ form (pt 31) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 31) - fD (pt 31)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_31
  have eA : fA (pt 31) = genA (pt 31) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 31) = genB (pt 31) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 31) = genC (pt 31) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 31) = genD (pt 31) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 31) = genS (pt 31) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 31) = genL (pt 31) + ((-361/500 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 31) = genM (pt 31) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 31 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 6401/12500) (C := 14581/25000) (F := 54419/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_32 {x y z : ℝ} (h : Exist (pt 32) x y z) : 0 ≤ form (pt 32) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 32) - fD (pt 32)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_32
  have eA : fA (pt 32) = genA (pt 32) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 32) = genB (pt 32) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 32) = genC (pt 32) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 32) = genD (pt 32) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 32) = genS (pt 32) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 32) = genL (pt 32) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 32) = genM (pt 32) + ((-1897/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 32 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 59951/50000) (C := 17511/50000) (F := 9913/20000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_33 {x y z : ℝ} (h : Exist (pt 33) x y z) : 0 ≤ form (pt 33) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 33) - fD (pt 33)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_33
  have eA : fA (pt 33) = genA (pt 33) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 33) = genB (pt 33) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 33) = genC (pt 33) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 33) = genD (pt 33) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 33) = genS (pt 33) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 33) = genL (pt 33) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 33) = genM (pt 33) + ((-1911/10000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 33 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 5901/5000) (C := 42113/100000) (F := 587/1250) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_34 {x y z : ℝ} (h : Exist (pt 34) x y z) : 0 ≤ form (pt 34) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 34) - fD (pt 34)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_34
  have eA : fA (pt 34) = genA (pt 34) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 34) = genB (pt 34) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 34) = genC (pt 34) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 34) = genD (pt 34) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 34) = genS (pt 34) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 34) = genL (pt 34) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 34) = genM (pt 34) + ((-227/625 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 34 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 102111/100000) (C := 6929/50000) (F := 24941/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_35 {x y z : ℝ} (h : Exist (pt 35) x y z) : 0 ≤ form (pt 35) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 35) - fD (pt 35)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_35
  have eA : fA (pt 35) = genA (pt 35) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 35) = genB (pt 35) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 35) = genC (pt 35) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 35) = genD (pt 35) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 35) = genS (pt 35) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 35) = genL (pt 35) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 35) = genM (pt 35) + ((-507/2000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 35 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 47927/50000) (C := 5807/50000) (F := 407/2500) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_36 {x y z : ℝ} (h : Exist (pt 36) x y z) : 0 ≤ form (pt 36) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 36) - fD (pt 36)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_36
  have eA : fA (pt 36) = genA (pt 36) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 36) = genB (pt 36) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 36) = genC (pt 36) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 36) = genD (pt 36) + ((1011/1250 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 36) = genS (pt 36) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 36) = genL (pt 36) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 36) = genM (pt 36) + ((903/2000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 36 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 95539/100000) (C := 43457/50000) (F := 15843/100000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_37 {x y z : ℝ} (h : Exist (pt 37) x y z) : 0 ≤ form (pt 37) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 37) - fD (pt 37)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_37
  have eA : fA (pt 37) = genA (pt 37) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 37) = genB (pt 37) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 37) = genC (pt 37) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 37) = genD (pt 37) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 37) = genS (pt 37) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 37) = genL (pt 37) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 37) = genM (pt 37) + ((-1769/5000 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 37 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 11461/12500) (C := 1453/100000) (F := 5257/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_38 {x y z : ℝ} (h : Exist (pt 38) x y z) : 0 ≤ form (pt 38) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 38) - fD (pt 38)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_38
  have eA : fA (pt 38) = genA (pt 38) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 38) = genB (pt 38) + ((5271/5000 : ℝ)) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 38) = genC (pt 38) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 38) = genD (pt 38) + ((4043/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 38) = genS (pt 38) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 38) = genL (pt 38) + ((361/500 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 38) = genM (pt 38) + ((91/200 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 38 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 10237/6250) (C := 20551/25000) (F := 579/500) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_39 {x y z : ℝ} (h : Exist (pt 39) x y z) : 0 ≤ form (pt 39) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 39) - fD (pt 39)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_39
  have eA : fA (pt 39) = genA (pt 39) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 39) = genB (pt 39) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 39) = genC (pt 39) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 39) = genD (pt 39) + ((613/5000 : ℝ)) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 39) = genS (pt 39) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 39) = genL (pt 39) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 39) = genM (pt 39) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 39 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 45667/50000) (C := 4967/20000) (F := 1253/12500) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_40 {x y z : ℝ} (h : Exist (pt 40) x y z) : 0 ≤ form (pt 40) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 40) - fD (pt 40)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_40
  have eA : fA (pt 40) = genA (pt 40) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 40) = genB (pt 40) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 40) = genC (pt 40) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 40) = genD (pt 40) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 40) = genS (pt 40) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 40) = genL (pt 40) + (0) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 40) = genM (pt 40) + ((-173/500 : ℝ)) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 40 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  refine ⟨?_, fun _ => by linarith⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 5703/6250) (C := 1299/100000) (F := 619/6250) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma form_41 {x y z : ℝ} (h : Exist (pt 41) x y z) : 0 ≤ form (pt 41) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 41) - fD (pt 41)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_41
  have eA : fA (pt 41) = genA (pt 41) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 41) = genB (pt 41) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 41) = genC (pt 41) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 41) = genD (pt 41) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 41) = genS (pt 41) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 41) = genL (pt 41) + ((-8039/10000 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 41) = genM (pt 41) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 41 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1, (hz h).2]
  refine ⟨?_, fun h => absurd rfl h⟩
  have h1 : ∀ g : ℝ, 0 ≤ g → 0 ≤ g * y ^ 2 := fun g hg => by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  apply h1; linarith

lemma form_42 {x y z : ℝ} (h : Exist (pt 42) x y z) : 0 ≤ form (pt 42) x y z ∧
    (z ≠ 0 → 0 ≤ gM (pt 42) - fD (pt 42)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2⟩ := pt_42
  have eA : fA (pt 42) = genA (pt 42) + (0) := by rw [fA, corr_pt]; rfl
  have eB : fB (pt 42) = genB (pt 42) + (0) := by rw [fB, corr_pt]; rfl
  have eC : fC (pt 42) = genC (pt 42) + (0) := by rw [fC, corr_pt]; rfl
  have eD : fD (pt 42) = genD (pt 42) + (0) := by rw [fD, corr_pt]; rfl
  have eS : gS (pt 42) = genS (pt 42) + (0) := by rw [gS, corr_pt]; rfl
  have eL : gL (pt 42) = genL (pt 42) + ((-146/625 : ℝ)) := by rw [gL, corr_pt]; rfl
  have eM : gM (pt 42) = genM (pt 42) + (0) := by rw [gM, corr_pt]; rfl
  rw [form, eA, eB, eC, eD, eS, eL, eM]
  clear eA eB eC eD eS eL eM
  generalize pt 42 = t at *
  have s1 := s3_lo; have s2 := s3_hi
  simp only [genA, genB, genC, genD, genS, genL, genM]
  obtain rfl : x = 0 := by by_contra h; linarith [hx h]
  obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1, (hz h).2]
  refine ⟨?_, fun h => absurd rfl h⟩
  have h1 : ∀ g : ℝ, 0 ≤ g → 0 ≤ g * y ^ 2 := fun g hg => by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  apply h1; linarith

lemma g0 (x y : ℝ) : 0 ≤ gform (0) x y 0 := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 7659/5000) (C := 214759/100000) (F := 16633/10000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y

lemma g1 (x y : ℝ) : 0 ≤ gform (4341/5000) x y 0 := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 2667/2000) (C := 202283/100000) (F := 37873/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y

lemma g2 (x y z : ℝ) : 0 ≤ gform (217/250) x y z := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  exact psd3 (A := 26671/20000) (B := 101143/50000) (C := 77877/50000) (D := 18937/12500) (E := 6279/5000) (F := 40899/25000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma g3 (x y z : ℝ) : 0 ≤ gform (4) x y z := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  exact psd3 (A := 3091/5000) (B := 157279/100000) (C := 100161/100000) (D := 9797/10000) (E := 16839/25000) (F := 1013/1000) (ε := 1/50000) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) x y z

lemma g4 (y z : ℝ) : 0 ≤ gform (4) 0 y z := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 157279/100000) (C := 100161/100000) (F := 1013/1000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma g5 (y z : ℝ) : 0 ≤ gform (43/5) 0 y z := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, zero_add]
  exact psd2 (B := 91177/100000) (C := 18511/100000) (F := 4903/50000) (ε := 1/50000) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) y z

lemma gform_affine (u v t x y z : ℝ) :
    (v - u) * gform t x y z = (v - t) * gform u x y z + (t - u) * gform v x y z := by
  simp only [gform, genA, genB, genC, genD, genS, genL, genM]; ring

lemma gform_between {u v t x y z : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) (huv : u < v)
    (hu : 0 ≤ gform u x y z) (hv : 0 ≤ gform v x y z) : 0 ≤ gform t x y z := by
  have h := gform_affine u v t x y z
  have h3 : 0 < v - u := by linarith
  refine nonneg_of_mul_nonneg_right (a := v - u) ?_ h3
  rw [h]
  have := mul_nonneg (sub_nonneg.2 h2) hu
  have := mul_nonneg (sub_nonneg.2 h1) hv
  linarith

lemma gform_nonneg {t x y z : ℝ} (ht : 0 ≤ t) (h : Exist t x y z) : 0 ≤ gform t x y z ∧
    (z ≠ 0 → 0 ≤ genM t - genD t) := by
  obtain ⟨hx, hy, hz⟩ := h
  constructor
  · by_cases h4 : t ≤ 4
    · by_cases h5 : t < 217 / 250
      · obtain rfl : z = 0 := by by_contra h; linarith [(hz h).1]
        exact gform_between ht (by linarith) (by norm_num) (g0 x y) (g1 x y)
      · exact gform_between (not_lt.1 h5) h4 (by norm_num) (g2 x y z) (g3 x y z)
    · push Not at h4
      obtain rfl : x = 0 := by by_contra h; linarith [hx h]
      by_cases h6 : t ≤ 43 / 5
      · exact gform_between h4.le h6 (by norm_num) (g4 y z) (g5 y z)
      · obtain rfl : z = 0 := by by_contra h; linarith [(hz h).2]
        by_cases hy0 : y = 0
        · subst hy0; simp [gform]
        · have h7 := hy hy0
          have s1 := s3_lo
          have : 0 ≤ genL t := by simp only [genL]; linarith
          have e : gform t 0 y 0 = genL t * y ^ 2 := by simp [gform]
          rw [e]; positivity
  · intro h
    have := hz h
    have s1 := s3_lo; have s2 := s3_hi
    simp only [genM, genD]; linarith

/-- **Condition (C1)**: positivity of the certificate at every value `t = |s|²`. -/
theorem form_nonneg {t x y z : ℝ} (ht : 0 ≤ t) (h : Exist t x y z) : 0 ≤ form t x y z ∧
    (z ≠ 0 → 0 ≤ gM t - fD t) := by
  by_cases hp : ∃ i, t = pt i
  · obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact form_0 h
    · exact form_1 h
    · exact form_2 h
    · exact form_3 h
    · exact form_4 h
    · exact form_5 h
    · exact form_6 h
    · exact form_7 h
    · exact form_8 h
    · exact form_9 h
    · exact form_10 h
    · exact form_11 h
    · exact form_12 h
    · exact form_13 h
    · exact form_14 h
    · exact form_15 h
    · exact form_16 h
    · exact form_17 h
    · exact form_18 h
    · exact form_19 h
    · exact form_20 h
    · exact form_21 h
    · exact form_22 h
    · exact form_23 h
    · exact form_24 h
    · exact form_25 h
    · exact form_26 h
    · exact form_27 h
    · exact form_28 h
    · exact form_29 h
    · exact form_30 h
    · exact form_31 h
    · exact form_32 h
    · exact form_33 h
    · exact form_34 h
    · exact form_35 h
    · exact form_36 h
    · exact form_37 h
    · exact form_38 h
    · exact form_39 h
    · exact form_40 h
    · exact form_41 h
    · exact form_42 h
  · push Not at hp
    have h1 := gform_nonneg ht h
    have e : ∀ T, corr T t = 0 := fun T => corr_generic T hp
    simpa [form, fA, fB, fC, fD, gS, gL, gM, e, gform] using h1

end Dodecagonal.Between
