import Dodecagonal.CData2

/-! Positivity of the continuous certificate, interval by interval (generated). -/

namespace Dodecagonal.CData2
open ZP

set_option maxRecDepth 100000
def M01 : Mat := ⟨g1, gq, [(1, 0)], hC, [], []⟩
def M012 : Mat := ⟨g1, gq, gS, hC, hA, hB⟩
def M12 : Mat := ⟨gq, gS, [(1, 0)], hB, [], []⟩
def M21 : Mat := ⟨gS, gq, [(1, 0)], hB, [], []⟩
def M1 : Mat := ⟨gq, [(1, 0)], [(1, 0)], [], [], []⟩
def N01 : Mat := ⟨k1, kq, [], km, [], []⟩
def N012 : Mat := N01
def N12 : Mat := ⟨kq, [], [], [], [], []⟩
def N21 : Mat := ⟨[], kq, [], [], [], []⟩
def N1 : Mat := ⟨kq, [], [], [], [], []⟩

lemma z0 : zplain 31 cut (0) 3 50 103 100 M01 N01 = true := by decide +kernel
lemma z1 : zspec 31 cut true (2, -1) (0, 0) (0, 0) (3) 22 50 323 100 M01 N01 = true := by decide +kernel
lemma z2 : zplain 31 cut (440) 761 1000 22 125 M01 N01 = true := by decide +kernel
lemma z3 : zplain 31 cut (761) 868 1000 103 1000 M01 N01 = true := by decide +kernel
lemma z4 : zplain 31 cut (868) 1387 1000 697 10000 M012 N012 = true := by decide +kernel
lemma z5 : zplain 31 cut (1387) 1560 1000 349 5000 M012 N012 = true := by decide +kernel
lemma z6 : zspec 31 cut true (2, 0) (0, 0) (2, 0) (78) 115 50 149 1000 M012 N012 = true := by decide +kernel
lemma z7 : zplain 31 cut (92) 107 40 161 5000 M012 N012 = true := by decide +kernel
lemma z8 : zplain 31 cut (107) 112 40 63 2500 M012 N012 = true := by decide +kernel
lemma z9 : zspec 31 cut true (3, 0) (0, 0) (0, 0) (14) 16 5 841 10000 M012 N012 = true := by decide +kernel
lemma z10 : zplain 31 cut (1600) 1771 500 207 10000 M012 N012 = true := by decide +kernel
lemma z11 : zplain 31 cut (1771) 1905 500 173 10000 M012 N012 = true := by decide +kernel
lemma z12 : zspec 31 cut false (4, 0) (0, 0) (0, 0) (3810) 4001 1000 259 5000 M012 N012 = true := by decide +kernel
lemma z13 : zplain 31 cut (4001) 4510 1000 57 250 M12 N12 = true := by decide +kernel
lemma z14 : zspec 31 cut false (4, 1) (0, 0) (0, 0) (451) 623 100 659 1000 M21 N21 = true := by decide +kernel
lemma z15 : zplain 31 cut (623) 696 100 623 1000 M12 N12 = true := by decide +kernel
lemma z16 : zspec 31 cut true (4, 2) (2, 0) (0, 0) (174) 199 25 647 1000 M12 N12 = true := by decide +kernel
lemma z17 : zplain 31 cut (796) 831 100 58 125 M12 N12 = true := by decide +kernel
lemma z18 : zspec 31 cut false (5, 2) (0, 0) (0, 0) (4155) 4298 500 553 1000 M21 N21 = true := by decide +kernel
lemma z19 : zplain 31 cut (2149) 2340 250 301 500 M1 N1 = true := by decide +kernel
lemma z20 : zspec 31 cut true (6, 3) (0, 0) (0, 0) (468) 585 50 333 1000 M1 N1 = true := by decide +kernel
lemma z21 : zplain 31 cut (1170) 1261 100 973 10000 M1 N1 = true := by decide +kernel
lemma z22 : zspec 31 cut true (7, 4) (0, 0) (0, 0) (1261) 1445 100 589 10000 M1 N1 = true := by decide +kernel
lemma z23 : zspec 31 cut false (8, 4) (0, 0) (0, 0) (14270) 14929 1000 219 50000 M1 N1 = true := by decide +kernel

lemma seg0 {τ : ℝ} (h0 : (0 / 1 : ℝ) ≤ τ) (h1 : τ ≤ (217 / 250 : ℝ)) (x y : ℝ) (hK : 0 ≤ N01.form τ x y 0) :
    0 ≤ M012.form τ x y 0 - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ x y 0 := by
  rcases le_total τ (3 / 50 : ℝ) with h2 | h2
  · have := zplain_sound z0 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (22 / 50 : ℝ) with h3 | h3
  · have := zspec_sound z1 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (761 / 1000 : ℝ) with h4 | h4
  · have := zplain_sound z2 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zplain_sound z3 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg1 {τ : ℝ} (h0 : (217 / 250 : ℝ) ≤ τ) (h1 : τ ≤ (4001 / 1000 : ℝ)) (x y z : ℝ) (hK : 0 ≤ N01.form τ x y z) :
    0 ≤ M012.form τ x y z - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ x y z := by
  rcases le_total τ (1387 / 1000 : ℝ) with h2 | h2
  · have := zplain_sound z4 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1560 / 1000 : ℝ) with h3 | h3
  · have := zplain_sound z5 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (115 / 50 : ℝ) with h4 | h4
  · have := zspec_sound z6 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (107 / 40 : ℝ) with h5 | h5
  · have := zplain_sound z7 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (112 / 40 : ℝ) with h6 | h6
  · have := zplain_sound z8 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (16 / 5 : ℝ) with h7 | h7
  · have := zspec_sound z9 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1771 / 500 : ℝ) with h8 | h8
  · have := zplain_sound z10 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1905 / 500 : ℝ) with h9 | h9
  · have := zplain_sound z11 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z12 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg2 {τ : ℝ} (h0 : (4001 / 1000 : ℝ) ≤ τ) (h1 : τ ≤ (2149 / 250 : ℝ)) (y z : ℝ) (hK : 0 ≤ N01.form τ 0 y z) :
    0 ≤ M012.form τ 0 y z - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ 0 y z := by
  rcases le_total τ (4510 / 1000 : ℝ) with h2 | h2
  · have := zplain_sound z13 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (623 / 100 : ℝ) with h3 | h3
  · have := zspec_sound z14 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) z y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (696 / 100 : ℝ) with h4 | h4
  · have := zplain_sound z15 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (199 / 25 : ℝ) with h5 | h5
  · have := zspec_sound z16 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (831 / 100 : ℝ) with h6 | h6
  · have := zplain_sound z17 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z18 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) z y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg3 {τ : ℝ} (h0 : (2149 / 250 : ℝ) ≤ τ) (h1 : τ ≤ (14929 / 1000 : ℝ)) (y : ℝ) (hK : 0 ≤ N01.form τ 0 y 0) :
    0 ≤ M012.form τ 0 y 0 - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ 0 y 0 := by
  rcases le_total τ (2340 / 250 : ℝ) with h2 | h2
  · have := zplain_sound z19 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (585 / 50 : ℝ) with h3 | h3
  · have := zspec_sound z20 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1261 / 100 : ℝ) with h4 | h4
  · have := zplain_sound z21 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1445 / 100 : ℝ) with h5 | h5
  · have := zspec_sound z22 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z23 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

/-- **positivity of the certificate matrix** on the components that occur -/
theorem pos {τ x y z : ℝ} (h0 : 0 ≤ τ) (hx : x ≠ 0 → τ ≤ 4001 / 1000) (hy : y ≠ 0 → τ ≤ 14929 / 1000) (hz : z ≠ 0 → 868 / 1000 ≤ τ ∧ τ ≤ 8596 / 1000)
    (hK : ∀ x y : ℝ, 0 ≤ N01.form τ x y 0) : 0 ≤ M012.form τ x y z - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ x y 0 := by
  have e : ∀ x y z : ℝ, N01.form τ x y z = N01.form τ x y 0 := fun x y z => by simp [Mat.form, N01, pv_nil]
  rcases lt_or_ge τ (868 / 1000) with h1 | h1
  · have z0 : z = 0 := by by_contra h; linarith [(hz h).1]
    rw [z0]; exact seg0 (τ := τ) (by linarith) (by linarith) x y (hK x y)
  rcases le_total τ (4001 / 1000) with h2 | h2
  · have := seg1 (τ := τ) (by linarith) (by linarith) x y z (by rw [e]; exact hK x y)
    rwa [e] at this
  rcases eq_or_lt_of_le h2 with h3 | h2'
  · have := seg1 (τ := τ) (by linarith) (by linarith) x y z (by rw [e]; exact hK x y)
    rwa [e] at this
  have x0 : x = 0 := by by_contra h; linarith [hx h]
  subst x0
  rcases le_total τ (8596 / 1000) with h3 | h3
  · have := seg2 (τ := τ) (by linarith) (by linarith) y z (by rw [e]; exact hK 0 y)
    rwa [e] at this
  rcases eq_or_lt_of_le h3 with h4 | h3'
  · have := seg2 (τ := τ) (by linarith) (by linarith) y z (by rw [e]; exact hK 0 y)
    rwa [e] at this
  have z0 : z = 0 := by by_contra h; linarith [(hz h).2]
  subst z0
  rcases le_total τ (14929 / 1000) with h5 | h5
  · exact seg3 (τ := τ) (by linarith) (by linarith) y (hK 0 y)
  rcases eq_or_lt_of_le h5 with h6 | h6
  · exact seg3 (τ := τ) (by linarith) (by linarith) y (hK 0 y)
  have y0 : y = 0 := by by_contra h; linarith [hy h]
  subst y0
  simp [Mat.form]

lemma dr : (red4 (4, 1) (5, 2) dl).1 = true := by decide +kernel
lemma d0 : scal 434 525 500 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d1 : scal 1050 1367 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d2 : scal 1367 1908 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d3 : scal 1908 3097 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d4 : scal 3097 4836 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d5 : scal 2418 3211 500 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d6 : scal 3211 3822 500 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d7 : scal 7644 8045 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d8 : scal 8045 8596 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
theorem delta_nonneg {τ : ℝ} (h0 : 868 / 1000 ≤ τ) (h1 : τ ≤ 8596 / 1000) : 0 ≤ pv dl τ := by
  refine red4_nonneg dr ?_
  rcases le_total τ (525 / 500 : ℝ) with h2 | h2
  · exact scal_sound d0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (1367 / 1000 : ℝ) with h3 | h3
  · exact scal_sound d1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (1908 / 1000 : ℝ) with h4 | h4
  · exact scal_sound d2 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (3097 / 1000 : ℝ) with h5 | h5
  · exact scal_sound d3 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (4836 / 1000 : ℝ) with h6 | h6
  · exact scal_sound d4 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (3211 / 500 : ℝ) with h7 | h7
  · exact scal_sound d5 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (3822 / 500 : ℝ) with h8 | h8
  · exact scal_sound d6 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (8045 / 1000 : ℝ) with h9 | h9
  · exact scal_sound d7 (by push_cast; linarith) (by push_cast; linarith)
  exact scal_sound d8 (by push_cast; linarith) (by push_cast; linarith)

end Dodecagonal.CData2
