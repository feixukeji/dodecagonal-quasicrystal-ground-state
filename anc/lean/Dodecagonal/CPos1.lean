import Dodecagonal.CData1

/-! Positivity of the continuous certificate, interval by interval (generated). -/

namespace Dodecagonal.CData1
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

lemma z0 : zzero 20 cut 1 20 5 g1 gq hC k1 kq km = true := by decide +kernel
lemma z1 : zplain 20 cut (5) 9 100 181 250 M01 N01 = true := by decide +kernel
lemma z2 : zspec 20 cut true (2, -1) (0, 0) (0, 0) (9) 37 100 297 100 M01 N01 = true := by decide +kernel
lemma z3 : zplain 20 cut (370) 649 1000 22 125 M01 N01 = true := by decide +kernel
lemma z4 : zplain 20 cut (649) 868 1000 149 1000 M01 N01 = true := by decide +kernel
lemma z5 : zplain 20 cut (868) 1327 1000 679 10000 M012 N012 = true := by decide +kernel
lemma z6 : zplain 20 cut (1327) 1480 1000 349 5000 M012 N012 = true := by decide +kernel
lemma z7 : zspec 20 cut true (2, 0) (0, 0) (2, 0) (74) 121 50 149 1000 M012 N012 = true := by decide +kernel
lemma z8 : zplain 20 cut (121) 127 50 161 5000 M012 N012 = true := by decide +kernel
lemma z9 : zspec 20 cut true (3, 0) (0, 0) (0, 0) (127) 165 50 841 10000 M012 N012 = true := by decide +kernel
lemma z10 : zspec 20 cut false (4, 0) (0, 0) (0, 0) (3060) 4001 1000 259 5000 M012 N012 = true := by decide +kernel
lemma z11 : zplain 20 cut (4001) 4470 1000 53 250 M12 N12 = true := by decide +kernel
lemma z12 : zspec 20 cut false (4, 1) (0, 0) (0, 0) (447) 623 100 659 1000 M21 N21 = true := by decide +kernel
lemma z13 : zplain 20 cut (623) 640 100 623 1000 M12 N12 = true := by decide +kernel
lemma z14 : zspec 20 cut true (4, 2) (2, 0) (0, 0) (32) 40 5 647 1000 M12 N12 = true := by decide +kernel
lemma z15 : zspec 20 cut false (5, 2) (0, 0) (0, 0) (1970) 2149 250 553 1000 M21 N21 = true := by decide +kernel
lemma z16 : zplain 20 cut (2149) 2340 250 301 500 M1 N1 = true := by decide +kernel
lemma z17 : zspec 20 cut true (6, 3) (0, 0) (0, 0) (468) 585 50 333 1000 M1 N1 = true := by decide +kernel
lemma z18 : zplain 20 cut (1170) 1231 100 973 10000 M1 N1 = true := by decide +kernel
lemma z19 : zspec 20 cut true (7, 4) (0, 0) (0, 0) (1231) 1455 100 37 625 M1 N1 = true := by decide +kernel
lemma z20 : zspec 20 cut false (8, 4) (0, 0) (0, 0) (14270) 14929 1000 219 50000 M1 N1 = true := by decide +kernel

lemma seg0 {τ : ℝ} (h0 : (0 / 1 : ℝ) ≤ τ) (h1 : τ ≤ (217 / 250 : ℝ)) (x y : ℝ) (hK : 0 ≤ N01.form τ x y 0) :
    0 ≤ M012.form τ x y 0 - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ x y 0 := by
  rcases le_total τ (1 / 20 : ℝ) with h2 | h2
  · have := zzero_sound z0 (τ := τ) (by linarith) (by push_cast; linarith) x y (by simpa [Mat.form, N01, pv_nil] using hK)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (9 / 100 : ℝ) with h3 | h3
  · have := zplain_sound z1 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (37 / 100 : ℝ) with h4 | h4
  · have := zspec_sound z2 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (649 / 1000 : ℝ) with h5 | h5
  · have := zplain_sound z3 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zplain_sound z4 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg1 {τ : ℝ} (h0 : (217 / 250 : ℝ) ≤ τ) (h1 : τ ≤ (4001 / 1000 : ℝ)) (x y z : ℝ) (hK : 0 ≤ N01.form τ x y z) :
    0 ≤ M012.form τ x y z - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ x y z := by
  rcases le_total τ (1327 / 1000 : ℝ) with h2 | h2
  · have := zplain_sound z5 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1480 / 1000 : ℝ) with h3 | h3
  · have := zplain_sound z6 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (121 / 50 : ℝ) with h4 | h4
  · have := zspec_sound z7 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (127 / 50 : ℝ) with h5 | h5
  · have := zplain_sound z8 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (165 / 50 : ℝ) with h6 | h6
  · have := zspec_sound z9 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z10 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y z (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg2 {τ : ℝ} (h0 : (4001 / 1000 : ℝ) ≤ τ) (h1 : τ ≤ (2149 / 250 : ℝ)) (y z : ℝ) (hK : 0 ≤ N01.form τ 0 y z) :
    0 ≤ M012.form τ 0 y z - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ 0 y z := by
  rcases le_total τ (4470 / 1000 : ℝ) with h2 | h2
  · have := zplain_sound z11 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (623 / 100 : ℝ) with h3 | h3
  · have := zspec_sound z12 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) z y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (640 / 100 : ℝ) with h4 | h4
  · have := zplain_sound z13 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (40 / 5 : ℝ) with h5 | h5
  · have := zspec_sound z14 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y z 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z15 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) z y 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
  simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith

lemma seg3 {τ : ℝ} (h0 : (2149 / 250 : ℝ) ≤ τ) (h1 : τ ≤ (14929 / 1000 : ℝ)) (y : ℝ) (hK : 0 ≤ N01.form τ 0 y 0) :
    0 ≤ M012.form τ 0 y 0 - (pv cut.cl τ / cut.Lc) ^ 2 * N01.form τ 0 y 0 := by
  rcases le_total τ (2340 / 250 : ℝ) with h2 | h2
  · have := zplain_sound z16 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (585 / 50 : ℝ) with h3 | h3
  · have := zspec_sound z17 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1231 / 100 : ℝ) with h4 | h4
  · have := zplain_sound z18 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  rcases le_total τ (1455 / 100 : ℝ) with h5 | h5
  · have := zspec_sound z19 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
    simp only [Mat.form, M01, M012, M12, M21, M1, N01, N012, N12, N21, N1, pv_nil, pv_cons] at this ⊢; linarith
  have := zspec_sound z20 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) y 0 0 (by simp only [Mat.form, N01, N012, N12, N21, N1, pv_nil] at hK ⊢; linarith)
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
lemma d0 : scal 434 651 500 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d1 : scal 651 924 500 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d2 : scal 231 381 125 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d3 : scal 381 771 125 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma d4 : scal 1542 2149 250 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
theorem delta_nonneg {τ : ℝ} (h0 : 868 / 1000 ≤ τ) (h1 : τ ≤ 8596 / 1000) : 0 ≤ pv dl τ := by
  refine red4_nonneg dr ?_
  rcases le_total τ (651 / 500 : ℝ) with h2 | h2
  · exact scal_sound d0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (924 / 500 : ℝ) with h3 | h3
  · exact scal_sound d1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (381 / 125 : ℝ) with h4 | h4
  · exact scal_sound d2 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total τ (771 / 125 : ℝ) with h5 | h5
  · exact scal_sound d3 (by push_cast; linarith) (by push_cast; linarith)
  exact scal_sound d4 (by push_cast; linarith) (by push_cast; linarith)

end Dodecagonal.CData1
