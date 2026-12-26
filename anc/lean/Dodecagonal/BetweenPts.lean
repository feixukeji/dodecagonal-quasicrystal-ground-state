import Dodecagonal.BetweenData

/-! # Enclosures of the exceptional points (generated) -/

namespace Dodecagonal.Between
open Real

lemma s3_lo : (108253175473/62500000000 : ℝ) < √3 := by
  apply Real.lt_sqrt_of_sq_lt; norm_num
lemma s3_hi : √3 < (1732050807569/1000000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma rA_lo : (1994007959/1000000000 : ℝ) < rA := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rA_hi : rA < (49850199/25000000 : ℝ) := by
  rw [rA, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rA_sq : rA ^ 2 = (5 + 4 * √3) / 3 := by
  rw [rA, Real.sq_sqrt]; have := s3_lo; linarith

lemma rB1_lo : (6946129231/1000000000 : ℝ) < rB1 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rB1_hi : rB1 < (434133077/62500000 : ℝ) := by
  rw [rB1, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rB1_sq : rB1 ^ 2 = 24 + 14 * √3 := by
  rw [rB1, Real.sq_sqrt]; have := s3_lo; linarith

lemma rB3_lo : (2363554477/500000000 : ℝ) < rB3 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rB3_hi : rB3 < (945421791/200000000 : ℝ) := by
  rw [rB3, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rB3_sq : rB3 ^ 2 = (145 + 84 * √3) / 13 := by
  rw [rB3, Real.sq_sqrt]; have := s3_lo; linarith

lemma rB5_lo : (17478077/20000000 : ℝ) < rB5 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rB5_hi : rB5 < (873903851/1000000000 : ℝ) := by
  rw [rB5, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rB5_sq : rB5 ^ 2 = (3 + 4 * √3) / 13 := by
  rw [rB5, Real.sq_sqrt]; have := s3_lo; linarith

lemma rD1_lo : (1849202749/250000000 : ℝ) < rD1 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rD1_hi : rD1 < (7396810997/1000000000 : ℝ) := by
  rw [rD1, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rD1_sq : rD1 ^ 2 = 27 + 16 * √3 := by
  rw [rD1, Real.sq_sqrt]; have := s3_lo; linarith

lemma rD3_lo : (5084919513/1000000000 : ℝ) < rD3 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rD3_hi : rD3 < (2542459757/500000000 : ℝ) := by
  rw [rD3, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rD3_sq : rD3 ^ 2 = 12 + 8 * √3 := by
  rw [rD3, Real.sq_sqrt]; have := s3_lo; linarith

lemma rD5_lo : (431715387/125000000 : ℝ) < rD5 := by
  apply Real.lt_sqrt_of_sq_lt; have := s3_lo; norm_num; linarith
lemma rD5_hi : rD5 < (3453723097/1000000000 : ℝ) := by
  rw [rD5, Real.sqrt_lt' (by norm_num)]; have := s3_hi; norm_num; linarith
lemma rD5_sq : rD5 ^ 2 = 5 + 4 * √3 := by
  rw [rD5, Real.sq_sqrt]; have := s3_lo; linarith

lemma pt_0 : (599/100000 : ℝ) < pt 0 ∧ pt 0 < (3/500 : ℝ) := by
  have e : pt 0 = 6 + 2 * √3 - (2 + √3 - rA) / 2 - (3 * ((2 + √3 + rA) / 2)) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_1 : (2211/100000 : ℝ) < pt 1 ∧ pt 1 < (553/25000 : ℝ) := by
  have h1 : (1861209717967813050561/1000000000000000000000 : ℝ) < (2 - √3) * rB1 := by
    have : (0:ℝ) < 2 - 1732050807569/1000000000000 := by norm_num
    calc (1861209717967813050561/1000000000000000000000 : ℝ) = (2 - 1732050807569/1000000000000) * (6946129231/1000000000) := by norm_num
      _ < (2 - √3) * rB1 := mul_lt_mul'' (by linarith [s3_hi]) rB1_lo (by norm_num) (by norm_num)
  have h2 : (2 - √3) * rB1 < (7270350461885579579/3906250000000000000 : ℝ) := by
    calc (2 - √3) * rB1 < (2 - 108253175473/62500000000) * (434133077/62500000) :=
          mul_lt_mul'' (by linarith [s3_lo]) rB1_hi (by linarith [s3_hi]) (by linarith [rB1_lo])
      _ = _ := by norm_num
  have e : pt 1 = 6 + 2 * √3 - (5 + 3 * √3 + rB1) / 2 - (1 + √3 - (2 - √3) * rB1) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi, h1, h2]

lemma pt_2 : (5907/50000 : ℝ) < pt 2 ∧ pt 2 < (2363/20000 : ℝ) := by
  have e : pt 2 = (5 - 2 * √3) / 13 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_3 : (86849/100000 : ℝ) < pt 3 ∧ pt 3 < (1737/2000 : ℝ) := by
  have e : pt 3 = (3 + 2 * √3 - rB3) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB3_lo, rB3_hi]

lemma pt_4 : (43451/50000 : ℝ) < pt 4 ∧ pt 4 < (86903/100000 : ℝ) := by
  have e : pt 4 = (2 + √3 - rA) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_5 : (21771/25000 : ℝ) < pt 5 ∧ pt 5 < (17417/20000 : ℝ) := by
  have h1 : (1861209717967813050561/1000000000000000000000 : ℝ) < (2 - √3) * rB1 := by
    have : (0:ℝ) < 2 - 1732050807569/1000000000000 := by norm_num
    calc (1861209717967813050561/1000000000000000000000 : ℝ) = (2 - 1732050807569/1000000000000) * (6946129231/1000000000) := by norm_num
      _ < (2 - √3) * rB1 := mul_lt_mul'' (by linarith [s3_hi]) rB1_lo (by norm_num) (by norm_num)
  have h2 : (2 - √3) * rB1 < (7270350461885579579/3906250000000000000 : ℝ) := by
    calc (2 - √3) * rB1 < (2 - 108253175473/62500000000) * (434133077/62500000) :=
          mul_lt_mul'' (by linarith [s3_lo]) rB1_hi (by linarith [s3_hi]) (by linarith [rB1_lo])
      _ = _ := by norm_num
  have e : pt 5 = 1 + √3 - (2 - √3) * rB1 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi, h1, h2]

lemma pt_6 : (17637/20000 : ℝ) < pt 6 ∧ pt 6 < (44093/50000 : ℝ) := by
  have e : pt 6 = (8 + 2 * √3) / 13 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_7 : (5581/6250 : ℝ) < pt 7 ∧ pt 7 < (89297/100000 : ℝ) := by
  have e : pt 7 = 2 * (3 + √3) - ((5 + 3 * √3 + rB1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_8 : (89967/100000 : ℝ) < pt 8 ∧ pt 8 < (5623/6250 : ℝ) := by
  have e : pt 8 = (4 + 3 * √3 - rD1) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD1_lo, rD1_hi]

lemma pt_9 : (113697/100000 : ℝ) < pt 9 ∧ pt 9 < (56849/50000 : ℝ) := by
  have e : pt 9 = 4 - ((2 + √3 + rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_10 : (116761/100000 : ℝ) < pt 10 ∧ pt 10 < (58381/50000 : ℝ) := by
  have e : pt 10 = 2 * (3 + √3) - ((4 + 3 * √3 + rD1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD1_lo, rD1_hi]

lemma pt_11 : (118959/100000 : ℝ) < pt 11 ∧ pt 11 < (1487/1250 : ℝ) := by
  have e : pt 11 = (4 + 2 * √3 - rD3) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD3_lo, rD3_hi]

lemma pt_12 : (16277/12500 : ℝ) < pt 12 ∧ pt 12 < (130217/100000 : ℝ) := by
  have e : pt 12 = (10 + 4 * √3) / 13 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_13 : (68301/50000 : ℝ) < pt 13 ∧ pt 13 < (136603/100000 : ℝ) := by
  have e : pt 13 = (1 + √3) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_14 : (142907/100000 : ℝ) < pt 14 ∧ pt 14 < (35727/25000 : ℝ) := by
  have e : pt 14 = (2 + √3 - rB5) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB5_lo, rB5_hi]

lemma pt_15 : (75259/50000 : ℝ) < pt 15 ∧ pt 15 < (150519/100000 : ℝ) := by
  have e : pt 15 = (3 + 2 * √3 - rD5) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD5_lo, rD5_hi]

lemma pt_16 : (162501/100000 : ℝ) < pt 16 ∧ pt 16 < (81251/50000 : ℝ) := by
  have e : pt 16 = (5 + 3 * √3 - rB1) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_17 : (230297/100000 : ℝ) < pt 17 ∧ pt 17 < (115149/50000 : ℝ) := by
  have e : pt 17 = (2 + √3 + rB5) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB5_lo, rB5_hi]

lemma pt_18 : (60747/25000 : ℝ) < pt 18 ∧ pt 18 < (242989/100000 : ℝ) := by
  have e : pt 18 = (16 + 9 * √3) / 13 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_19 : (130353/50000 : ℝ) < pt 19 ∧ pt 19 < (260707/100000 : ℝ) := by
  have e : pt 19 = 3 * ((2 + √3 - rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_20 : (263397/100000 : ℝ) < pt 20 ∧ pt 20 < (131699/50000 : ℝ) := by
  have e : pt 20 = 6 + 2 * √3 - (1 + √3) / 2 - (2 * (1 + √3)) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_21 : (54641/20000 : ℝ) < pt 21 ∧ pt 21 < (136603/50000 : ℝ) := by
  have e : pt 21 = 1 + √3 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_22 : (143151/50000 : ℝ) < pt 22 ∧ pt 22 < (286303/100000 : ℝ) := by
  have e : pt 22 = (2 + √3 + rA) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_23 : (313097/100000 : ℝ) < pt 23 ∧ pt 23 < (156549/50000 : ℝ) := by
  have e : pt 23 = 4 - ((2 + √3 - rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_24 : (318959/100000 : ℝ) < pt 24 ∧ pt 24 < (3987/1250 : ℝ) := by
  have e : pt 24 = 2 * (3 + √3) - ((4 + 2 * √3 + rD3) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD3_lo, rD3_hi]

lemma pt_25 : (1997/500 : ℝ) < pt 25 ∧ pt 25 < (399401/100000 : ℝ) := by
  have e : pt 25 = 6 + 2 * √3 - (2 + √3 + rA) / 2 - (3 * ((2 + √3 - rA) / 2)) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_26 : (225259/50000 : ℝ) < pt 26 ∧ pt 26 < (450519/100000 : ℝ) := by
  have e : pt 26 = 2 * (3 + √3) - ((3 + 2 * √3 + rD5) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD5_lo, rD5_hi]

lemma pt_27 : (495891/100000 : ℝ) < pt 27 ∧ pt 27 < (123973/25000 : ℝ) := by
  have e : pt 27 = (3 + 2 * √3 + rD5) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD5_lo, rD5_hi]

lemma pt_28 : (54641/10000 : ℝ) < pt 28 ∧ pt 28 < (546411/100000 : ℝ) := by
  have e : pt 28 = 2 * (1 + √3) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_29 : (13989/2500 : ℝ) < pt 29 ∧ pt 29 < (559561/100000 : ℝ) := by
  have e : pt 29 = (3 + 2 * √3 + rB3) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB3_lo, rB3_hi]

lemma pt_30 : (627451/100000 : ℝ) < pt 30 ∧ pt 30 < (156863/25000 : ℝ) := by
  have e : pt 30 = (4 + 2 * √3 + rD3) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD3_lo, rD3_hi]

lemma pt_31 : (317853/50000 : ℝ) < pt 31 ∧ pt 31 < (635707/100000 : ℝ) := by
  have e : pt 31 = 4 * (2 + √3) - ((5 + 3 * √3 + rB1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_32 : (660107/100000 : ℝ) < pt 32 ∧ pt 32 < (165027/25000 : ℝ) := by
  have e : pt 32 = 2 * (3 + √3) - ((2 + √3 + rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_33 : (134641/20000 : ℝ) < pt 33 ∧ pt 33 < (336603/50000 : ℝ) := by
  have e : pt 33 = 2 * (3 + √3) - (1 + √3) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi]

lemma pt_34 : (783909/100000 : ℝ) < pt 34 ∧ pt 34 < (78391/10000 : ℝ) := by
  have e : pt 34 = 2 * (3 + √3) - ((5 + 3 * √3 - rB1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_35 : (827451/100000 : ℝ) < pt 35 ∧ pt 35 < (206863/25000 : ℝ) := by
  have e : pt 35 = 2 * (3 + √3) - ((4 + 2 * √3 - rD3) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD3_lo, rD3_hi]

lemma pt_36 : (51853/6250 : ℝ) < pt 36 ∧ pt 36 < (829649/100000 : ℝ) := by
  have e : pt 36 = (4 + 3 * √3 + rD1) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD1_lo, rD1_hi]

lemma pt_37 : (856443/100000 : ℝ) < pt 37 ∧ pt 37 < (214111/25000 : ℝ) := by
  have e : pt 37 = 2 * (3 + √3) - ((4 + 3 * √3 - rD1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rD1_lo, rD1_hi]

lemma pt_38 : (428557/50000 : ℝ) < pt 38 ∧ pt 38 < (171423/20000 : ℝ) := by
  have e : pt 38 = (5 + 3 * √3 + rB1) / 2 := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_39 : (214727/25000 : ℝ) < pt 39 ∧ pt 39 < (858909/100000 : ℝ) := by
  have e : pt 39 = 3 * ((2 + √3 + rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_40 : (214877/25000 : ℝ) < pt 40 ∧ pt 40 < (859509/100000 : ℝ) := by
  have e : pt 40 = 2 * (3 + √3) - ((2 + √3 - rA) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rA_lo, rA_hi]

lemma pt_41 : (933259/100000 : ℝ) < pt 41 ∧ pt 41 < (46663/5000 : ℝ) := by
  have e : pt 41 = 4 * (2 + √3) - ((3 + 2 * √3 + rB3) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB3_lo, rB3_hi]

lemma pt_42 : (1330319/100000 : ℝ) < pt 42 ∧ pt 42 < (16629/1250 : ℝ) := by
  have e : pt 42 = 4 * (2 + √3) - ((5 + 3 * √3 - rB1) / 2) := rfl
  rw [e]; constructor <;> linarith [s3_lo, s3_hi, rB1_lo, rB1_hi]

lemma pt_mem : ∀ i, ((lo i : ℚ) : ℝ) < pt i ∧ pt i < ((hi i : ℚ) : ℝ) := by
  intro i
  fin_cases i
  · have h := pt_0; have e1 : lo 0 = 599/100000 := by rfl
    have e2 : hi 0 = 3/500 := by rfl
    show ((lo 0 : ℚ) : ℝ) < pt 0 ∧ pt 0 < ((hi 0 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_1; have e1 : lo 1 = 2211/100000 := by rfl
    have e2 : hi 1 = 553/25000 := by rfl
    show ((lo 1 : ℚ) : ℝ) < pt 1 ∧ pt 1 < ((hi 1 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_2; have e1 : lo 2 = 5907/50000 := by rfl
    have e2 : hi 2 = 2363/20000 := by rfl
    show ((lo 2 : ℚ) : ℝ) < pt 2 ∧ pt 2 < ((hi 2 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_3; have e1 : lo 3 = 86849/100000 := by rfl
    have e2 : hi 3 = 1737/2000 := by rfl
    show ((lo 3 : ℚ) : ℝ) < pt 3 ∧ pt 3 < ((hi 3 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_4; have e1 : lo 4 = 43451/50000 := by rfl
    have e2 : hi 4 = 86903/100000 := by rfl
    show ((lo 4 : ℚ) : ℝ) < pt 4 ∧ pt 4 < ((hi 4 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_5; have e1 : lo 5 = 21771/25000 := by rfl
    have e2 : hi 5 = 17417/20000 := by rfl
    show ((lo 5 : ℚ) : ℝ) < pt 5 ∧ pt 5 < ((hi 5 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_6; have e1 : lo 6 = 17637/20000 := by rfl
    have e2 : hi 6 = 44093/50000 := by rfl
    show ((lo 6 : ℚ) : ℝ) < pt 6 ∧ pt 6 < ((hi 6 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_7; have e1 : lo 7 = 5581/6250 := by rfl
    have e2 : hi 7 = 89297/100000 := by rfl
    show ((lo 7 : ℚ) : ℝ) < pt 7 ∧ pt 7 < ((hi 7 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_8; have e1 : lo 8 = 89967/100000 := by rfl
    have e2 : hi 8 = 5623/6250 := by rfl
    show ((lo 8 : ℚ) : ℝ) < pt 8 ∧ pt 8 < ((hi 8 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_9; have e1 : lo 9 = 113697/100000 := by rfl
    have e2 : hi 9 = 56849/50000 := by rfl
    show ((lo 9 : ℚ) : ℝ) < pt 9 ∧ pt 9 < ((hi 9 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_10; have e1 : lo 10 = 116761/100000 := by rfl
    have e2 : hi 10 = 58381/50000 := by rfl
    show ((lo 10 : ℚ) : ℝ) < pt 10 ∧ pt 10 < ((hi 10 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_11; have e1 : lo 11 = 118959/100000 := by rfl
    have e2 : hi 11 = 1487/1250 := by rfl
    show ((lo 11 : ℚ) : ℝ) < pt 11 ∧ pt 11 < ((hi 11 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_12; have e1 : lo 12 = 16277/12500 := by rfl
    have e2 : hi 12 = 130217/100000 := by rfl
    show ((lo 12 : ℚ) : ℝ) < pt 12 ∧ pt 12 < ((hi 12 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_13; have e1 : lo 13 = 68301/50000 := by rfl
    have e2 : hi 13 = 136603/100000 := by rfl
    show ((lo 13 : ℚ) : ℝ) < pt 13 ∧ pt 13 < ((hi 13 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_14; have e1 : lo 14 = 142907/100000 := by rfl
    have e2 : hi 14 = 35727/25000 := by rfl
    show ((lo 14 : ℚ) : ℝ) < pt 14 ∧ pt 14 < ((hi 14 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_15; have e1 : lo 15 = 75259/50000 := by rfl
    have e2 : hi 15 = 150519/100000 := by rfl
    show ((lo 15 : ℚ) : ℝ) < pt 15 ∧ pt 15 < ((hi 15 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_16; have e1 : lo 16 = 162501/100000 := by rfl
    have e2 : hi 16 = 81251/50000 := by rfl
    show ((lo 16 : ℚ) : ℝ) < pt 16 ∧ pt 16 < ((hi 16 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_17; have e1 : lo 17 = 230297/100000 := by rfl
    have e2 : hi 17 = 115149/50000 := by rfl
    show ((lo 17 : ℚ) : ℝ) < pt 17 ∧ pt 17 < ((hi 17 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_18; have e1 : lo 18 = 60747/25000 := by rfl
    have e2 : hi 18 = 242989/100000 := by rfl
    show ((lo 18 : ℚ) : ℝ) < pt 18 ∧ pt 18 < ((hi 18 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_19; have e1 : lo 19 = 130353/50000 := by rfl
    have e2 : hi 19 = 260707/100000 := by rfl
    show ((lo 19 : ℚ) : ℝ) < pt 19 ∧ pt 19 < ((hi 19 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_20; have e1 : lo 20 = 263397/100000 := by rfl
    have e2 : hi 20 = 131699/50000 := by rfl
    show ((lo 20 : ℚ) : ℝ) < pt 20 ∧ pt 20 < ((hi 20 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_21; have e1 : lo 21 = 54641/20000 := by rfl
    have e2 : hi 21 = 136603/50000 := by rfl
    show ((lo 21 : ℚ) : ℝ) < pt 21 ∧ pt 21 < ((hi 21 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_22; have e1 : lo 22 = 143151/50000 := by rfl
    have e2 : hi 22 = 286303/100000 := by rfl
    show ((lo 22 : ℚ) : ℝ) < pt 22 ∧ pt 22 < ((hi 22 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_23; have e1 : lo 23 = 313097/100000 := by rfl
    have e2 : hi 23 = 156549/50000 := by rfl
    show ((lo 23 : ℚ) : ℝ) < pt 23 ∧ pt 23 < ((hi 23 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_24; have e1 : lo 24 = 318959/100000 := by rfl
    have e2 : hi 24 = 3987/1250 := by rfl
    show ((lo 24 : ℚ) : ℝ) < pt 24 ∧ pt 24 < ((hi 24 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_25; have e1 : lo 25 = 1997/500 := by rfl
    have e2 : hi 25 = 399401/100000 := by rfl
    show ((lo 25 : ℚ) : ℝ) < pt 25 ∧ pt 25 < ((hi 25 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_26; have e1 : lo 26 = 225259/50000 := by rfl
    have e2 : hi 26 = 450519/100000 := by rfl
    show ((lo 26 : ℚ) : ℝ) < pt 26 ∧ pt 26 < ((hi 26 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_27; have e1 : lo 27 = 495891/100000 := by rfl
    have e2 : hi 27 = 123973/25000 := by rfl
    show ((lo 27 : ℚ) : ℝ) < pt 27 ∧ pt 27 < ((hi 27 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_28; have e1 : lo 28 = 54641/10000 := by rfl
    have e2 : hi 28 = 546411/100000 := by rfl
    show ((lo 28 : ℚ) : ℝ) < pt 28 ∧ pt 28 < ((hi 28 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_29; have e1 : lo 29 = 13989/2500 := by rfl
    have e2 : hi 29 = 559561/100000 := by rfl
    show ((lo 29 : ℚ) : ℝ) < pt 29 ∧ pt 29 < ((hi 29 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_30; have e1 : lo 30 = 627451/100000 := by rfl
    have e2 : hi 30 = 156863/25000 := by rfl
    show ((lo 30 : ℚ) : ℝ) < pt 30 ∧ pt 30 < ((hi 30 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_31; have e1 : lo 31 = 317853/50000 := by rfl
    have e2 : hi 31 = 635707/100000 := by rfl
    show ((lo 31 : ℚ) : ℝ) < pt 31 ∧ pt 31 < ((hi 31 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_32; have e1 : lo 32 = 660107/100000 := by rfl
    have e2 : hi 32 = 165027/25000 := by rfl
    show ((lo 32 : ℚ) : ℝ) < pt 32 ∧ pt 32 < ((hi 32 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_33; have e1 : lo 33 = 134641/20000 := by rfl
    have e2 : hi 33 = 336603/50000 := by rfl
    show ((lo 33 : ℚ) : ℝ) < pt 33 ∧ pt 33 < ((hi 33 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_34; have e1 : lo 34 = 783909/100000 := by rfl
    have e2 : hi 34 = 78391/10000 := by rfl
    show ((lo 34 : ℚ) : ℝ) < pt 34 ∧ pt 34 < ((hi 34 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_35; have e1 : lo 35 = 827451/100000 := by rfl
    have e2 : hi 35 = 206863/25000 := by rfl
    show ((lo 35 : ℚ) : ℝ) < pt 35 ∧ pt 35 < ((hi 35 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_36; have e1 : lo 36 = 51853/6250 := by rfl
    have e2 : hi 36 = 829649/100000 := by rfl
    show ((lo 36 : ℚ) : ℝ) < pt 36 ∧ pt 36 < ((hi 36 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_37; have e1 : lo 37 = 856443/100000 := by rfl
    have e2 : hi 37 = 214111/25000 := by rfl
    show ((lo 37 : ℚ) : ℝ) < pt 37 ∧ pt 37 < ((hi 37 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_38; have e1 : lo 38 = 428557/50000 := by rfl
    have e2 : hi 38 = 171423/20000 := by rfl
    show ((lo 38 : ℚ) : ℝ) < pt 38 ∧ pt 38 < ((hi 38 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_39; have e1 : lo 39 = 214727/25000 := by rfl
    have e2 : hi 39 = 858909/100000 := by rfl
    show ((lo 39 : ℚ) : ℝ) < pt 39 ∧ pt 39 < ((hi 39 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_40; have e1 : lo 40 = 214877/25000 := by rfl
    have e2 : hi 40 = 859509/100000 := by rfl
    show ((lo 40 : ℚ) : ℝ) < pt 40 ∧ pt 40 < ((hi 40 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_41; have e1 : lo 41 = 933259/100000 := by rfl
    have e2 : hi 41 = 46663/5000 := by rfl
    show ((lo 41 : ℚ) : ℝ) < pt 41 ∧ pt 41 < ((hi 41 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h
  · have h := pt_42; have e1 : lo 42 = 1330319/100000 := by rfl
    have e2 : hi 42 = 16629/1250 := by rfl
    show ((lo 42 : ℚ) : ℝ) < pt 42 ∧ pt 42 < ((hi 42 : ℚ) : ℝ)
    rw [e1, e2]; push_cast; exact h

lemma hi_le_lo : ∀ i j : Fin 43, i < j → hi i ≤ lo j := by decide +kernel

lemma pt_strictMono : StrictMono pt := by
  intro i j hij
  have h1 := (pt_mem i).2
  have h2 := (pt_mem j).1
  have h3 : ((hi i : ℚ) : ℝ) ≤ ((lo j : ℚ) : ℝ) := by exact_mod_cast hi_le_lo i j hij
  linarith

lemma pt_injective : Function.Injective pt := pt_strictMono.injective

/-- A finitely supported correction. -/
noncomputable def corr (T : Fin 43 → ℝ) (t : ℝ) : ℝ := ∑ i, if t = pt i then T i else 0

lemma corr_pt (T : Fin 43 → ℝ) (i : Fin 43) : corr T (pt i) = T i := by
  rw [corr, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; exact hj (pt_injective h).symm
  · simp

lemma corr_zero {T : Fin 43 → ℝ} {t : ℝ} (h : ∀ i, T i ≠ 0 → t ≠ pt i) : corr T t = 0 := by
  rw [corr]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : t = pt i
  · rw [if_pos hi]
    by_contra h0
    exact h i h0 hi
  · rw [if_neg hi]

lemma corr_generic (T : Fin 43 → ℝ) {t : ℝ} (h : ∀ i, t ≠ pt i) : corr T t = 0 :=
  corr_zero fun i _ => h i

noncomputable def fA (t : ℝ) : ℝ := genA t + corr tA t
noncomputable def fB (t : ℝ) : ℝ := genB t + corr tB t
noncomputable def fC (t : ℝ) : ℝ := genC t + corr tC t
noncomputable def fD (t : ℝ) : ℝ := genD t + corr tD t
noncomputable def gS (t : ℝ) : ℝ := genS t + corr tS t
noncomputable def gL (t : ℝ) : ℝ := genL t + corr tL t
noncomputable def gM (t : ℝ) : ℝ := genM t + corr tM t

end Dodecagonal.Between
