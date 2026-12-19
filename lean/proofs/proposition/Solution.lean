import Target

private lemma besselI_zero_term (u : ℝ) (n : ℕ) :
    Real.rpow (u / 2) (2 * (n : ℝ) + 0) /
      ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) + 0 + 1)) =
      (u / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) := by
  have hpow : Real.rpow (u / 2) (2 * (n : ℝ) + 0) = (u / 2) ^ (2 * n) := by
    rw [add_zero, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast (u / 2) (2 * n)
  have hgam : Real.Gamma ((n : ℝ) + 0 + 1) = (Nat.factorial n : ℝ) := by
    rw [add_zero, Real.Gamma_nat_eq_factorial]
  rw [hpow, hgam, sq]

private lemma summable_besselI_zero (u : ℝ) :
    Summable (fun n : ℕ => (u / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) := by
  have hdom : Summable (fun n : ℕ => ((u / 2) ^ 2) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial ((u / 2) ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by rw [pow_mul]; positivity) (fun n => ?_) hdom
  rw [pow_mul]
  have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hsq : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

private lemma factorial_add_four_ge (k : ℕ) : 24 * 2 ^ k ≤ Nat.factorial (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.factorial_succ, pow_succ]
    have hge : 2 ≤ (k + 4) + 1 := by omega
    calc 24 * (2 ^ k * 2) = 2 * (24 * 2 ^ k) := by ring
      _ ≤ ((k + 4) + 1) * Nat.factorial (k + 4) := Nat.mul_le_mul hge ih

private lemma besselI_zero_two_le :
    (∑' n : ℕ, ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) ≤ 657 / 288 := by
  have hsum := summable_besselI_zero 2
  rw [← hsum.sum_add_tsum_nat_add 4]
  have hfin : (Finset.range 4).sum
      (fun n : ℕ => ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) = 41 / 18 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hfin]
  have htail_le : (∑' k : ℕ, ((2 : ℝ) / 2) ^ (2 * (k + 4)) / ((Nat.factorial (k + 4) : ℝ) ^ 2)) ≤
      ∑' k : ℕ, (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) (hsum.comp_injective (add_left_injective 4)) ?_
    · have hfac : (24 * 2 ^ k : ℝ) ≤ (Nat.factorial (k + 4) : ℝ) := by
        exact_mod_cast factorial_add_four_ge k
      have hnn : (0 : ℝ) ≤ 24 * 2 ^ k := by positivity
      have hsq : (24 * 2 ^ k : ℝ) ^ 2 ≤ (Nat.factorial (k + 4) : ℝ) ^ 2 := by nlinarith
      have h1 : ((2 : ℝ) / 2) ^ (2 * (k + 4)) = 1 := by norm_num
      rw [h1]
      have hpow : (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / (576 * (2 : ℝ) ^ k) := by
        rw [one_div_pow]; field_simp
      rw [hpow]
      have hge2 : (576 * (2 : ℝ) ^ k) ≤ (24 * (2 : ℝ) ^ k) ^ 2 := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) (le_trans hge2 hsq)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom : (∑' k : ℕ, (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 / 288 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma besselI_zero_one_ge :
    (81 / 64 : ℝ) ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) := by
  have hsum := summable_besselI_zero 1
  have hle := hsum.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  have hfin : (Finset.range 3).sum
      (fun n : ℕ => ((1 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) = 81 / 64 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

private lemma besselI_zero_three_ge :
    (487 / 100 : ℝ) ≤ ∑' n : ℕ, ((3 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) := by
  have hsum := summable_besselI_zero 3
  have hle := hsum.sum_le_tsum (Finset.range 5) (fun _ _ => by positivity)
  have hfin : (487 / 100 : ℝ) ≤ (Finset.range 5).sum
      (fun n : ℕ => ((3 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hlt := h 0 1 3 (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hlt
  have hmid : (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 3 = 2 := by norm_num
  have h1m : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hmid, h1m] at hlt
  have ht1 : (∑' n : ℕ, Real.rpow ((1 : ℝ) / 2) (2 * (n : ℝ) + 0) /
      ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) + 0 + 1))) =
      ∑' n : ℕ, ((1 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) :=
    tsum_congr (besselI_zero_term 1)
  have ht2 : (∑' n : ℕ, Real.rpow ((2 : ℝ) / 2) (2 * (n : ℝ) + 0) /
      ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) + 0 + 1))) =
      ∑' n : ℕ, ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) :=
    tsum_congr (besselI_zero_term 2)
  have ht3 : (∑' n : ℕ, Real.rpow ((3 : ℝ) / 2) (2 * (n : ℝ) + 0) /
      ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) + 0 + 1))) =
      ∑' n : ℕ, ((3 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) :=
    tsum_congr (besselI_zero_term 3)
  rw [ht1, ht2, ht3] at hlt
  set I1 := ∑' n : ℕ, ((1 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)
  set I2 := ∑' n : ℕ, ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)
  set I3 := ∑' n : ℕ, ((3 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)
  have hI1_ge : (81 / 64 : ℝ) ≤ I1 := besselI_zero_one_ge
  have hI3_ge : (487 / 100 : ℝ) ≤ I3 := besselI_zero_three_ge
  have hI2_le : I2 ≤ 657 / 288 := besselI_zero_two_le
  have hI2_pos : 0 < I2 := by
    have hsum := summable_besselI_zero 2
    have hle : (Finset.range 1).sum
        (fun n : ℕ => ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) ≤ I2 :=
      hsum.sum_le_tsum (Finset.range 1) (fun _ _ => by positivity)
    have h1 : (Finset.range 1).sum
        (fun n : ℕ => ((2 : ℝ) / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)) = 1 := by
      simp
    linarith
  have hI1_pos : 0 < I1 := by linarith
  have hI3_pos : 0 < I3 := by linarith
  have hlog : Real.log ((Real.sqrt 1 * I1) * (Real.sqrt 3 * I3)) <
      Real.log ((Real.sqrt 2 * I2) ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast]
    have h2 : 2 * (1 / 2 * Real.log (Real.sqrt 1 * I1) + 1 / 2 * Real.log (Real.sqrt 3 * I3)) < 2 * Real.log (Real.sqrt 2 * I2) := mul_lt_mul_of_pos_left hlt (by norm_num)
    have h3 : 2 * (1 / 2 * Real.log (Real.sqrt 1 * I1) + 1 / 2 * Real.log (Real.sqrt 3 * I3)) = Real.log (Real.sqrt 1 * I1) + Real.log (Real.sqrt 3 * I3) := by ring
    rw [h3] at h2
    exact h2
  have hmul : (Real.sqrt 1 * I1) * (Real.sqrt 3 * I3) < (Real.sqrt 2 * I2) ^ 2 :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  have hsq : ((Real.sqrt 1 * I1) * (Real.sqrt 3 * I3)) ^ 2 < ((Real.sqrt 2 * I2) ^ 2) ^ 2 := by
    have hnn : 0 ≤ (Real.sqrt 1 * I1) * (Real.sqrt 3 * I3) := by positivity
    nlinarith
  have hL : ((Real.sqrt 1 * I1) * (Real.sqrt 3 * I3)) ^ 2 = 3 * (I1 * I3) ^ 2 := by
    have s1 : Real.sqrt 1 ^ 2 = 1 := Real.sq_sqrt (by norm_num)
    have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((Real.sqrt 1 * I1) * (Real.sqrt 3 * I3)) ^ 2
        = Real.sqrt 1 ^ 2 * Real.sqrt 3 ^ 2 * (I1 * I3) ^ 2 := by ring
      _ = 3 * (I1 * I3) ^ 2 := by rw [s1, s3]; ring
  have hR : ((Real.sqrt 2 * I2) ^ 2) ^ 2 = 4 * I2 ^ 4 := by
    have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc ((Real.sqrt 2 * I2) ^ 2) ^ 2
        = (Real.sqrt 2 ^ 2) ^ 2 * I2 ^ 4 := by ring
      _ = 4 * I2 ^ 4 := by rw [s2]; ring
  rw [hL, hR] at hsq
  have hprod : (81 / 64 : ℝ) * (487 / 100) ≤ I1 * I3 :=
    mul_le_mul hI1_ge hI3_ge (by norm_num) (by linarith)
  have hprod_sq : ((81 / 64 : ℝ) * (487 / 100)) ^ 2 ≤ (I1 * I3) ^ 2 := by nlinarith
  have hI2_4 : I2 ^ 4 ≤ (657 / 288 : ℝ) ^ 4 := by
    have h2 : I2 ^ 2 ≤ (657 / 288 : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith
