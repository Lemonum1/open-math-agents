import OMAStatements.S_mo_87647
import Mathlib

-- Problem: mo-87647: Polya's theorem on integer-valued entire functions of exponential type below log 2.
-- Credit: @Lemonum1
-- Upstream: statements/mo-87647.lean (declaration OMA.S_mo_87647.main)

/-!
Proof outline (classical, after Polya). Write `Q m w` for the product of `w - j` over `j < m`, and
for a radius `R` let `D f R n` be `(2 pi i)⁻¹` times the circle integral over `|w| = R` of
`f w / Q (n + 1) w` (the divided difference of `f` at the nodes `0, ..., n`).

* `hermite`: Newton interpolation with Hermite's remainder. For `|z| < R` and `m ≤ R`,
  `f z - sum_{n < m} D f R n * Q n z` is the circle integral of `f w * Q m z / ((w - z) * Q m w)`.
  The proof is an induction on `m`: the base case is Cauchy's integral formula, the step is the
  identity `1/(w - z) - 1/(w - m) = (z - m)/((w - z)(w - m))` under the integral.
* `interp`, `Rindep`, `integrality`: at `z = j` the remainder vanishes, so the values `f 0, ..., f j`
  determine `D f R j` (whatever the radius), and `j! * D f R j` is an integer by strong induction,
  since `Q n j = n! * choose j n`.
* `vanish`: with `R = 2n + 1` the circle bound and `4^n ≤ (2n+1) * choose (2n) n` give
  `|n! * D f R n| ≤ c e^k (2n+1) (e^(2k)/4)^n`, which tends to 0 as `k < log 2`; an integer of norm
  below 1 is 0, so `D` vanishes from some `N` on.
* `polya`: `P = sum_{n < N} D_n * Q n` is a polynomial; for fixed `z` and `M` large, the remainder with
  `R = 2M + 1` and nodes `0, ..., M` is at most `2 c e^k 2^A M^A (e^(2k)/4)^M` (with `A > |z|`), which
  tends to 0, so `f z = P z`.
-/

open Complex Finset Filter Topology Metric

noncomputable section

namespace PolyaMO

/-- `Q m w = ∏_{j<m} (w - j)`. -/
def Q (m : ℕ) (w : ℂ) : ℂ := ∏ j ∈ range m, (w - (j : ℂ))

/-- Divided difference of `f` at the nodes `0, …, n`, as a circle integral of radius `R`. -/
def D (f : ℂ → ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(0, R), (Q (n + 1) w)⁻¹ * f w

/-- Remainder of the Newton interpolation with nodes `0, …, m - 1`. -/
def E (f : ℂ → ℂ) (R : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(0, R), Q m z * ((w - z) * Q m w)⁻¹ * f w

lemma Q_zero (w : ℂ) : Q 0 w = 1 := by simp [Q]

lemma Q_succ (m : ℕ) (w : ℂ) : Q (m + 1) w = Q m w * (w - m) := by
  simp [Q, prod_range_succ]

lemma continuous_Q (m : ℕ) : Continuous (Q m) := by
  unfold Q
  fun_prop

lemma Q_ne_zero {m : ℕ} {w : ℂ} (h : ∀ j < m, w ≠ j) : Q m w ≠ 0 := by
  unfold Q
  rw [prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (h j (mem_range.mp hj))

lemma ne_nat_of_norm {R : ℝ} {w : ℂ} (hw : ‖w‖ = R) {j : ℕ} (hj : (j : ℝ) < R) :
    w ≠ j := by
  intro h
  rw [h] at hw
  simp at hw
  linarith

lemma norm_Q_ge {m : ℕ} {R : ℝ} {w : ℂ} (hw : ‖w‖ = R) (hm : ∀ j < m, (j : ℝ) ≤ R) :
    ∏ j ∈ range m, (R - j) ≤ ‖Q m w‖ := by
  unfold Q
  rw [norm_prod]
  apply Finset.prod_le_prod
  · intro j hj
    linarith [hm j (mem_range.mp hj)]
  · intro j _
    calc R - j = ‖w‖ - ‖(j : ℂ)‖ := by simp [hw]
      _ ≤ ‖w - j‖ := norm_sub_norm_le _ _

lemma norm_Q_le (m : ℕ) (z : ℂ) : ‖Q m z‖ ≤ ∏ j ∈ range m, (‖z‖ + j) := by
  unfold Q
  rw [norm_prod]
  apply Finset.prod_le_prod
  · intro j _
    positivity
  · intro j _
    calc ‖z - j‖ ≤ ‖z‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + j := by simp

lemma Q_nat (n j : ℕ) : Q n (j : ℂ) = (j.descFactorial n : ℂ) := by
  induction n with
  | zero => simp [Q_zero]
  | succ n ih =>
    rw [Q_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt n j with h | h
    · push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp

/-- Newton interpolation with Hermite's remainder. -/
lemma hermite {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    ∀ m : ℕ, (m : ℝ) ≤ R → f z - ∑ n ∈ range m, D f R n * Q n z = E f R m z := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hz
  intro m
  induction m with
  | zero =>
    intro _
    simp only [range_zero, sum_empty, sub_zero]
    unfold E
    have h1 : (fun w => Q 0 z * ((w - z) * Q 0 w)⁻¹ * f w) = fun w => (w - z)⁻¹ • f w := by
      funext w
      simp [Q_zero]
    rw [h1]
    have h2 := (hf.diffContOnCl (s := ball (0 : ℂ) R)).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (w := z) (by simpa using hz)
    rw [smul_eq_mul] at h2
    exact h2.symm
  | succ m ih =>
    intro hm
    have hm' : (m : ℝ) ≤ R := by
      push_cast at hm
      linarith
    rw [sum_range_succ, ← sub_sub, ih hm']
    have hmR : (m : ℝ) < R := by
      push_cast at hm
      linarith
    have hsph : ∀ w ∈ sphere (0 : ℂ) R, ‖w‖ = R := fun w hw => by simpa using hw
    have hwj : ∀ w ∈ sphere (0 : ℂ) R, ∀ j < m + 1, w ≠ j := by
      intro w hw j hj
      apply ne_nat_of_norm (hsph w hw)
      have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
      linarith
    have hwz : ∀ w ∈ sphere (0 : ℂ) R, w - z ≠ 0 := by
      intro w hw h
      rw [sub_eq_zero] at h
      have := hsph w hw
      rw [h] at this
      linarith
    have hi1 : CircleIntegrable (fun w => Q m z * ((w - z) * Q m w)⁻¹ * f w) 0 R := by
      apply ContinuousOn.circleIntegrable hR.le
      apply ContinuousOn.mul _ hf.continuous.continuousOn
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀
      · exact ((continuous_sub_right z).mul (continuous_Q m)).continuousOn
      · intro w hw
        exact mul_ne_zero (hwz w hw)
          (Q_ne_zero fun j hj => hwj w hw j (Nat.lt_succ_of_lt hj))
    have hi2 : CircleIntegrable (fun w => Q m z * ((Q (m + 1) w)⁻¹ * f w)) 0 R := by
      apply ContinuousOn.circleIntegrable hR.le
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul _ hf.continuous.continuousOn
      apply ContinuousOn.inv₀ (continuous_Q (m + 1)).continuousOn
      intro w hw
      exact Q_ne_zero (hwj w hw)
    have key : (∮ w in C(0, R), Q (m + 1) z * ((w - z) * Q (m + 1) w)⁻¹ * f w) =
        (∮ w in C(0, R), Q m z * ((w - z) * Q m w)⁻¹ * f w) -
          Q m z * ∮ w in C(0, R), (Q (m + 1) w)⁻¹ * f w := by
      rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hi1 hi2]
      apply circleIntegral.integral_congr hR.le
      intro w hw
      have h1 := hwz w hw
      have h2 : w - m ≠ 0 := sub_ne_zero.mpr (hwj w hw m (Nat.lt_succ_self m))
      have h3 : Q m w ≠ 0 := Q_ne_zero fun j hj => hwj w hw j (Nat.lt_succ_of_lt hj)
      simp only [Q_succ]
      field_simp
      ring
    unfold E D
    rw [key]
    ring


lemma interp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (j : ℕ) (hj : (j + 1 : ℝ) ≤ R) :
    f j = ∑ n ∈ range (j + 1), D f R n * Q n j := by
  have hz : ‖(j : ℂ)‖ < R := by
    simp only [Complex.norm_natCast]
    linarith
  have h := hermite hf hz (j + 1) (by push_cast; linarith)
  have hE : E f R (j + 1) j = 0 := by
    unfold E
    have : Q (j + 1) (j : ℂ) = 0 := by
      rw [Q_succ]
      simp
    simp [this, circleIntegral]
  rw [hE, sub_eq_zero] at h
  exact h

lemma integrality {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hint : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) {R : ℝ} :
    ∀ j : ℕ, (j + 1 : ℝ) ≤ R → (j.factorial : ℂ) * D f R j ∈ (Int.castRingHom ℂ).range := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h := interp hf j hj
    rw [sum_range_succ, Q_nat, Nat.descFactorial_self] at h
    have hs : ∑ n ∈ range j, D f R n * Q n j =
        ∑ n ∈ range j, ((n.factorial : ℂ) * D f R n) * (j.choose n : ℂ) := by
      apply sum_congr rfl
      intro n _
      rw [Q_nat, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    have h2 : (j.factorial : ℂ) * D f R j =
        f j - ∑ n ∈ range j, ((n.factorial : ℂ) * D f R n) * (j.choose n : ℂ) := by
      rw [h, hs]
      ring
    rw [h2]
    apply Subring.sub_mem
    · obtain ⟨m, hm⟩ := hint j
      exact ⟨m, by simp [hm]⟩
    · apply Subring.sum_mem
      intro n hn
      have hn' := mem_range.mp hn
      apply Subring.mul_mem
      · apply ih n hn'
        have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hn'
        linarith
      · exact ⟨(j.choose n : ℤ), by simp⟩

lemma Rindep {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ j : ℕ, ∀ R R' : ℝ, (j + 1 : ℝ) ≤ R → (j + 1 : ℝ) ≤ R' → D f R j = D f R' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro R R' hR hR'
    have h1 := interp hf j hR
    have h2 := interp hf j hR'
    rw [sum_range_succ, Q_nat, Nat.descFactorial_self] at h1 h2
    have hs : ∑ n ∈ range j, D f R n * Q n j = ∑ n ∈ range j, D f R' n * Q n j := by
      apply sum_congr rfl
      intro n hn
      have hn' := mem_range.mp hn
      have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hn'
      rw [ih n hn' R R' (by linarith) (by linarith)]
    rw [hs] at h1
    have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    have h3 := add_left_cancel (h1.symm.trans h2)
    exact mul_right_cancel₀ hfac h3

lemma D_bound {f : ℂ → ℂ} {c k : ℝ}
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) {R : ℝ} {n : ℕ} (hn : (n : ℝ) < R) :
    ‖D f R n‖ ≤ R * (c * Real.exp (k * R) / ∏ j ∈ range (n + 1), (R - j)) := by
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg n) hn.le
  have hpos : 0 < ∏ j ∈ range (n + 1), (R - j) := by
    apply prod_pos
    intro j hj
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    linarith
  unfold D
  rw [← smul_eq_mul]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR
  intro w hw
  have hw' : ‖w‖ = R := by simpa using hw
  have hQ := norm_Q_ge (m := n + 1) hw' (fun j hj => by
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hj
    linarith)
  rw [norm_mul, norm_inv, div_eq_inv_mul]
  apply mul_le_mul (inv_anti₀ hpos hQ) (by rw [← hw']; exact hb w) (norm_nonneg _)
    (inv_nonneg.mpr hpos.le)

lemma E_bound {f : ℂ → ℂ} {c k : ℝ}
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) {m : ℕ}
    (hm : (m : ℝ) ≤ R) :
    ‖E f R m z‖ ≤ R * (‖Q m z‖ * (c * Real.exp (k * R)) /
      ((R - ‖z‖) * ∏ j ∈ range m, (R - j))) := by
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hz.le
  have hpos : 0 < ∏ j ∈ range m, (R - j) := by
    apply prod_pos
    intro j hj
    have : (j : ℝ) < m := by exact_mod_cast mem_range.mp hj
    linarith
  have hzpos : 0 < R - ‖z‖ := by linarith
  unfold E
  rw [← smul_eq_mul]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR
  intro w hw
  have hw' : ‖w‖ = R := by simpa using hw
  have hQ := norm_Q_ge (m := m) hw' (fun j hj => by
    have : (j : ℝ) < m := by exact_mod_cast hj
    linarith)
  have hwz : R - ‖z‖ ≤ ‖w - z‖ := by
    rw [← hw']
    exact norm_sub_norm_le _ _
  rw [norm_mul, norm_mul, norm_inv, norm_mul, mul_div_assoc, div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul _ (by rw [← hw']; exact hb w) (norm_nonneg _)
    (inv_nonneg.mpr (mul_pos hzpos hpos).le)
  apply inv_anti₀ (mul_pos hzpos hpos)
  exact mul_le_mul hwz hQ hpos.le (norm_nonneg _)


lemma prod_id (a : ℕ) : ∀ n : ℕ,
    (a.factorial : ℝ) * ∏ j ∈ range n, ((a : ℝ) + n - j) = ((a + n).factorial : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ']
    have h : ∏ j ∈ range n, ((a : ℝ) + ↑(n + 1) - ↑(j + 1)) = ∏ j ∈ range n, ((a : ℝ) + n - j) := by
      apply prod_congr rfl
      intro j _
      push_cast
      ring
    rw [h, ← add_assoc, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

lemma key_comb (n : ℕ) :
    (n.factorial : ℝ) * 4 ^ n ≤ ∏ j ∈ range (n + 1), ((2 * n + 1 : ℝ) - j) := by
  have h1 := prod_id n (n + 1)
  have h2 : ∏ j ∈ range (n + 1), ((n : ℝ) + ↑(n + 1) - j) =
      ∏ j ∈ range (n + 1), ((2 * n + 1 : ℝ) - j) := by
    apply prod_congr rfl
    intro j _
    push_cast
    ring
  rw [h2] at h1
  have h3 : 4 ^ n * n.factorial * n.factorial ≤ (n + (n + 1)).factorial := by
    have e1 : n + (n + 1) = 2 * n + 1 := by ring
    rw [e1, Nat.factorial_succ]
    have e2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    have e3 : 2 * n - n = n := by omega
    rw [e3] at e2
    rw [← e2]
    have := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
    calc 4 ^ n * n.factorial * n.factorial
        ≤ ((2 * n + 1) * (2 * n).choose n) * n.factorial * n.factorial := by gcongr
      _ = (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by ring
  have h3' : (4 : ℝ) ^ n * n.factorial * n.factorial ≤ ((n + (n + 1)).factorial : ℝ) := by
    exact_mod_cast h3
  rw [← h1] at h3'
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h4 : (n.factorial : ℝ) * ((n.factorial : ℝ) * 4 ^ n) ≤
      (n.factorial : ℝ) * ∏ j ∈ range (n + 1), ((2 * n + 1 : ℝ) - j) := by
    linarith
  exact le_of_mul_le_mul_left h4 hpos

lemma prod_le_fact (A : ℕ) : ∀ M : ℕ, ∏ j ∈ range (M + 1), (A + j) ≤ (A + M).factorial := by
  intro M
  induction M with
  | zero => simpa using Nat.self_le_factorial A
  | succ M ih =>
    rw [prod_range_succ, ← add_assoc, Nat.factorial_succ, mul_comm (A + M + 1)]
    exact Nat.mul_le_mul ih le_rfl

lemma fact_le (A M : ℕ) : (A + M).factorial ≤ M.factorial * (A + M) ^ A := by
  have h := Nat.factorial_mul_descFactorial (n := A + M) (k := A) (by omega)
  have e : A + M - A = M := by omega
  rw [e] at h
  rw [← h]
  exact Nat.mul_le_mul le_rfl (Nat.descFactorial_le_pow _ _)

lemma exp_split (k : ℝ) (n : ℕ) :
    Real.exp (k * (2 * n + 1)) = Real.exp k * Real.exp (2 * k) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma q_lt_one {k : ℝ} (hk : k < Real.log 2) : Real.exp (2 * k) / 4 < 1 := by
  have h : Real.exp (2 * k) < Real.exp (2 * Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, Real.exp_log]
    · norm_num
    · norm_num
  rw [div_lt_one (by norm_num)]
  linarith

lemma vanish {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hint : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) {c k : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) (hk : k < Real.log 2) :
    ∃ N : ℕ, ∀ n ≥ N, D f (2 * n + 1) n = 0 := by
  set q := Real.exp (2 * k) / 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := q_lt_one hk
  have hbound : ∀ n : ℕ, ‖(n.factorial : ℂ) * D f (2 * n + 1) n‖ ≤
      c * Real.exp k * ((2 * n + 1) * q ^ n) := by
    intro n
    have hD := D_bound hb (R := 2 * n + 1) (n := n) (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
    have hp := key_comb n
    have hpos : (0 : ℝ) < ∏ j ∈ range (n + 1), ((2 * n + 1 : ℝ) - j) := by
      have : (0 : ℝ) < n.factorial * 4 ^ n := by positivity
      linarith
    set p := ∏ j ∈ range (n + 1), ((2 * n + 1 : ℝ) - j) with hpdef
    set X := c * Real.exp (k * (2 * n + 1)) with hX
    have hX0 : 0 ≤ X := by positivity
    rw [norm_mul, Complex.norm_natCast]
    have hfp : (n.factorial : ℝ) / p ≤ 1 / 4 ^ n := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    calc (n.factorial : ℝ) * ‖D f (2 * n + 1) n‖
        ≤ n.factorial * ((2 * n + 1) * (X / p)) := by gcongr
      _ = (2 * n + 1) * X * (n.factorial / p) := by ring
      _ ≤ (2 * n + 1) * X * (1 / 4 ^ n) := by gcongr
      _ = c * Real.exp k * ((2 * n + 1) * q ^ n) := by
        rw [hX, exp_split, hq, div_pow]
        field_simp
  have t1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have t3 : Tendsto (fun n : ℕ => c * Real.exp k * (2 * ((n : ℝ) ^ 1 * q ^ n) + q ^ n)) atTop
      (𝓝 (c * Real.exp k * (2 * 0 + 0))) := ((t1.const_mul 2).add t2).const_mul _
  rw [show c * Real.exp k * (2 * 0 + 0) = (0 : ℝ) by ring] at t3
  have t4 := t3.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp t4
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hint' := integrality hf hint (R := 2 * n + 1) n (by linarith)
  obtain ⟨m, hm⟩ := RingHom.mem_range.mp hint'
  simp only [eq_intCast] at hm
  have h2 := hbound n
  rw [← hm, Complex.norm_intCast] at h2
  have h3 : |(m : ℝ)| < 1 := by
    have : c * Real.exp k * ((2 * n + 1) * q ^ n) =
        c * Real.exp k * (2 * ((n : ℝ) ^ 1 * q ^ n) + q ^ n) := by ring
    linarith
  have h4 : |m| < 1 := by exact_mod_cast h3
  rw [Int.abs_lt_one_iff] at h4
  rw [h4] at hm
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  simp only [Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hfac


theorem polya : ∀ (f : ℂ → ℂ) (c k : ℝ),
      Differentiable ℂ f → 0 ≤ c →
      (∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) →
      k < Real.log 2 →
      (∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) →
      ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = f z := by
  intro f c k hf hc hb hk hint
  obtain ⟨N, hN⟩ := vanish hf hint hc hb hk
  refine ⟨∑ n ∈ range N, Polynomial.C (D f (2 * n + 1) n) *
      ∏ j ∈ range n, (Polynomial.X - Polynomial.C (j : ℂ)), fun z => ?_⟩
  have hPz : (∑ n ∈ range N, Polynomial.C (D f (2 * n + 1) n) *
      ∏ j ∈ range n, (Polynomial.X - Polynomial.C (j : ℂ))).eval z =
      ∑ n ∈ range N, D f (2 * n + 1) n * Q n z := by
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, Q]
  rw [hPz]
  set q := Real.exp (2 * k) / 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := q_lt_one hk
  set A : ℕ := ⌈‖z‖⌉₊ + 1 with hAdef
  have hA : ‖z‖ < A := by
    have := Nat.le_ceil ‖z‖
    rw [hAdef]
    push_cast
    linarith
  have hbound : ∀ M : ℕ, max A N ≤ M →
      ‖f z - ∑ n ∈ range N, D f (2 * n + 1) n * Q n z‖ ≤
        2 * (c * Real.exp k) * 2 ^ A * ((M : ℝ) ^ A * q ^ M) := by
    intro M hM
    have hAM : A ≤ M := le_trans (le_max_left _ _) hM
    have hNM : N ≤ M := le_trans (le_max_right _ _) hM
    have hAM' : (A : ℝ) ≤ M := by exact_mod_cast hAM
    have hzR : ‖z‖ < 2 * (M : ℝ) + 1 := by linarith
    have hmR : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) + 1 := by push_cast; linarith
    have hH := hermite hf hzR (M + 1) hmR
    have hsum : ∑ n ∈ range (M + 1), D f (2 * M + 1) n * Q n z =
        ∑ n ∈ range N, D f (2 * n + 1) n * Q n z := by
      have e1 : ∑ n ∈ range (M + 1), D f (2 * M + 1) n * Q n z =
          ∑ n ∈ range (M + 1), D f (2 * n + 1) n * Q n z := by
        apply sum_congr rfl
        intro n hn
        have hn' : n ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hn)
        have hn'' : (n : ℝ) ≤ M := by exact_mod_cast hn'
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [Rindep hf n (2 * M + 1) (2 * n + 1) (by linarith) (by linarith)]
      rw [e1]
      symm
      apply sum_subset (Finset.range_subset_range.mpr (by omega))
      intro n _ hn2
      have : N ≤ n := by simpa using hn2
      rw [hN n this, zero_mul]
    rw [hsum] at hH
    rw [hH]
    have hE := E_bound hb hzR hmR
    have hQz : ‖Q (M + 1) z‖ ≤ (M.factorial : ℝ) * ((A : ℝ) + M) ^ A := by
      calc ‖Q (M + 1) z‖ ≤ ∏ j ∈ range (M + 1), (‖z‖ + j) := norm_Q_le _ _
        _ ≤ ∏ j ∈ range (M + 1), ((A : ℝ) + j) := by
          apply Finset.prod_le_prod
          · intro j _
            positivity
          · intro j _
            linarith
        _ ≤ (((A + M).factorial : ℕ) : ℝ) := by exact_mod_cast prod_le_fact A M
        _ ≤ ((M.factorial * (A + M) ^ A : ℕ) : ℝ) := by exact_mod_cast fact_le A M
        _ = (M.factorial : ℝ) * ((A : ℝ) + M) ^ A := by push_cast; ring
    have hp := key_comb M
    set p := ∏ j ∈ range (M + 1), ((2 * M + 1 : ℝ) - j) with hpdef
    have hpos : 0 < p := by
      have : (0 : ℝ) < M.factorial * 4 ^ M := by positivity
      linarith
    set X := c * Real.exp (k * (2 * M + 1)) with hX
    have hX0 : 0 ≤ X := by positivity
    set Y := ‖Q (M + 1) z‖ with hY
    have hY0 : 0 ≤ Y := norm_nonneg _
    have hzpos : 0 < 2 * (M : ℝ) + 1 - ‖z‖ := by linarith
    have h1 : (2 * (M : ℝ) + 1) / (2 * M + 1 - ‖z‖) ≤ 2 := by
      rw [div_le_iff₀ hzpos]
      linarith
    have hAM2 : ((A : ℝ) + M) ^ A ≤ 2 ^ A * (M : ℝ) ^ A := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have h2 : Y / p ≤ 2 ^ A * (M : ℝ) ^ A / 4 ^ M := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      calc Y * 4 ^ M ≤ (M.factorial * ((A : ℝ) + M) ^ A) * 4 ^ M := by gcongr
        _ ≤ (M.factorial * (2 ^ A * (M : ℝ) ^ A)) * 4 ^ M := by gcongr
        _ = 2 ^ A * (M : ℝ) ^ A * (M.factorial * 4 ^ M) := by ring
        _ ≤ 2 ^ A * (M : ℝ) ^ A * p := by gcongr
    calc ‖E f (2 * M + 1) (M + 1) z‖
        ≤ (2 * M + 1) * (Y * X / ((2 * M + 1 - ‖z‖) * p)) := hE
      _ = ((2 * M + 1) / (2 * M + 1 - ‖z‖)) * ((Y / p) * X) := by
          field_simp
      _ ≤ 2 * ((2 ^ A * (M : ℝ) ^ A / 4 ^ M) * X) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hX0)
            (mul_nonneg (div_nonneg hY0 hpos.le) hX0) (by norm_num)
      _ = 2 * (c * Real.exp k) * 2 ^ A * ((M : ℝ) ^ A * q ^ M) := by
          rw [hX, exp_split, hq, div_pow]
          ring
  have htend : Tendsto (fun M : ℕ => 2 * (c * Real.exp k) * 2 ^ A * ((M : ℝ) ^ A * q ^ M))
      atTop (𝓝 0) := by
    have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one A (r := q)
      (by rw [abs_of_pos hq0]; exact hq1)).const_mul (2 * (c * Real.exp k) * 2 ^ A)
    rwa [mul_zero] at t
  have hle : ‖f z - ∑ n ∈ range N, D f (2 * n + 1) n * Q n z‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨max A N, hbound⟩)
  have h0 := norm_le_zero_iff.mp hle
  rw [sub_eq_zero] at h0
  exact h0.symm

end PolyaMO

theorem OMA.solution : type_of% @OMA.S_mo_87647.main := PolyaMO.polya
