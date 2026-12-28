import PJCEntropy

/-!
# Spectral types and the reference entropy discount

Tensor copies have product eigenvalues. Measuring only label counts gives
a uniform distribution in each nonzero branch. Zero eigenvalues, repeated
labels, empty fibres and strings of length zero need no conventions beyond
Lean's total logarithm. The last step uses a real limit at fixed dimension.
-/
namespace PerfectJoint.Types
open Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I]

def H (p : I → ℝ) := -∑ i, p i * Real.logb 2 (p i)

theorem H_le {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    H p ≤ Real.logb 2 (Fintype.card I) := by
  have t := Entropy.log_mean p (fun i => (p i)⁻¹) hp h1 (fun _ h => inv_pos.mpr h)
  have e : (∑ i, p i * (p i)⁻¹) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum fun i _ => by
        by_cases h : p i = 0
        · simp [h]
        · exact le_of_eq (mul_inv_cancel₀ h)
      _ = _ := by simp
  have pos : 0 < ∑ i, p i * (p i)⁻¹ := by
    obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by rw [h1]; norm_num)
    have hi := (hp i).lt_of_ne (Ne.symm hne)
    exact sum_pos' (fun k _ => mul_nonneg (hp k) (inv_nonneg.mpr (hp k)))
      ⟨i, mem_univ _, mul_pos hi (inv_pos.mpr hi)⟩
  simp only [H, Real.logb, ← mul_div_assoc, ← sum_div, ← neg_div]
  simp only [Real.log_inv, mul_neg, sum_neg_distrib] at t
  exact div_le_div_of_nonneg_right (t.trans (Real.log_le_log pos e)) (Real.log_pos (by norm_num)).le

def copies (p : I → ℝ) (j : ℕ) (x : Fin j → I) := ∏ i, p (x i)

lemma copies_sum {p : I → ℝ} (h1 : ∑ i, p i = 1) (j : ℕ) :
    ∑ x, copies p j x = 1 := by
  simpa only [copies, h1, prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : Fin j => I) (fun _ i => p i)).symm

lemma mul_log (x y : ℝ) : x*y*Real.logb 2 (x*y) =
    x*Real.logb 2 x*y + x*(y*Real.logb 2 y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.logb_mul hx hy]
  ring

theorem H_copies {p : I → ℝ} (h1 : ∑ i, p i = 1) (j : ℕ) :
    H (copies p j) = j * H p := by
  induction j with
  | zero => simp [H, copies]
  | succ j ih =>
    unfold H at *
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => I)), Fintype.sum_prod_type]
    have cons (i : I) (x : Fin j → I) :
        copies p (j+1) (Fin.cons i x) = p i * copies p j x := by
      simp [copies, Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, cons, mul_log, sum_add_distrib, ← mul_sum,
      copies_sum h1, mul_one, ← sum_mul, h1, one_mul, Nat.cast_succ]
    linarith only [ih]

variable [DecidableEq I] {j : ℕ}

abbrev TypeOf (I : Type) (j : ℕ) := I → Fin (j+1)

def counts (x : Fin j → I) : TypeOf I j := fun i =>
  ⟨#{k | x k = i}, Nat.lt_succ_of_le (by simpa using
    (card_le_card (filter_subset (fun k => x k = i) univ)))⟩

def fibre (t : TypeOf I j) := univ.filter fun x : Fin j → I => counts x = t

def weight (p : I → ℝ) (t : TypeOf I j) := ∏ i, (p i) ^ (t i).val

def prob (p : I → ℝ) (t : TypeOf I j) := (#(fibre t) : ℝ) * weight p t

theorem uniform (p : I → ℝ) (x : Fin j → I) :
    copies p j x = weight p (counts x) := by
  unfold copies weight counts
  rw [← prod_fiberwise univ x (fun k => p (x k))]
  apply prod_congr rfl
  intro i _
  rw [← prod_const]
  exact prod_congr rfl (fun k hk => congrArg p (mem_filter.mp hk).2)

lemma collapse (p : I → ℝ) (f : ℝ → ℝ) :
    (∑ x, f (copies p j x)) = ∑ t : TypeOf I j, (#(fibre t) : ℝ) * f (weight p t) := by
  rw [← sum_fiberwise univ counts (fun x => f (copies p j x))]
  apply sum_congr rfl
  intro t _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun x hx => by rw [uniform, (mem_filter.mp hx).2])

lemma prob_sum {p : I → ℝ} (h1 : ∑ i, p i = 1) (j : ℕ) :
    ∑ t : TypeOf I j, prob p t = 1 :=
  (collapse (j := j) p id).symm.trans (copies_sum h1 j)

lemma prob_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (t : TypeOf I j) :
    0 ≤ prob p t := mul_nonneg (by positivity)
      (prod_nonneg fun i _ => pow_nonneg (hp i) _)

theorem decomposition {p : I → ℝ} (h1 : ∑ i, p i = 1) (j : ℕ) :
    j * H p = H (prob (j := j) p) +
      ∑ t : TypeOf I j, prob p t * Real.logb 2 #(fibre t) := by
  rw [← H_copies h1, H, collapse (j := j) p (fun w => w * Real.logb 2 w), H]
  simp only [prob, mul_log, sum_add_distrib]
  have h : ∑ t : TypeOf I j, (#(fibre t) : ℝ) * Real.logb 2 #(fibre t) * weight p t =
      ∑ t : TypeOf I j, (#(fibre t) : ℝ) * weight p t * Real.logb 2 #(fibre t) :=
    sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

/-- A branch uses the logarithm of the rank of its own reference.
The average output entropy condition holds by purifying before
projecting and applying concavity to the untouched system. -/
theorem finite_cost {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (j : ℕ) {B W A c : ℝ} (hc : c ≤ 1)
    (E : TypeOf I j → ℝ) (purify : ∑ t, prob p t * E t ≤ j * W)
    (branch : ∀ t, 0 < prob p t →
      j * B + Real.logb 2 #(fibre t) - E t ≤ j * A + c * Real.logb 2 #(fibre t)) :
    j * (B + H p - W) ≤ j * (A + c * H p) +
      (1-c) * (Fintype.card I : ℝ) * Real.logb 2 ((j : ℝ)+1) := by
  have hs := prob_sum h1 j
  have h0 := fun t : TypeOf I j => prob_nonneg hp t
  have h := H_le h0 hs
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Real.logb_pow] at h
  have mix : (∑ t : TypeOf I j, prob p t *
      (j * B + Real.logb 2 #(fibre t) - E t)) ≤
      ∑ t : TypeOf I j, prob p t * (j * A + c * Real.logb 2 #(fibre t)) := by
    refine sum_le_sum (fun t _ => ?_)
    rcases (h0 t).eq_or_lt with hz | ht
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (branch t ht) ht.le
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, one_mul,
    show ∀ t : TypeOf I j, prob p t * (c * Real.logb 2 #(fibre t)) =
       c * (prob p t * Real.logb 2 #(fibre t)) from fun _ => by ring, ← mul_sum] at mix
  have hcost := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc)
  have hdec := congrArg (fun x => (1-c) * x) (decomposition h1 j)
  linarith only [mix, hdec, hcost, purify]

lemma remove_log {X Y K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ j : ℕ, 0 < j → j * X ≤ j * Y + K * Real.logb 2 ((j : ℝ)+1)) :
    X ≤ Y := by
  have ht : Tendsto (fun j : ℕ => Real.log (j : ℝ) / (j : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun j : ℕ =>
      Y + (2 * K / Real.log 2) * (Real.log (j : ℝ) / (j : ℝ))) atTop (𝓝 Y) := by
    simpa using ht.const_mul (2 * K / Real.log 2) |>.const_add Y
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 2] with j hj
  have h2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < (j:ℝ) := by linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show 0 < (j:ℝ)+1 by positivity) (show (j:ℝ)+1 ≤ (j:ℝ)^2 by nlinarith)
  rw [Real.logb_pow, Nat.cast_ofNat] at hlog
  rw [show (2 * K / Real.log 2) * (Real.log (j:ℝ) / (j:ℝ)) =
      K * (2 * Real.logb 2 (j:ℝ)) / j by unfold Real.logb; ring,
      ← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith only [bound j (by omega), mul_le_mul_of_nonneg_left hlog hK]

/-- The coefficient of the reference entropy is preserved, at the
original block length, after removing the sublinear term. -/
theorem discount {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {B W A c : ℝ} (hc : c ≤ 1)
    (branches : ∀ j : ℕ, 0 < j → ∃ E : TypeOf I j → ℝ,
       (∑ t, prob p t * E t ≤ j * W) ∧
       ∀ t, 0 < prob p t →
        j * B + Real.logb 2 #(fibre t) - E t ≤ j * A + c * Real.logb 2 #(fibre t)) :
    B + H p - W ≤ A + c * H p := by
  apply remove_log (mul_nonneg (sub_nonneg.mpr hc)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I)))
  intro j hj
  obtain ⟨E, hE, h⟩ := branches j hj
  exact finite_cost hp h1 j hc E hE h

end
end PerfectJoint.Types
