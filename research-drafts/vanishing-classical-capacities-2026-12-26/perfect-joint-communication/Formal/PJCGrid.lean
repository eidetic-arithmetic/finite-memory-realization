import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Independent row and column sampling

We work with entropy deficits, so strong subadditivity gives increasing
increments. Sampling masks can carry any real weights. The proof uses
independence between the two samplers and balanced marginal probabilities
within each side. It assumes no independence of the underlying systems.
-/

namespace PerfectJoint.Grid
open Finset
noncomputable section

variable {A B I K : Type} [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype K]

def Increasing (f : Finset A → ℝ) : Prop :=
  ∀ a s t, s ⊆ t → a ∉ t → f (insert a s) - f s ≤ f (insert a t) - f t

/-- A fractional, balanced family of subsets. -/
structure Sampler (I A : Type) [Fintype I] [DecidableEq A] (p : ℝ) where
  wt : I → ℝ
  mask : I → Finset A
  prob : ∀ i, 0 ≤ wt i
  unit : ∑ i, wt i = 1
  balance : ∀ a, (∑ i, if a ∈ mask i then wt i else 0) = p

variable {p q : ℝ}

theorem sample (P : Sampler I A p) (f : Finset A → ℝ) (hf : Increasing f) (S : Finset A) :
    ∑ i, P.wt i * f (S ∩ P.mask i) ≤ p * f S + (1-p) * f ∅ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [empty_inter, ← sum_mul, P.unit]
    exact le_of_eq (by ring)
  | @insert a S ha ih =>
    have atom (i : I) :
        P.wt i * f (insert a S ∩ P.mask i) ≤
        P.wt i * f (S ∩ P.mask i) +
        (if a ∈ P.mask i then P.wt i else 0) * (f (insert a S) - f S) := by
      by_cases h : a ∈ P.mask i
      · rw [insert_inter_of_mem h, ite_eq_left h]
        have b := mul_le_mul_of_nonneg_left
          (hf a (S ∩ P.mask i) S inter_subset_left ha) (P.prob i)
        linarith only [b]
      · rw [insert_inter_of_notMem h, ite_eq_right h, zero_mul, add_zero]
    apply le_trans (sum_le_sum (fun i _ => atom i))
    rw [sum_add_distrib, ← sum_mul, P.balance]
    linarith only [ih]

/-- Sampled expectations are nested, which says exactly that the column
distribution is the same for every row choice. -/
def mean (P : Sampler I A p) (Q : Sampler K B q)
    (f : Finset A → Finset B → ℝ) (S : Finset A) (T : Finset B) : ℝ :=
  ∑ j, Q.wt j * ∑ i, P.wt i * f (S ∩ P.mask i) (T ∩ Q.mask j)

theorem independently (P : Sampler I A p) (Q : Sampler K B q)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset A → Finset B → ℝ)
    (hA : ∀ T, Increasing (fun S => f S T)) (hB : ∀ S, Increasing (f S))
    (S : Finset A) (T : Finset B) :
    mean P Q f S T ≤ p * (q * f S T + (1-q) * f S ∅) +
              (1-p) * (q * f ∅ T + (1-q) * f ∅ ∅) := by
  apply le_trans (sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (sample P _ (hA (T ∩ Q.mask j)) S) (Q.prob j)))
  simp only [mul_add (Q.wt _), mul_left_comm (Q.wt _) p, mul_left_comm (Q.wt _) (1-p),
      sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (sample Q _ (hB S) T) hp)
    (mul_le_mul_of_nonneg_left (sample Q _ (hB ∅) T) (sub_nonneg.mpr hp'))

/-- The factor on r is 2(2/J-1/J²). The three full bounds can be
proved separately on the corresponding marginals. -/
theorem grid {J : ℝ} (hJ : 1 ≤ J)
    (P : Sampler I A (1/J)) (Q : Sampler K B (1/J))
    (f : Finset A → Finset B → ℝ)
    (hA : ∀ T, Increasing (fun S => f S T)) (hB : ∀ S, Increasing (f S))
    (S : Finset A) (T : Finset B) (n x y c r : ℝ)
    (empty : f ∅ ∅ = 0)
    (first : f S ∅ ≤ n*J^2*x + 2*r)
    (second : f ∅ T ≤ n*J^2*y + 2*r)
    (pair : f S T ≤ n*J^2*c + 2*r) :
    mean P Q f S T ≤ n*(c + (J-1)*(x+y)) + 2*(2/J-1/J^2)*r := by
  have hj : 0 < J := by linarith
  have h₁ : 0 ≤ 1/J := by positivity
  have h₂ : 1/J ≤ 1 := (div_le_iff₀ hj).mpr (by simpa using hJ)
  have h₃ := sub_nonneg.mpr h₂
  apply le_trans (independently P Q h₁ h₂ f hA hB S T)
  rw [empty]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left pair h₁)
      (mul_le_mul_of_nonneg_left first h₃)) h₁)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left second h₁) (le_refl _)) h₃))
  apply le_of_eq
  field_simp
  ring


section Labels

variable [Nonempty I]

def weight (d : I → ℝ) (i : I) := d i ^ 2 / ∑ j, d j ^ 2

lemma normal (d : I → ℝ) (hd : ∀ i, 0 < d i) : ∑ i, weight d i = 1 := by
  have h : 0 < ∑ i, d i ^ 2 := sum_pos (fun i _ => pow_pos (hd i) _) univ_nonempty
  simp only [weight, ← sum_div, div_self h.ne']

/-- The size-biased distribution realizes the logarithm of the exact
hybrid alphabet dimension. -/
theorem test_value (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    -(∑ i, weight d i * Real.logb 2 (weight d i)) +
      2 * (∑ i, weight d i * Real.logb 2 (d i)) = Real.logb 2 (∑ i, d i ^ 2) := by
  have h : 0 < ∑ i, d i ^ 2 := sum_pos (fun i _ => pow_pos (hd i) _) univ_nonempty
  have hlog (i : I) : Real.logb 2 (weight d i) =
      2 * Real.logb 2 (d i) - Real.logb 2 (∑ j, d j ^ 2) := by
    rw [weight, Real.logb_div (pow_pos (hd i) 2).ne' h.ne', Real.logb_pow]
    norm_num
  simp_rw [hlog, mul_sub, mul_left_comm (weight d _) (2:ℝ)]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, normal d hd]
  ring

theorem reference_charge (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    2 * (∑ i, weight d i * Real.logb 2 (d i)) ≤ Real.logb 2 (∑ i, d i ^ 2) := by
  have h : 0 < ∑ i, d i ^ 2 := sum_pos (fun i _ => pow_pos (hd i) _) univ_nonempty
  have e : ∑ i, weight d i * Real.logb 2 (weight d i) ≤ 0 := by
    apply sum_nonpos
    intro i _
    have hw : 0 < weight d i := div_pos (pow_pos (hd i) _) h
    have hw' : weight d i ≤ 1 := by
      rw [weight, div_le_iff₀ h, one_mul]
      exact single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have hn := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hw zero_lt_one).mpr hw'
    rw [Real.logb_one] at hn
    exact mul_nonpos_of_nonneg_of_nonpos hw.le hn
  linarith only [test_value d hd, e]

end Labels

/-- Elimination of the reference charge in the finite-error converse. -/
theorem finite_error (W J η r e n m cost info : ℝ) (hJ : 0 < J)
    (charge : 2*r ≤ W)
    (output : info ≤ n*(m+9*η)+6*r/J)
    (decoded : W - 2*e*W - cost ≤ info) :
    (1 - 2*e - 3/J)*W ≤ n*(m+9*η)+cost := by
  have h := div_le_div_of_nonneg_right (show 6*r ≤ 3*W by linarith only [charge]) hJ.le
  rw [mul_comm 3 W, mul_div_assoc W 3 J] at h
  linarith only [h, output, decoded]

theorem exact_limit (W J η n m : ℝ) (hn : 0 ≤ n) (hJ : 3 < J) (hη : 0 ≤ η)
    (size : 3*(m+100*η)/J ≤ η) (code : (1-3/J)*W ≤ n*(m+9*η)) :
    W ≤ n*(m+100*η) := by
  have hj : 0 < J := by linarith
  have h : 0 < 1-3/J := sub_pos.mpr ((div_lt_one hj).mpr hJ)
  apply (mul_le_mul_iff_right₀ h).mp
  apply le_trans code
  rw [mul_left_comm (1-3/J)]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [sub_mul, div_mul_eq_mul_div]
  linarith only [size, hη]

end
end PerfectJoint.Grid
