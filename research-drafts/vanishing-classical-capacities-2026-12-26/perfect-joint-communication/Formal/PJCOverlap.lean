import PJCGram
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Gram estimate on the Johnson scheme

Bound a sum of squares of self-adjoint operators by overlap row sums.
Count every fixed-size support by its removed and inserted elements.
-/

namespace PerfectJoint.Gram
open Finset
open scoped InnerProductSpace

noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma row_energy (S : Finset I) (g : I → I → ℝ) (v : I → ℝ)
    (hsym : ∀ i ∈ S, ∀ j ∈ S, g i j = g j i)
    {R : ℝ} (hrow : ∀ i ∈ S, ∑ j ∈ S, g i j ≤ R) :
    (∑ i ∈ S, ∑ j ∈ S, g i j * (v i ^ 2 + v j ^ 2) / 2)
      ≤ R * ∑ i ∈ S, v i ^ 2 := by
  have first : (∑ i ∈ S, ∑ j ∈ S, g i j * v i ^ 2) ≤ R * ∑ i ∈ S, v i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have second : (∑ i ∈ S, ∑ j ∈ S, g i j * v j ^ 2) ≤ R * ∑ i ∈ S, v i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) first
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    rw [hsym j hj i hi]
  simp only [mul_add, ← sum_div, sum_add_distrib]
  linarith only [first, second]

/-- The proof bounds the energy of the sum at a vector. No eigenvector
or choice of a largest nonempty block is required. -/
theorem gram_norm (S : Finset I) (A : I → E →L[ℂ] E)
    (self : ∀ i ∈ S, ∀ x y, ⟪A i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ)
    (g : I → I → ℝ) (sym : ∀ i ∈ S, ∀ j ∈ S, g i j = g j i)
    (entryBound : ∀ i ∈ S, ∀ j ∈ S, ‖(A i).comp (A j)‖ ≤ g i j)
    {R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i ∈ S, ∑ j ∈ S, g i j ≤ R) :
    ‖∑ i ∈ S, (A i).comp (A i)‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  rw [_root_.sum_apply]
  let B := fun i => A i (A i x)
  let y := ∑ i ∈ S, B i
  change ‖y‖ ≤ R * ‖x‖
  have atom (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      (⟪B i, B j⟫_ℂ).re ≤ g i j * (‖A i x‖ ^ 2 + ‖A j x‖ ^ 2) / 2 := by
    have e := entryBound i hi j hj
    have hg := (norm_nonneg _).trans e
    have op : ‖A i (A j (A j x))‖ ≤ g i j * ‖A j x‖ :=
      le_trans (((A i).comp (A j)).le_opNorm _) (mul_le_mul_of_nonneg_right e (norm_nonneg _))
    dsimp [B]
    rw [self i hi]
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left op (norm_nonneg _))
    nlinarith only [mul_nonneg hg (sq_nonneg (‖A i x‖ - ‖A j x‖))]
  have trace : ∑ i ∈ S, ‖A i x‖ ^ 2 = (⟪x, y⟫_ℂ).re := by
    unfold y
    rw [inner_sum, Complex.re_sum]
    apply sum_congr rfl
    intro i hi
    unfold B
    rw [← self i hi]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have h : ‖y‖ ^ 2 ≤ R * (‖x‖ * ‖y‖) := by
    calc
      ‖y‖ ^ 2 = (⟪y, y⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ∑ i ∈ S, ∑ j ∈ S, (⟪B i, B j⟫_ℂ).re := by
        simp only [y, sum_inner, inner_sum, Complex.re_sum]
        exact sum_comm
      _ ≤ _ := by
        refine le_trans (sum_le_sum (fun i hi => sum_le_sum (atom i hi))) ?_
        apply le_trans (row_energy S g (fun i => ‖A i x‖) sym hrow)
        rw [trace]
        exact mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜 := ℂ) _ _) hR
  rcases (norm_nonneg y).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  · rw [sq, ← mul_assoc] at h
    exact (mul_le_mul_iff_left₀ hp).mp h


section Johnson
variable {V : Type} [DecidableEq V] {U T : Finset V} {k : ℕ}

theorem johnson_count (h : T ∈ U.powersetCard k) (u : ℕ) :
    #((U.powersetCard k).filter (fun S => #(T \ S) = u)) ≤
    k.choose u * (#U-k).choose u := by
  obtain ⟨htu, ht⟩ := mem_powersetCard.mp h
  have m : #((T.powersetCard u) ×ˢ ((U \ T).powersetCard u)) =
      k.choose u * (#U-k).choose u := by
    rw [card_product, card_powersetCard, card_powersetCard, card_sdiff_of_subset htu, ht]
  rw [← m]
  refine card_le_card_of_injOn (fun S => (T \ S, S \ T)) ?_ ?_
  · intro S hS
    obtain ⟨hs, he⟩ := mem_filter.mp hS
    obtain ⟨hsu, hsk⟩ := mem_powersetCard.mp hs
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, he⟩, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · exact fun x hx => mem_sdiff.mpr ⟨hsu (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · exact (card_sdiff_comm (hsk.trans ht.symm)).trans he
  · intro S _ S' _ eq
    have first : T \ S = T \ S' := congrArg Prod.fst eq
    have second : S \ T = S' \ T := congrArg Prod.snd eq
    ext x
    by_cases hx : x ∈ T
    · simpa only [mem_sdiff, hx, true_and, not_iff_not]
        using (show x ∈ T \ S ↔ x ∈ T \ S' from by rw [first])
    · simpa only [mem_sdiff, hx, not_false_eq_true, and_true]
        using (show x ∈ S \ T ↔ x ∈ S' \ T from by rw [second])

lemma johnson_row (h : T ∈ U.powersetCard k) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ S ∈ U.powersetCard k, f #(T \ S)) ≤
      ∑ u ∈ range (k+1), f u * k.choose u * (#U-k).choose u := by
  have hm : ∀ S ∈ U.powersetCard k, #(T \ S) ∈ range (k+1) := by
    intro S _
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp h).2]
    exact card_le_card sdiff_subset
  rw [← sum_fiberwise_of_maps_to (g := fun S => #(T \ S)) hm]
  apply sum_le_sum
  intro u _
  calc
    _ = #((U.powersetCard k).filter (fun S => #(T \ S) = u)) * f u := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun S hs => congrArg f (mem_filter.mp hs).2)
    _ ≤ ((k.choose u * (#U-k).choose u : ℕ) : ℝ) * f u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast johnson_count h u) (hf u)
    _ = _ := by push_cast; ring

theorem support_norm (U : Finset V) (k : ℕ) (A : Finset V → E →L[ℂ] E)
    (self : ∀ T ∈ U.powersetCard k, ∀ x y, ⟪A T x, y⟫_ℂ = ⟪x, A T y⟫_ℂ)
    (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (overlap : ∀ T ∈ U.powersetCard k, ∀ S ∈ U.powersetCard k,
        ‖(A T).comp (A S)‖ ≤ f #(T \ S)) :
    ‖∑ T ∈ U.powersetCard k, (A T).comp (A T)‖ ≤
      ∑ u ∈ range (k+1), f u * k.choose u * (#U-k).choose u := by
  apply gram_norm _ A self (fun T S => f #(T \ S)) _ overlap
  · exact sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (hf u) (by positivity)) (by positivity))
  · exact fun _ hT => johnson_row hT f hf
  · intro T hT S hS
    exact congrArg f (card_sdiff_comm ((mem_powersetCard.mp hT).2.trans
      (mem_powersetCard.mp hS).2.symm))

end Johnson

/-- First estimate the two single factors. For the second estimate the
trace is taken in the *one* enlargement of their union, whose size
uses k+u. The last factor comes from k-u labels in the intersection. -/
theorem two_bounds {a k u : ℕ} (hu : u ≤ k) {b α G d : ℝ} (hα : 0 ≤ α)
    (single : G ≤ (2:ℝ) ^ (d + b*k + α*(a+k)/2))
    (common : G ^ 2 ≤ (2:ℝ)^d *
       (2:ℝ)^(b*((k:ℝ)+u) + α*(a+(k:ℝ)+u)/2) *
       (2:ℝ)^(2*b*((k:ℝ)-u))) :
    G ≤ entry a k u b α d := by
  have hp : (0:ℝ) < 2 := by norm_num
  unfold entry
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min single ?_
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans common
  rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hok : 0 ≤ (a:ℝ)+k-u := by
    have : (u:ℝ) ≤ k := by exact_mod_cast hu
    linarith [Nat.cast_nonneg (α := ℝ) a]
  push_cast
  linarith only [mul_nonneg hα hok]

/-- From the weighted coefficient majorization and two trace estimates to
the scalar majorant at a fixed block length. -/
theorem major_from_squares {V : Type} [DecidableEq V] (U : Finset V)
    (a : ℕ) {b α r X d : ℝ} (hα : 0 ≤ α)
    (A : Finset V → E →L[ℂ] E)
    (self : ∀ T ⊆ U, ∀ x y, ⟪A T x, y⟫_ℂ = ⟪x, A T y⟫_ℂ)
    (single : ∀ k, ∀ T ∈ U.powersetCard k, ∀ S ∈ U.powersetCard k,
      ‖(A T).comp (A S)‖ ≤ (2:ℝ) ^ (d + b*k + α*(a+k)/2))
    (common : ∀ k, ∀ T ∈ U.powersetCard k, ∀ S ∈ U.powersetCard k,
      ‖(A T).comp (A S)‖ ^ 2 ≤ (2:ℝ)^d *
        (2:ℝ)^(b*↑(#(T ∪ S)) + α*(a+↑(#(T ∪ S)))/2) * (2:ℝ)^(2*b*↑(#(T ∩ S))))
    (coeff : X ≤ ∑ k ∈ range (#U+1),
      (2:ℝ)^(-(b+r)*k) * ‖∑ T ∈ U.powersetCard k, (A T).comp (A T)‖) :
    X ≤ major a #U b α r d := by
  apply le_trans coeff
  apply sum_le_sum
  intro k _
  have bound : ‖∑ T ∈ U.powersetCard k, (A T).comp (A T)‖ ≤
      ∑ u ∈ range (k+1), entry a k u b α d * k.choose u * (#U-k).choose u := by
    refine support_norm U k A (fun _ h => self _ (mem_powersetCard.mp h).1)
      (fun u => entry a k u b α d) (fun u => ?_) ?_
    · unfold entry; positivity
    intro T ht S hs
    have et := (mem_powersetCard.mp ht).2
    have es := (mem_powersetCard.mp hs).2
    have hd := card_sdiff_add_card_inter T S
    have hb := card_union_add_card_inter T S
    have hu : #(T \ S) ≤ k := by omega
    apply two_bounds hu hα (single k T ht S hs)
    have c := common k T ht S hs
    rw [show #(T ∪ S) = k + #(T \ S) by omega, show #(T ∩ S) = k - #(T \ S) by omega,
        Nat.cast_add, Nat.cast_sub hu, ← add_assoc (a:ℝ)] at c
    exact c
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl (fun u _ => by ring))

end
end PerfectJoint.Gram
