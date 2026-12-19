import FiniteMemory.Clocks

/-! The affected-start count, dependence windows, and density comparison
for the binary marker construction. -/

namespace FiniteMemory.Binary
open Finset
noncomputable section

theorem window (a L t : ℤ) (h : a ≤ t+L+1) (hp : t+2 ≤ a) :
    a-L-1 ≤ t ∧ t ≤ a-2 := by omega

theorem unique_start {a L s t : ℤ}
    (hs : a-L-1 ≤ s ∧ s ≤ a-2) (ht : a-L-1 ≤ t ∧ t ≤ a-2)
    (h : s ≠ t → s+L ≤ t ∨ t+L ≤ s) : s = t := by
  by_contra he
  specialize h he
  omega

theorem payload_window {j t L : ℤ} (h : t+2 ≤ j ∧ j ≤ t+L-1) :
    j-L+1 ≤ t ∧ t ≤ j-2 ∧ t+L+1 ≤ j+L-1 := by omega

theorem disjoint_windows {i j L d : ℤ}
    (h : max (2*L-2) (d+L-3) < j-i) :
    i+L-1 < j-L+1 ∧ i-2+d < j-L+1 := by
  rw [max_lt_iff] at h
  omega

theorem one_dependent {L : ℤ} :
    max (2*L-2) (L+L-3) = 2*L-2 := by omega

theorem density_ratio {η D A B : ℝ} (hη : 0 ≤ η) (he : η < 1) (hd : 0 < D)
    (ha : (1-η)*D ≤ A ∧ A ≤ (1+η)*D)
    (hb : (1-η)*D ≤ B ∧ B ≤ (1+η)*D) :
    (1-η)/2 ≤ A/(A+B) ∧ A/(A+B) ≤ (1+η)/2 := by
  have hL := sub_pos.mpr he
  have hU : 0 ≤ 1+η := by linarith
  have hp := mul_pos hL hd
  have hAB : 0 < A+B := by linarith [ha.1,hb.1]
  rw [le_div_iff₀ hAB,div_le_iff₀ hAB]
  constructor
  · have h := mul_le_mul_of_nonneg_left hb.2 hL.le
    have g := mul_le_mul_of_nonneg_left ha.1 hU
    linarith
  · have h := mul_le_mul_of_nonneg_left ha.2 hL.le
    have g := mul_le_mul_of_nonneg_left hb.1 hU
    linarith

theorem weighted_completions {ι : Type} [Fintype ι] (w D F G : ι → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (he : η < 1)
    (hw : ∀ i, 0 ≤ w i) (hd : 0 < ∑ i, w i * D i)
    (hf : ∀ i, (1-η)*D i ≤ F i ∧ F i ≤ (1+η)*D i)
    (hg : ∀ i, (1-η)*D i ≤ G i ∧ G i ≤ (1+η)*D i) :
    let A := ∑ i, w i * F i
    let B := ∑ i, w i * G i
    (1-η)/2 ≤ A/(A+B) ∧ A/(A+B) ≤ (1+η)/2 := by
  have sum_bounds (T : ι → ℝ) (ht : ∀ i, (1-η)*D i ≤ T i ∧ T i ≤ (1+η)*D i) :
      (1-η)*(∑ i, w i * D i) ≤ ∑ i, w i * T i ∧
      (∑ i, w i * T i) ≤ (1+η)*(∑ i, w i * D i) := by
    rw [mul_sum,mul_sum]
    constructor
    · apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht i).1 (hw i)
    · apply sum_le_sum
      intro i _
      rw [mul_left_comm (1+η)]
      exact mul_le_mul_of_nonneg_left (ht i).2 (hw i)
  exact density_ratio hη he hd (sum_bounds F hf) (sum_bounds G hg)

theorem residual_relative_error {m a κ S : ℝ} (ha : 0 ≤ a) (hm : 2*a < m)
    (hk : 0 ≤ κ) (hs : |S-a| ≤ 4*κ*a) :
    |(m-S)/(m-a)-1| ≤ 4*κ := by
  have h : 0 < m-a := by linarith
  rw [show (m-S)/(m-a)-1 = (a-S)/(m-a) by field_simp; ring,abs_div,abs_of_pos h,abs_sub_comm]
  exact (div_le_iff₀ h).mpr (hs.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

end
end FiniteMemory.Binary
