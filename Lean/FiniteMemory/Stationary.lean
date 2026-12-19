import Mathlib

/-! A stationary law for a finite column-stochastic matrix over any
ordered field, including the rationals. -/

namespace FiniteMemory
open Matrix Finset
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {r : ℕ} {T : Matrix (Fin r) (Fin r) K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem total_mulVec (hc : ∀ j, ∑ i, T i j = 1) (x : Fin r → K) :
    ∑ i, (T *ᵥ x) i = ∑ i, x i := by
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  simp only [← sum_mul,hc,one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fixed_vector (hr : 0 < r) (hc : ∀ j, ∑ i, T i j = 1) :
    ∃ v : Fin r → K, v ≠ 0 ∧ T *ᵥ v = v := by
  have h : (fun _ : Fin r => (1:K)) ᵥ* (T-1) = 0 := by
    rw [vecMul_sub,vecMul_one,sub_eq_zero]
    ext j
    simpa [vecMul_apply,dotProduct] using hc j
  have hn : (fun _ : Fin r => (1:K)) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he ⟨0,hr⟩)
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr
    (exists_vecMul_eq_zero_iff.mp ⟨_,hn,h⟩)
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at he
  exact ⟨v,hv,he⟩

theorem fixed_abs (hp : ∀ i j, 0 ≤ T i j) (hc : ∀ j, ∑ i, T i j = 1)
    (v : Fin r → K) (he : T *ᵥ v = v) : T *ᵥ |v| = |v| := by
  have h : ∀ i ∈ univ, |v| i ≤ (T *ᵥ |v|) i := by
    intro i _
    have hh : |(T *ᵥ v) i| ≤ (T *ᵥ |v|) i := by
      simp only [mulVec,dotProduct,Pi.abs_apply]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (hp i j)])
    rw [he] at hh
    exact hh
  exact funext fun i => ((sum_eq_sum_iff_of_le h).mp
    (total_mulVec hc |v|).symm i (mem_univ _)).symm

theorem stationary_law (hr : 0 < r) (hp : ∀ i j, 0 ≤ T i j)
    (hc : ∀ j, ∑ i, T i j = 1) :
    ∃ μ : Fin r → K, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧ T *ᵥ μ = μ := by
  obtain ⟨v,hv,he⟩ := fixed_vector hr hc
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hs : 0 < ∑ i, |v| i :=
    sum_pos' (fun i _ => abs_nonneg _) ⟨j,mem_univ j,abs_pos.mpr hj⟩
  refine ⟨(∑ i, |v| i)⁻¹ • |v|,?_,?_,?_⟩
  · intro i
    exact mul_nonneg (inv_nonneg.mpr hs.le) (abs_nonneg _)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ hs.ne']
  · rw [mulVec_smul,fixed_abs hp hc v he]

end
end FiniteMemory
