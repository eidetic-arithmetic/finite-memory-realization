import FiniteMemory.Process
import FiniteMemory.Stationary

/-! From finitely many normalized generators and nonnegative column
decompositions to a stationary hidden Markov model with the same series. -/

namespace FiniteMemory.Process
open Finset Matrix
noncomputable section

variable {ι V : Type} [AddCommGroup V] [Module ℝ V] {r : ℕ}

def project (g : Fin r → V) : (Fin r → ℝ) →ₗ[ℝ] V where
  toFun v := ∑ j, v j • g j
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' a v := by simp [mul_smul,smul_sum]

def total (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j
  map_add' v w := by simp [sum_add_distrib]
  map_smul' a v := by simp [mul_sum]

variable (M : ι → V →ₗ[ℝ] V) (τ : V →ₗ[ℝ] ℝ) (ξ : V)
    (g : Fin r → V) (N : ι → Matrix (Fin r) (Fin r) ℝ)

def Decomposes : Prop := ∀ i j, M i (g j) = ∑ k, N i k j • g k

theorem project_total (hg : ∀ j, τ (g j) = 1) :
    τ.comp (project g) = total r := by
  ext v
  simp [project,total,hg]

theorem project_step (h : Decomposes M g N) (i : ι) (v : Fin r → ℝ) :
    project g (Matrix.toLin' (N i) v) = M i (project g v) := by
  change ∑ k, ((N i).mulVec v) k • g k = M i (∑ j, v j • g j)
  simp only [Matrix.mulVec,dotProduct,sum_smul,map_sum,map_smul,h i,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

variable [Fintype ι]

theorem column_law (hr : Resets M τ ξ) (hx : τ ξ = 1) (hg : ∀ j, τ (g j) = 1)
    (h : Decomposes M g N) (j : Fin r) :
    ∑ k, (∑ i, N i) k j = 1 := by
  have eq : τ (∑ i, M i (g j)) = 1 := by rw [hr,hg,one_smul,hx]
  unfold Decomposes at h
  simp only [map_sum,hg,h,smul_eq_mul,map_smul,mul_one] at eq
  simp only [Matrix.sum_apply]
  rw [sum_comm]
  exact eq

/-- A reset presentation has an r-state classical model whenever each
image of a normalized generator is in their nonnegative span. -/
theorem finite_classical_model (hr : Resets M τ ξ) (hx : τ ξ = 1)
    (hrank : 0 < r) (hg : ∀ j, τ (g j) = 1)
    (hc : ∀ i j, ∃ u : Fin r → ℝ, (∀ k, 0 ≤ u k) ∧ M i (g j) = ∑ k, u k • g k) :
    ∃ (A : ι → Matrix (Fin r) (Fin r) ℝ) (μ : Fin r → ℝ),
      (∀ i k j, 0 ≤ A i k j) ∧ (∀ j, ∑ k, (∑ i, A i) k j = 1) ∧
      (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k) = 1 ∧ (∑ i, A i) *ᵥ μ = μ ∧
      ∀ w, weight (fun i => Matrix.toLin' (A i)) (total r) μ w = weight M τ ξ w := by
  choose u hu he using hc
  let A : ι → Matrix (Fin r) (Fin r) ℝ := fun i k j => u i j k
  have h : Decomposes M g A := he
  have ha := column_law M τ ξ g A hr hx hg h
  have hp : ∀ k j, 0 ≤ (∑ i, A i) k j := by
    intro k j
    simp only [Matrix.sum_apply]
    exact sum_nonneg (fun i _ => hu i j k)
  obtain ⟨μ,hm,h1,h2⟩ := stationary_law hrank hp ha
  refine ⟨A,μ,fun i k j => hu i j k,ha,hm,h1,h2,?_⟩
  intro w
  have hv : ∑ i, toLin' (A i) μ = μ := by
    simpa only [Matrix.toLin'_apply,Matrix.sum_mulVec] using h2
  have ht : τ (project g μ) = 1 := by
    rw [← LinearMap.comp_apply,project_total τ g hg]
    exact h1
  rw [← project_total τ g hg]
  exact lift_exact M τ ξ _ (project g) hr (project_step M g A h) μ hv ht w

end
end FiniteMemory.Process
