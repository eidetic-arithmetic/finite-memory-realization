import Mathlib

/-!
A chronological word acts on a column, with the first letter acting
first. A reset at an unobserved position gives both consistency laws
and the gap factorization. The last part treats arbitrary linear lifts.
-/

namespace FiniteMemory.Process
open Finset
noncomputable section
variable {ι V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def run (M : ι → V →ₗ[ℝ] V) : List ι → V →ₗ[ℝ] V
  | [] => LinearMap.id
  | i::w => (run M w).comp (M i)

def weight (M : ι → V →ₗ[ℝ] V) (τ : V →ₗ[ℝ] ℝ) (ξ : V) (w : List ι) : ℝ :=
  τ (run M w ξ)

variable (M : ι → V →ₗ[ℝ] V) (τ : V →ₗ[ℝ] ℝ) (ξ : V)

@[simp] theorem run_nil (v : V) : run M [] v = v := rfl

@[simp] theorem run_cons (i : ι) (w : List ι) (v : V) :
    run M (i::w) v = run M w (M i v) := rfl

theorem run_append (u v : List ι) (x : V) :
    run M (u++v) x = run M v (run M u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => simpa only [List.cons_append,run_cons] using ih (M i x)

theorem word_invariant (C : Set V) (hc : ∀ i, ∀ v ∈ C, M i v ∈ C)
    (w : List ι) (v : V) (hv : v ∈ C) : run M w v ∈ C := by
  induction w generalizing v with
  | nil => exact hv
  | cons i w ih => exact ih _ (hc i v hv)

theorem weight_pos (C : Set V) (hc : ∀ i, ∀ v ∈ C, M i v ∈ C)
    (hm : ∀ v ∈ C, 0 < τ v) (hx : ξ ∈ C) (w : List ι) :
    0 < weight M τ ξ w := hm _ (word_invariant M C hc w ξ hx)

theorem forward (C : Set V) (hc : ∀ i, ∀ v ∈ C, M i v ∈ C)
    (hm : ∀ v ∈ C, 0 < τ v) (hx : ξ ∈ C) (i : ι) (l u : ℝ)
    (hb : ∀ v ∈ C, l * τ v ≤ τ (M i v) ∧ τ (M i v) ≤ u * τ v) (w : List ι) :
    l ≤ weight M τ ξ (w++[i]) / weight M τ ξ w ∧
      weight M τ ξ (w++[i]) / weight M τ ξ w ≤ u := by
  have h := weight_pos M τ ξ C hc hm hx w
  rw [le_div_iff₀ h,div_le_iff₀ h]
  simpa only [weight,run_append,run_cons,run_nil] using
    hb (run M w ξ) (word_invariant M C hc w ξ hx)

theorem backward (C : Set V) (hc : ∀ i, ∀ v ∈ C, M i v ∈ C)
    (hm : ∀ v ∈ C, 0 ≤ τ v) (i : ι) (δ : ℝ)
    (hb : M i ξ - δ • ξ ∈ C) (w : List ι) :
    δ * weight M τ ξ w ≤ weight M τ ξ (i::w) := by
  have h := hm _ (word_invariant M C hc w _ hb)
  simpa only [map_sub,map_smul,smul_eq_mul,sub_nonneg,weight,run_cons] using h

section Reset
variable [Fintype ι]

def Resets : Prop := ∀ x, ∑ i, M i x = τ x • ξ

theorem gap (hr : Resets M τ ξ) (u v : List ι) :
    ∑ i, weight M τ ξ (u ++ i::v) = weight M τ ξ u * weight M τ ξ v := by
  simp only [weight,run_append,run_cons]
  rw [← map_sum,← map_sum,hr,map_smul,map_smul,smul_eq_mul]

theorem consistent (hr : Resets M τ ξ) (h : τ ξ = 1) (w : List ι) :
    (∑ i, weight M τ ξ (w++[i])) = weight M τ ξ w ∧
    (∑ i, weight M τ ξ (i::w)) = weight M τ ξ w := by
  have he : weight M τ ξ [] = 1 := h
  constructor
  · simpa only [he,mul_one] using gap M τ ξ hr w []
  · simpa only [he,one_mul,List.nil_append] using gap M τ ξ hr [] w

theorem stationary (hr : Resets M τ ξ) (h : τ ξ = 1) : ∑ i, M i ξ = ξ := by
  rw [hr,h,one_smul]

theorem residual (A : ι → V →ₗ[ℝ] V) (R : V →ₗ[ℝ] V)
    (he : ∀ x, R x = τ x • ξ - ∑ i, A i x) :
    Resets (fun i : Option ι => i.elim R A) τ ξ := by
  intro x
  rw [Fintype.sum_option]
  simp [he]

end Reset

section Lift
variable (N : ι → W →ₗ[ℝ] W) (L : W →ₗ[ℝ] V)

theorem intertwine (h : ∀ i x, L (N i x) = M i (L x)) (w : List ι) (v : W) :
    L (run N w v) = run M w (L v) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih => rw [run_cons,run_cons,ih,h]

theorem lift_exact [Fintype ι] (hr : Resets M τ ξ)
    (h : ∀ i x, L (N i x) = M i (L x)) (v : W)
    (hv : ∑ i, N i v = v) (hn : τ (L v) = 1) (w : List ι) :
    weight N (τ.comp L) v w = weight M τ ξ w := by
  have hx : L v = ξ := by
    calc
      L v = L (∑ i, N i v) := congrArg L hv.symm
      _ = ξ := by
        simp only [map_sum,h]
        rw [hr,hn,one_smul]
  simp only [weight,LinearMap.comp_apply,intertwine M N L h,hx]

end Lift
end
end FiniteMemory.Process
