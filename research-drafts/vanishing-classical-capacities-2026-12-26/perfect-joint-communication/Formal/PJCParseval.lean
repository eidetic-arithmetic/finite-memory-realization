import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Weighted Pauli expansions

The coefficients can be noncommuting matrices of arbitrary size. The
assumption on W is the bilinear trace orthogonality of Hermitian Pauli
representatives. All flags and tensor factors below are actual matrices.
-/

namespace PerfectJoint.Parseval
open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

variable {A B V J : Type} [Fintype A] [Fintype B] [DecidableEq V]

abbrev Mat (X : Type) := Matrix X X ℂ

def expansion (s : Finset V) (F : V → Mat A) (W : V → Mat B) :=
  ∑ v ∈ s, F v ⊗ₖ W v

/-- Exact intersection in one common factor, for arbitrary subsets. -/
theorem intersection (s t : Finset V) (F G : V → Mat A) (W : V → Mat B)
    {d : ℂ} (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0) :
    (expansion s F W * expansion t G W).trace =
      d * ∑ v ∈ s ∩ t, (F v * G v).trace := by
  unfold expansion
  rw [Matrix.sum_mul, trace_sum]
  simp only [Matrix.mul_sum, trace_sum, ← mul_kronecker_mul, trace_kronecker, orth,
    mul_ite, mul_zero, Finset.sum_ite_eq]
  rw [show s ∩ t = s.filter (· ∈ t) by ext; simp, sum_filter, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ t <;> simp [h, mul_comm]

variable [DecidableEq B]

omit [DecidableEq V] in
lemma right_weight (s : Finset V) (F : V → Mat A) (W : V → Mat B) (R : Mat A) :
    expansion s F W * (R ⊗ₖ (1 : Mat B)) =
      expansion s (fun i => F i * R) W := by
  simp only [expansion, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.mul_one]

def conditional (d : ℂ) (s : Finset V) (F : V → Mat A) (W : V → Mat B) (m : V → ℂ) :=
  d⁻¹ • expansion s (fun i => m i • F i) W

/-- For a single branch the inverse square root is Z on A and
sqrt(d) times the identity on B. Absorb the scalar into d. -/
theorem weighted (s : Finset V) (F : V → Mat A) (W : V → Mat B)
    {d : ℂ} (hd : d ≠ 0) (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0)
    (Z : Mat A) (m : V → ℂ) :
    d * ((conditional d s F W m * (Z ⊗ₖ (1 : Mat B))) *
        (conditional d s F W m * (Z ⊗ₖ (1 : Mat B)))).trace =
      ∑ i ∈ s, m i ^ 2 * (F i * Z * F i * Z).trace := by
  unfold conditional
  rw [Matrix.smul_mul, right_weight, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, trace_smul, intersection _ _ _ _ W orth, inter_self]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  field_simp

omit [DecidableEq V] [DecidableEq B] in
/-- H is the square root, Z its inverse on support. -/
theorem support_cancel (C H Z P : Mat A) (lhs : Z*H = P) (rhs : H*Z = P)
    (support : P*C*P = C) : Z*(H*C*H)*Z = C := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lhs, Matrix.mul_assoc, rhs, support]

omit [DecidableEq V] [DecidableEq B] in
/-- This step requires the inverse square roots on separate sides. -/
theorem sandwich_pair (C F Z : Mat A) (h : Z*F*Z = C) :
    (F*Z*F*Z).trace = (F*C).trace := by
  rw [Matrix.mul_assoc F Z F, Matrix.mul_assoc F (Z*F) Z, h]

omit [DecidableEq V] [DecidableEq B] in
lemma nonnegative (F H : Mat A) (hf : F.IsHermitian) (hh : H.IsHermitian) :
    0 ≤ (F*(H*H)*F*(H*H)).trace.re := by
  have e := (Matrix.posSemidef_conjTranspose_mul_self (H * F * H)).trace_nonneg
  rw [conjTranspose_mul, conjTranspose_mul, hf.eq, hh.eq] at e
  rw [← Matrix.mul_assoc _ H H, trace_mul_comm _ H]
  simp only [Matrix.mul_assoc] at e ⊢
  exact (Complex.nonneg_iff.mp e).1

variable [Fintype J] [DecidableEq J]

/-- The flag probability and inverse square root constants are separate.
The equality of their squared product to p*d gives one copy of the
probability, including nonuniform flags and zero weights. -/
theorem flagged (s : Finset V) (F C : V → Mat A) (W : V → Mat B)
    {d : ℂ} (hd : d ≠ 0) (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0)
    (Z : Mat A) (support : ∀ i, Z*F i*Z = C i)
    (p z : J → ℂ) (weights : ∀ j, (p j * z j)^2 = p j * d) (m : J → V → ℂ) :
    let omega := blockDiagonal (fun j => p j • conditional d s F W (m j))
    let root := blockDiagonal (fun j => z j • (Z ⊗ₖ (1 : Mat B)))
    ((omega*root)*(omega*root)).trace =
      ∑ i ∈ s, (∑ j, p j * (m j i)^2) * (F i * C i).trace := by
  dsimp only
  rw [← blockDiagonal_mul, ← blockDiagonal_mul, trace_blockDiagonal]
  simp only [Finset.sum_mul]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro j _
  let L := conditional d s F W (m j) * (Z ⊗ₖ (1 : Mat B))
  have scalar :
      (p j • conditional d s F W (m j)) * (z j • (Z ⊗ₖ (1 : Mat B))) = (p j*z j) • L := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, weights, trace_smul,
    smul_eq_mul, mul_assoc]
  change p j * (d * (L * L).trace) = _
  unfold L
  rw [weighted s F W hd orth, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sandwich_pair (C i) (F i) Z (support i), mul_assoc]

/-- Exact obstruction to cyclically moving both inverse factors to the
same side of F. The singular values of the code vector are 3/5 and 4/5. -/
theorem old_trace_fails :
    let H : Mat (Fin 2) := !![3/5, 0; 0, 4/5]
    let Z : Mat (Fin 2) := !![5/3, 0; 0, 5/4]
    let C : Mat (Fin 2) := !![0, 1; 1, 0]
    let F := H*C*H
    H*Z = 1 ∧ Z*H = 1 ∧
    (F*F*(Z*Z)).trace = 1 ∧ (F*Z*F*Z).trace = 24/25 ∧
    (F*F*(Z*Z)).trace ≠ (F*C).trace := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

end
end PerfectJoint.Parseval
