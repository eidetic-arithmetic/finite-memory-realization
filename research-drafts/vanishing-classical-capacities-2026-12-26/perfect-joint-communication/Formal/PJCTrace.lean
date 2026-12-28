import PJCAbsolute
import PJCParseval

/-!
# The trace on a common Pauli factor

All norms in this file are Euclidean operator norms. Matrix sizes
are explicit, so the identity on any spectator must be removed first.
-/
namespace PerfectJoint.Trace
open Finset Matrix Parseval
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem norm_le_trace {A : Mat I} (h : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re := by
  let he := h.isHermitian
  conv_lhs => rw [he.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [he.trace_eq_sum_eigenvalues]
  rw [Complex.re_sum]
  change ‖RCLike.ofReal (K := ℂ) ∘ he.eigenvalues‖ ≤ ∑ i, ((he.eigenvalues i : ℂ)).re
  simp only [Complex.ofReal_re]
  have hp : ∀ i, 0 ≤ he.eigenvalues i := h.eigenvalues_nonneg
  rw [pi_norm_le_iff_of_nonneg (sum_nonneg (fun i _ => hp i))]
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hp i)]
  exact single_le_sum (fun i _ => hp i) (mem_univ _)

theorem hs (A : Mat I) : ‖A‖^2 ≤ (Aᴴ * A).trace.re := by
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact norm_le_trace (posSemidef_conjTranspose_mul_self _)

theorem hs_product (A B : Mat I) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ‖A * B‖^2 ≤ (A^2 * B^2).trace.re := by
  apply (hs _).trans
  simp only [conjTranspose_mul, ha.eq, hb.eq,sq,Matrix.mul_assoc]
  rw [trace_mul_comm B, Matrix.mul_assoc, Matrix.mul_assoc]

lemma entry (A : Mat I) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let z := (EuclideanSpace.equiv I ℂ).symm (Pi.single j 1)
  have hz : ‖z‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [z, apply_ite]
  have h := (PiLp.norm_apply_le _ i).trans (Matrix.l2_opNorm_mulVec A z)
  rw [hz, mul_one] at h
  change ‖(A *ᵥ Pi.single j 1) i‖ ≤ ‖A‖ at h
  rwa [Matrix.mulVec_single_one] at h

theorem trace_bound (A : Mat I) : ‖A.trace‖ ≤ Fintype.card I * ‖A‖ := by
  unfold Matrix.trace
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => entry A i i)

variable {J V : Type} [Fintype J] [DecidableEq J] [DecidableEq V]

omit [DecidableEq J] in
/-- The number of overlapping labels is taken after intersecting,
and the Pauli trace d is on one common factor. -/
theorem common (s t : Finset V) (F G : V → Mat I) (W : V → Mat J)
    {d : ℂ} (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0)
    {u v : ℝ} (hf : ∀ i ∈ s, ‖F i‖ ≤ u) (hg : ∀ i ∈ t, ‖G i‖ ≤ v) :
    (expansion s F W * expansion t G W).trace.re ≤
        ‖d‖ * (#(s ∩ t) * ((Fintype.card I : ℝ) * (u*v))) := by
  apply (Complex.re_le_norm _).trans
  rw [intersection s t F G W orth, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  have h := mem_inter.mp hi
  exact (trace_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul (hf i h.1) (hg i h.2)
      (norm_nonneg _) ((norm_nonneg _).trans (hf i h.1)))) (by positivity))

/-- Section 7. The two expansions are on the *same* common factor.
The square roots x and y are allowed to be singular. -/
theorem gram (s t : Finset V) (F G : V → Mat I) (W : V → Mat J)
    {d : ℂ} (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0)
    (hf : ∀ i ∈ s, ‖F i‖ ≤ 1) (hg : ∀ i ∈ t, ‖G i‖ ≤ 1)
    (x y : Mat (I × J)) (hx : x.IsHermitian) (hy : y.IsHermitian)
    (hs : x^2 = expansion s F W) (ht : y^2 = expansion t G W) :
    ‖x*y‖^2 ≤ ‖d‖ * (#(s ∩ t) * (Fintype.card I : ℝ)) := by
  apply (hs_product _ _ hx hy).trans
  rw [hs, ht]
  simpa only [mul_one] using common s t F G W orth hf hg

/-- Appendix B. Here the expansions are of the squares of the signed
operators. The roots used by the Gram matrix are those of their absolute
values. Both norm bounds and the trace orthogonality are explicit. -/
theorem signed [Nonempty I] [Nonempty J]
    (s t : Finset V) (F G : V → Mat I) (W : V → Mat J)
    {d : ℂ} (orth : ∀ i j, (W i * W j).trace = if i = j then d else 0)
    {u : ℝ} (hf : ∀ i ∈ s, ‖F i‖ ≤ u) (hg : ∀ i ∈ t, ‖G i‖ ≤ u)
    (A B x y : Mat (I × J)) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : A^2 = expansion s F W) (ht : B^2 = expansion t G W)
    (hx : x.IsHermitian) (hy : y.IsHermitian) (hxa : x^4 = A^2) (hyb : y^4 = B^2) :
    ‖x*y‖^4 ≤ ‖d‖ * (#(s ∩ t) * ((Fintype.card I : ℝ) * u^2)) := by
  apply (Absolute.overlap hx hy ha hb hxa hyb).trans
  apply (hs_product _ _ ha hb).trans
  rw [hs, ht, sq]
  exact common s t F G W orth hf hg

/-- On one factor only the identity has nonzero trace. -/
theorem single (s : Finset V) (F : V → Mat I) (W : V → Mat J)
    (o : V) (ho : o ∈ s) {d : ℝ} (hd : 0 ≤ d)
    (tr : ∀ i, (W i).trace = if i = o then (d : ℂ) else 0)
    (hf : ‖F o‖ ≤ 1) (hp : (expansion s F W).PosSemidef) :
    ‖expansion s F W‖ ≤ (Fintype.card I : ℝ) * d := by
  apply (norm_le_trace hp).trans
  apply (Complex.re_le_norm _).trans
  simp only [expansion, trace_sum, trace_kronecker, tr, mul_ite, mul_zero,
    Finset.sum_ite_eq', ite_eq_left ho, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_right ((trace_bound _).trans ?_) hd
  exact mul_le_of_le_one_right (by positivity) hf

end
end PerfectJoint.Trace
