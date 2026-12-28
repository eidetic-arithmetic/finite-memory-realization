import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PerfectJoint.Lift
open Matrix Finset
open scoped Kronecker ComplexOrder
noncomputable section

abbrev Mat (A : Type) := Matrix A A ℂ

/-!
# Bell contraction for a helper graph

The embedding here is unnormalized. Its squared norm is the dimension of
the helper. No reality condition is imposed on either operator system.
-/
section Bell
variable {U F : Type} [Fintype U] [Fintype F] [DecidableEq U] [DecidableEq F]

def bell (U F : Type) [DecidableEq U] [DecidableEq F] :
    Matrix ((U × F) × F) U ℂ :=
  Matrix.of fun x i => (if i = x.1.1 then 1 else 0) * (if x.1.2 = x.2 then 1 else 0)

theorem contract (X : Mat U) (Y Z : Mat F) :
    (bell U F)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Z) * bell U F = (Y * Zᵀ).trace • X := by
  ext i j
  simp only [bell, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_mul, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.transpose_apply]
  simp [ite_mul, mul_ite, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem norm :
    (bell U F)ᴴ * bell U F = (Fintype.card F : ℂ) • (1 : Mat U) := by
  simpa [one_kronecker_one] using contract (1 : Mat U) (1 : Mat F) (1 : Mat F)

/-- Generators of the lifted system tensored with the helper system. -/
def tests (U : Type) [DecidableEq U] (S : Set (Mat F)) : Set (Mat ((U × F) × F)) :=
  {M | ∃ Z ∈ S, M = (1 : Mat (U × F)) ⊗ₖ Z ∨
    ∃ (X : Mat U) (Y : Mat F), (∀ B ∈ S, (Y * Bᵀ).trace = 0) ∧
      M = (X ⊗ₖ Y) ⊗ₖ Z}

theorem scalar (S : Set (Mat F)) {M : Mat ((U × F) × F)}
    (hM : M ∈ Submodule.span ℂ (tests U S)) :
    ∃ c : ℂ, (bell U F)ᴴ * M * bell U F = c • (1 : Mat U) := by
  induction hM using Submodule.span_induction with
  | mem M h =>
      obtain ⟨Z, hZ, h | ⟨X, Y, hY, h⟩⟩ := h
      · subst M
        exact ⟨_, by simpa only [one_kronecker_one] using contract (1 : Mat U) (1 : Mat F) Z⟩
      · subst M
        exact ⟨0, by rw [contract, hY Z hZ, zero_smul, zero_smul]⟩
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      exact ⟨a+b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
  | smul c A _ ha =>
      obtain ⟨a, ha⟩ := ha
      exact ⟨c*a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, mul_smul]⟩
end Bell


section Transitivity
variable {A B : Type} [Fintype A] [Fintype B]

/-- Rows and columns are independent complex variables. -/
def separates (S : Set (Mat A)) : Prop :=
  ∀ x y : A → ℂ, x ≠ 0 → y ≠ 0 → ∃ M ∈ S, x ⬝ᵥ (M *ᵥ y) ≠ 0

theorem right [DecidableEq A] {S T : Set (Mat A)} {Z W : Mat A} (hS : separates S)
    (hinv : W * Z = 1) (incl : ∀ M ∈ S, M * Z ∈ T) : separates T := by
  intro x y hx hy
  have h : Z *ᵥ y ≠ 0 := by
    intro e
    apply hy
    calc
      y = W *ᵥ Z *ᵥ y := by rw [mulVec_mulVec, hinv, one_mulVec]
      _ = 0 := by rw [e, mulVec_zero]
  obtain ⟨M, hM, hm⟩ := hS x _ hx h
  exact ⟨_, incl M hM, by rw [← mulVec_mulVec]; exact hm⟩

theorem units [DecidableEq A] {S : Set (Mat B)} {T : Set (Mat (A × B))}
    (hS : separates S)
    (incl : ∀ i j : A, ∀ M ∈ S, (Matrix.single i j (1 : ℂ)) ⊗ₖ M ∈ T) :
    separates T := by
  intro x y hx hy
  obtain ⟨⟨a, b⟩, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨⟨c, d⟩, hc⟩ := Function.ne_iff.mp hy
  have hx' : (fun i => x (a, i)) ≠ 0 := fun h => ha (congrFun h b)
  have hy' : (fun i => y (c, i)) ≠ 0 := fun h => hc (congrFun h d)
  obtain ⟨M, hM, hm⟩ := hS _ _ hx' hy'
  refine ⟨_, incl a c M hM, ?_⟩
  simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, single_apply, ite_mul,
    mul_ite, ite_and] using hm

def word {ι : Type} [Fintype ι] (M : ι → Mat A) : Mat (ι → A) :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

def words (ι : Type) [Fintype ι] (D : Set (Mat A)) : Set (Mat (ι → A)) :=
  {X | ∃ M : ι → Mat A, (∀ i, M i ∈ D) ∧ X = word M}

def strong (D : Set (Mat A)) : Prop := ∀ n : ℕ, separates (words (Fin n) D)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem word_mul (M N : ι → Mat A) :
    word (fun i => M i * N i) = word M * word N := by
  ext x y
  simp only [word, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [Fintype A] [DecidableEq ι] in
theorem word_single [DecidableEq A] (x y : ι → A) :
    word (fun i => Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext u v
  simp only [word, of_apply, Matrix.single_apply, Fintype.prod_ite_zero,
    forall_and, prod_const_one, ← funext_iff]

omit [Fintype A] [DecidableEq ι] in
theorem word_one [DecidableEq A] :
    word (fun _ : ι => (1 : Mat A)) = 1 := by
  ext u v
  simp only [word, of_apply, Matrix.one_apply, Fintype.prod_ite_zero,
    prod_const_one, ← funext_iff]

theorem strong_right [DecidableEq A] {S T : Set (Mat A)} {Z W : Mat A} (hS : strong S)
    (hinv : W * Z = 1) (incl : ∀ M ∈ S, M * Z ∈ T) : strong T := by
  intro n
  apply right (hS n) (Z := word (fun _ : Fin n => Z)) (W := word (fun _ : Fin n => W))
  · rw [← word_mul, hinv, word_one]
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨_, fun i => incl _ (hM i), (word_mul M (fun _ => Z)).symm⟩


lemma relabel {S : Set (Mat A)} {T : Set (Mat B)} (hS : separates S)
    (e : B ≃ A) (incl : ∀ M ∈ S, M.submatrix e e ∈ T) : separates T := by
  intro x y hx hy
  have hx' : (fun i => x (e.symm i)) ≠ 0 := by
    intro he
    apply hx
    ext i
    simpa using congrFun he (e i)
  have hy' : (fun i => y (e.symm i)) ≠ 0 := by
    intro he
    apply hy
    ext i
    simpa using congrFun he (e i)
  obtain ⟨M, hM, hm⟩ := hS _ _ hx' hy'
  refine ⟨_, incl M hM, ?_⟩
  have eq : x ⬝ᵥ ((M.submatrix e e) *ᵥ y) =
      (fun i => x (e.symm i)) ⬝ᵥ (M *ᵥ (fun i => y (e.symm i))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [e.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv e _ _ fun j => by simp
  exact eq ▸ hm

/-- The full matrix factor may vary freely in each copy. -/
theorem strong_units [DecidableEq A] {S : Set (Mat B)} {T : Set (Mat (A × B))}
    (hS : strong S)
    (incl : ∀ i j : A, ∀ M ∈ S, (Matrix.single i j (1 : ℂ)) ⊗ₖ M ∈ T) :
    strong T := by
  intro n
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)
  let D : Set (Mat ((Fin n → A) × (Fin n → B))) :=
    {X | X.submatrix e e ∈ words (Fin n) T}
  suffices h : separates D from relabel h e (fun _ hM => hM)
  apply units (hS n)
  rintro i j _ ⟨M, hM, rfl⟩
  refine ⟨_, fun k => incl (i k) (j k) _ (hM k), ?_⟩
  rw [← word_single]
  ext x y
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, word, of_apply,
    Finset.prod_mul_distrib]
  rfl


/-- Taking the linear span is immaterial for the row-column test. -/
theorem of_span (S : Set (Mat A))
    (h : separates (Submodule.span ℂ S : Set (Mat A))) : separates S := by
  intro x y hx hy
  obtain ⟨M, hM, hp⟩ := h x y hx hy
  by_contra! bad
  apply hp
  clear hp
  change M ∈ Submodule.span ℂ S at hM
  induction hM using Submodule.span_induction with
  | mem M hm => exact bad M hm
  | zero => simp
  | add M N _ _ h1 h2 => rw [Matrix.add_mulVec, dotProduct_add, h1, h2, add_zero]
  | smul c M _ h1 => rw [Matrix.smul_mulVec, dotProduct_smul, h1, smul_zero]

/-- In coordinates the Bell vector is real, so its conjugate row
uses the same entries. -/
def pair (B : Type) [DecidableEq B] : B × B → ℂ :=
  fun x => if x.1 = x.2 then 1 else 0

theorem pair_offset [DecidableEq B] (X Y Z : Mat B) :
    pair B ⬝ᵥ ((X ⊗ₖ Y) *ᵥ ((Z ⊗ₖ (1 : Mat B)) *ᵥ pair B)) =
        (X * Z * Yᵀ).trace := by
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
  simp [pair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.trace,
    kroneckerMap_apply, ite_mul, mul_ite, Matrix.mul_apply]

def annihilator (T : Set (Mat B)) : Set (Mat B) :=
  {W | ∀ Y ∈ T, (W * Yᵀ).trace = 0}

theorem helper [DecidableEq A] [DecidableEq B] {S T : Set (Mat B)} {Z U : Mat B}
    {G : Set (Mat (A × B))} (hS : strong S) (inv : U * Z = 1)
    (bit : ∀ X ∈ S, ∀ Y ∈ T,
      pair B ⬝ᵥ ((X ⊗ₖ Y) *ᵥ ((Z ⊗ₖ (1 : Mat B)) *ᵥ pair B)) = 0)
    (incl : ∀ P : Mat A, ∀ W ∈ annihilator T, P ⊗ₖ W ∈ G) : strong G := by
  have han : strong (annihilator T) := by
    apply strong_right hS inv
    intro X hX Y hY
    rw [← pair_offset]
    exact bit X hX Y hY
  exact strong_units han (fun _ _ => incl _)

end Transitivity

end
end PerfectJoint.Lift
