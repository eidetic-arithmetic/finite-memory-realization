import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Independent representatives for the coordinate cut

The initial space P records the directions already chosen. Tight families
are closed under union. Choose a representative outside their joint span,
then continue with the larger initial space. The field is arbitrary.
-/

namespace PerfectJoint.Rado
open Finset Module Submodule
noncomputable section

variable {ι K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

def dimAt (P : Submodule K V) (X : ι → Submodule K V) (S : Finset ι) :=
  finrank K ↥(P ⊔ S.sup X)

def Feasible (P : Submodule K V) (X : ι → Submodule K V) (A : Finset ι) :=
  ∀ S ⊆ A, finrank K P + S.card ≤ dimAt P X S

lemma dim_submod [DecidableEq ι] (P : Submodule K V) (X : ι → Submodule K V)
    (S T : Finset ι) :
    dimAt P X (S ∪ T) + dimAt P X (S ∩ T) ≤ dimAt P X S + dimAt P X T := by
  have he : P ⊔ (S ∪ T).sup X = (P ⊔ S.sup X) ⊔ (P ⊔ T.sup X) := by
    rw [sup_union]
    simp [sup_left_comm, sup_comm]
  have hl : P ⊔ (S ∩ T).sup X ≤ (P ⊔ S.sup X) ⊓ (P ⊔ T.sup X) :=
    le_inf (sup_le_sup_left (Finset.sup_mono inter_subset_left) P)
      (sup_le_sup_left (Finset.sup_mono inter_subset_right) P)
  unfold dimAt
  rw [he, ← finrank_sup_add_finrank_inf_eq (P ⊔ S.sup X) (P ⊔ T.sup X)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hl) _

lemma largest (P : Submodule K V) (X : ι → Submodule K V) (A : Finset ι)
    (h : Feasible P X A) :
    ∃ T ⊆ A, finrank K P + T.card = dimAt P X T ∧
      ∀ S ⊆ A, finrank K P + S.card = dimAt P X S → S ⊆ T := by
  classical
  let tight := A.powerset.filter (fun S => finrank K P + S.card = dimAt P X S)
  have he : ∅ ∈ tight := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A), by rw [dimAt, Finset.sup_empty, sup_bot_eq, card_empty, add_zero]⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image tight Finset.card ⟨_, he⟩
  obtain ⟨hta, ht⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hta
  refine ⟨T, ht', ht, ?_⟩
  intro S hs hs'
  have hu := union_subset hs ht'
  have hi := h (S ∩ T) (inter_subset_left.trans hs)
  have hu' : finrank K P + (S ∪ T).card = dimAt P X (S ∪ T) := by
    have h₁ := dim_submod P X S T
    have h₂ := card_union_add_card_inter S T
    have h₃ := h _ hu
    omega
  have heq : T = S ∪ T :=
    eq_of_subset_of_card_le subset_union_right
      (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hu, hu'⟩))
  exact heq.symm ▸ (show S ⊆ S ∪ T from subset_union_left)

/-- Extend by one admissible choice and preserve every inequality. -/
lemma step [DecidableEq ι] {a : ι} {A : Finset ι} (ha : a ∉ A)
    {P : Submodule K V} {X : ι → Submodule K V}
    (h : Feasible P X (insert a A)) :
    ∃ v ∈ X a, v ∉ P ∧ Feasible (P ⊔ K ∙ v) X A := by
  have hp : Feasible P X A := fun S hs => h S (hs.trans (subset_insert _ _))
  obtain ⟨T, ht, het, hmax⟩ := largest P X A hp
  have hn : ¬ X a ≤ P ⊔ T.sup X := by
    intro hle
    have h₁ := h _ (insert_subset_insert ht (a := a))
    have h₂ : P ⊔ (insert a T).sup X = P ⊔ T.sup X := by
      rw [sup_insert, sup_left_comm, sup_eq_right.mpr hle]
    unfold dimAt at *
    rw [h₂, card_insert_of_notMem (fun ht' => ha (ht ht'))] at h₁
    omega
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp hn
  have hnv : v ∉ P := fun hc => hv' ((show P ≤ P ⊔ T.sup X from le_sup_left) hc)
  refine ⟨v, hv, hnv, ?_⟩
  intro S hs
  have h₁ := hp S hs
  rw [finrank_sup_span_singleton hnv]
  by_cases he : finrank K P + S.card = dimAt P X S
  · have ht' := hmax S hs he
    have hv₁ : v ∉ P ⊔ S.sup X :=
      fun hh => hv' ((show P ⊔ S.sup X ≤ P ⊔ T.sup X from
        sup_le_sup_left (Finset.sup_mono ht') P) hh)
    unfold dimAt at *
    rw [show P ⊔ K ∙ v ⊔ S.sup X = P ⊔ S.sup X ⊔ K ∙ v by
      rw [sup_assoc, sup_comm (K ∙ v), ← sup_assoc], finrank_sup_span_singleton hv₁]
    omega
  · have hm : dimAt P X S ≤ dimAt (P ⊔ K ∙ v) X S :=
      finrank_mono (sup_le_sup_right le_sup_left _)
    omega

/-- Choose one vector per space with the full relative rank. -/
theorem choose (X : ι → Submodule K V) (A : Finset ι) (P : Submodule K V)
    (h : Feasible P X A) :
    ∃ f : ι → V, (∀ i ∈ A, f i ∈ X i) ∧
      finrank K P + A.card ≤ finrank K ↥(P ⊔ span K (f '' (A : Set ι))) := by
  classical
  induction A using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · rw [card_empty, add_zero]
      exact finrank_mono le_sup_left
  | @insert a A ha ih =>
    obtain ⟨v, hv, hnv, h'⟩ := step ha h
    obtain ⟨f, hf, hd⟩ := ih _ h'
    let f' := Function.update f a v
    have hval : f' a = v := Function.update_self ..
    have hval' (i : ι) (hi : i ∈ A) : f' i = f i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..
    refine ⟨f', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [hval]
        exact hv
      · rw [hval' _ hi]
        exact hf _ hi
    · rw [card_insert_of_notMem ha, ← Nat.add_assoc, Nat.add_right_comm _ A.card 1]
      rw [finrank_sup_span_singleton hnv] at hd
      refine hd.trans (finrank_mono ?_)
      refine sup_le (sup_le le_sup_left (le_trans ?_ le_sup_right)) (le_trans ?_ le_sup_right)
      · apply (span_singleton_le_iff_mem ..).mpr
        exact subset_span ⟨a, Finset.mem_insert_self _ _, hval⟩
      · apply span_mono
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hval' _ hi⟩

/-- Linear independent representatives under all rank inequalities. -/
theorem representatives [Fintype ι] (X : ι → Submodule K V)
    (h : ∀ S : Finset ι, S.card ≤ finrank K ↥(S.sup X)) :
    ∃ f : ι → V, (∀ i, f i ∈ X i) ∧ LinearIndependent K f := by
  have h' : Feasible ⊥ X univ := by
    intro S _
    rw [dimAt, bot_sup_eq]
    simpa using h S
  obtain ⟨f,hf,hd⟩ := choose X univ _ h'
  refine ⟨f, fun i => hf i (mem_univ _), linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  rw [bot_sup_eq, Finset.coe_univ, Set.image_univ] at hd
  simpa [Set.finrank] using hd

lemma enlarge {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (X : ι → Submodule K V) (S : Finset ι) (hs : S.Nonempty) :
    finrank K ↥(S.sup (fun i => (X i).prod (⊤ : Submodule K U))) =
    finrank K ↥(S.sup X) + finrank K U := by
  classical
  have he : S.sup (fun i => (X i).prod (⊤ : Submodule K U)) =
      (S.sup X).prod (⊤ : Submodule K U) := by
    induction S using Finset.induction_on with
    | empty => exact False.elim (not_nonempty_empty hs)
    | @insert a S _ ih =>
      rcases S.eq_empty_or_nonempty with h|h
      · subst S
        rw [insert_empty_eq, Finset.sup_singleton, Finset.sup_singleton]
      · rw [Finset.sup_insert, Finset.sup_insert, ih h, prod_sup_prod, sup_idem]
  rw [he, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top]

/-- Pass to spanning representatives by adjoining a common dummy space,
including when the slot list is empty. -/
theorem spanning [Fintype ι] (X : ι → Submodule K V)
    (h : ∀ S : Finset ι, finrank K V + S.card ≤ finrank K ↥(S.sup X) + Fintype.card ι) :
    ∃ f : ι → V, (∀ i, f i ∈ X i) ∧ span K (Set.range f) = ⊤ := by
  classical
  let n := Fintype.card ι - finrank K V
  let U := Fin n → K
  have hn : finrank K U = n := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h₀ : finrank K V ≤ Fintype.card ι := by
    have h₁ := h ∅
    rw [Finset.sup_empty, card_empty, finrank_bot] at h₁
    omega
  let Y := fun i => (X i).prod (⊤ : Submodule K U)
  have hy : ∀ S : Finset ι, S.card ≤ finrank K ↥(S.sup Y) := by
    intro S
    rcases S.eq_empty_or_nonempty with he|hs
    · rw [he, card_empty]
      exact Nat.zero_le _
    · unfold Y
      rw [enlarge X S hs, hn]
      have he := h S
      unfold n
      omega
  obtain ⟨g,hg,hi⟩ := representatives Y hy
  have ht : span K (Set.range g) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card hi, Module.finrank_prod, hn]
    unfold n
    omega
  let f : ι → V := fun i => (g i).1
  refine ⟨f, fun i => (hg i).1, ?_⟩
  have hle : span K (Set.range g) ≤ (span K (Set.range f)).prod (⊤ : Submodule K U) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨subset_span ⟨i,rfl⟩, Submodule.mem_top⟩
  rw [ht] at hle
  apply top_unique
  intro v _
  exact (hle (show (v,(0 : U)) ∈ (⊤ : Submodule K (V × U)) from Submodule.mem_top)).1

/-- A basis made of tests from the given spaces. Each index has only
`r` available slots. The injective map certifies the simultaneous quotas. -/
theorem quota [Fintype ι] (X : ι → Submodule K V) (r : ℕ)
    (h : ∀ S : Finset ι, finrank K V ≤ finrank K ↥(S.sup X) +
      (Fintype.card ι - S.card) * r) :
    ∃ (κ : Type) (a : κ → ι × Fin r) (v : κ → V), Function.Injective a ∧
      (∀ i, v i ∈ X (a i).1) ∧ LinearIndependent K v ∧ span K (Set.range v) = ⊤ := by
  classical
  have h' : ∀ T : Finset (ι × Fin r), finrank K V + T.card ≤
      finrank K ↥(T.sup (X ∘ Prod.fst)) + Fintype.card (ι × Fin r) := by
    intro T
    let S := T.image Prod.fst
    have hi : T ⊆ S ×ˢ (@univ (Fin r) _) :=
      fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
    have h₁ := card_le_card hi
    rw [card_product, card_univ, Fintype.card_fin] at h₁
    have h₂ := h S
    rw [Finset.sup_image, Nat.sub_mul] at h₂
    rw [Fintype.card_prod, Fintype.card_fin]
    have h₃ : S.card*r ≤ Fintype.card ι * r :=
      Nat.mul_le_mul_right _ (card_le_univ S)
    omega
  obtain ⟨f,hf,ht⟩ := spanning (X ∘ Prod.fst) h'
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' K f
  exact ⟨κ,a,f ∘ a,ha,fun i => hf (a i),hi, he.trans ht⟩

/-- For the block projections π of a vector space, a dimension bound
on vectors vanishing in S yields a bijection with scalar strings. Each
string position reads one block and distinct slots enforce every quota. -/
theorem block_tests [Fintype ι] {W : Type} [AddCommGroup W] [Module K W]
    (π : ι → V →ₗ[K] W) (r : ℕ)
    (h : ∀ S : Finset ι, finrank K ↥(⨅ i ∈ S, LinearMap.ker (π i)) ≤
      (Fintype.card ι - S.card) * r) :
    ∃ (κ : Type) (a : κ → ι × Fin r) (g : κ → Dual K W), Function.Injective a ∧
      Function.Bijective (fun v : V => fun i => g i (π (a i).1 v)) := by
  classical
  let X : ι → Submodule K (Dual K V) := fun i => LinearMap.range (π i).dualMap
  have h' : ∀ S : Finset ι, finrank K (Dual K V) ≤ finrank K ↥(S.sup X) +
      (Fintype.card ι - S.card)*r := by
    intro S
    have hle : (S.sup X).dualCoannihilator ≤ ⨅ i ∈ S, LinearMap.ker (π i) := by
      refine le_iInf₂ fun i hi => ?_
      intro v hv
      apply LinearMap.mem_ker.mpr
      apply (Module.forall_dual_apply_eq_zero_iff K _).mp
      intro φ
      exact (Submodule.mem_dualCoannihilator _).mp hv ((π i).dualMap φ)
        ((Finset.le_sup (f := X) hi) (LinearMap.mem_range_self _ φ))
    have h1 := (Submodule.finrank_mono hle).trans (h S)
    rw [Subspace.dual_finrank_eq, ← Subspace.finrank_add_finrank_dualCoannihilator_eq
        (S.sup X)]
    exact Nat.add_le_add_left h1 _
  obtain ⟨κ,a,f,ha,hf,hi,ht⟩ := quota X r h'
  have hφ : ∀ i, ∃ φ : Dual K W, (π (a i).1).dualMap φ = f i := hf
  choose g hg using hφ
  let _ := hi.finite
  let b := Basis.mk hi ht.ge
  let E := (Module.evalEquiv K V).trans b.dualBasis.equivFun
  have he : (fun v : V => fun i => g i (π (a i).1 v)) = E := by
    funext v i
    change g i (π (a i).1 v) = b.dualBasis.equivFun (Module.evalEquiv K V v) i
    rw [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply,
        show b i = f i from Basis.mk_apply .., ← hg i, LinearMap.dualMap_apply]
  exact ⟨κ, a, g, ha, he.symm ▸ E.bijective⟩

end
end PerfectJoint.Rado
