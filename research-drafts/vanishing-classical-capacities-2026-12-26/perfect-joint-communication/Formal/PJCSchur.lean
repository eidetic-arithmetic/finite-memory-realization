import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Singular alternating Schur reduction

The old block may be singular. Pair the radical of that block with the
incoming space, project the new radical, and identify each fibre and the
image. The correction to the incoming alternating form is fixed before
that form is chosen. The signs below work in arbitrary characteristic.
-/

namespace PerfectJoint.Schur
open Module LinearMap
noncomputable section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

abbrev Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] Dual K V
def Alt (A : Form K V) : Prop := ∀ x, A x x = 0

variable (A : Form K V) (C : V →ₗ[K] Dual K W) (J : Form K W)

def block : V × W →ₗ[K] Dual K V × Dual K W :=
  (A.coprod (-C.flip)).prod (C.coprod J)

@[simp] lemma mem_block (x : V) (y : W) :
    (x,y) ∈ ker (block A C J) ↔ A x = C.flip y ∧ C x + J y = 0 := by
  simp [block, ← sub_eq_add_neg, sub_eq_zero]

/-- The rectangular map D on the old radical. -/
abbrev rect := C.domRestrict (ker A)

abbrev incoming := (range (rect A C)).dualCoannihilator

lemma mem_incoming (y : W) :
    y ∈ incoming A C ↔ ∀ x ∈ ker A, C x y = 0 := by
  rw [incoming, Submodule.mem_dualCoannihilator]
  constructor
  · exact fun h x hx => h _ ⟨⟨x,hx⟩,rfl⟩
  · rintro h _ ⟨x,rfl⟩
    exact h _ x.property

variable [FiniteDimensional K V]

theorem range_alt (ha : Alt A) : range A = (ker A).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have h := ha (x+y)
    simpa [map_add,mem_ker.mp hy,ha x] using h
  · have h := A.finrank_range_add_finrank_ker
    have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker A)
    omega

lemma mem_incoming_iff (ha : Alt A) (y : W) :
    y ∈ incoming A C ↔ C.flip y ∈ range A := by
  rw [range_alt A ha, Submodule.mem_dualAnnihilator, mem_incoming]
  rfl

/-- Choose a linear solution of the first block equation, uniformly in J. -/
theorem exists_lift (ha : Alt A) :
    ∃ L : incoming A C →ₗ[K] V, ∀ y, A (L y) = C.flip y.val := by
  let _ : Projective K (range A) := Projective.of_basis (Basis.ofVectorSpace K (range A))
  obtain ⟨g,hg⟩ := exists_rightInverse_of_surjective A.rangeRestrict A.range_rangeRestrict
  let f := (C.flip.domRestrict (incoming A C)).codRestrict (range A)
    (fun y => (mem_incoming_iff A C ha y).mp y.property)
  refine ⟨g.comp f,fun y => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f y))

abbrev projected (L : incoming A C →ₗ[K] V) : Form K (incoming A C) :=
  (incoming A C).dualRestrict.comp (C.comp L + J.domRestrict (incoming A C))

abbrev correction (L : incoming A C →ₗ[K] V) : Form K (incoming A C) :=
  (incoming A C).dualRestrict.comp (C.comp L)

omit [FiniteDimensional K V] in
theorem alt_correction (ha : Alt A) {L : incoming A C →ₗ[K] V}
    (hl : ∀ y, A (L y) = C.flip y.val) : Alt (correction A C L) := by
  intro y
  change C.flip y.val (L y) = 0
  rw [← hl,ha]

lemma projection_test {L : incoming A C →ₗ[K] V} (y : incoming A C) :
    y ∈ ker (projected A C J L) ↔ C (L y) + J y.val ∈ range (rect A C) := by
  have h : (incoming A C).dualAnnihilator = range (rect A C) :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [← h]
  exact Iff.rfl

variable {L : incoming A C →ₗ[K] V}

omit [FiniteDimensional K V] in
/-- Split the old variables into a chosen lift and a kernel term. -/
lemma solve_equations (hl : ∀ y, A (L y) = C.flip y.val) (y : incoming A C) :
    (∃ x, (x,y.val) ∈ ker (block A C J)) ↔ C (L y) + J y.val ∈ range (rect A C) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx₁,hx₂⟩ := (mem_block ..).mp hx
    have k : L y - x ∈ ker A := by rw [mem_ker, map_sub, hl, hx₁, sub_self]
    refine ⟨⟨L y-x,k⟩,?_⟩
    change C (L y-x) = _
    rw [map_sub, eq_neg_of_add_eq_zero_left hx₂, sub_neg_eq_add]
  · rintro ⟨x,hx⟩
    change C x.val = _ at hx
    refine ⟨L y - x.val,(mem_block ..).mpr ⟨?_,?_⟩⟩
    · rw [map_sub,hl,mem_ker.mp x.property,sub_zero]
    · rw [map_sub,hx,sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel]

abbrev last := (LinearMap.snd K V W).domRestrict (ker (block A C J))

theorem image_last (ha : Alt A) (hl : ∀ y, A (L y) = C.flip y.val) :
    range (last A C J) = range ((incoming A C).subtype.domRestrict
      (ker (projected A C J L))) := by
  ext y
  constructor
  · rintro ⟨⟨⟨x,y⟩,hx⟩,rfl⟩
    have h : y ∈ incoming A C :=
      (mem_incoming_iff A C ha y).mpr ⟨x,((mem_block ..).mp hx).1⟩
    have h' : (⟨y,h⟩ : incoming A C) ∈ ker (projected A C J L) :=
      (projection_test A C J _).mpr ((solve_equations A C J hl _).mp ⟨x,hx⟩)
    exact ⟨⟨⟨y,h⟩,h'⟩,rfl⟩
  · rintro ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨x,hx⟩ := (solve_equations A C J hl y).mpr ((projection_test A C J y).mp hy)
    exact ⟨⟨(x,y.val),hx⟩,rfl⟩

def embed : ker (rect A C) →ₗ[K] ker (block A C J) :=
  ((((ker A).subtype.comp (ker (rect A C)).subtype).prod (0 : ker (rect A C) →ₗ[K] W))).codRestrict
    (ker (block A C J)) (by
      intro x
      change (x.val.val,0) ∈ ker (block A C J)
      rw [mem_block, map_zero, map_zero, add_zero]
      exact ⟨mem_ker.mp x.val.property, mem_ker.mp x.property⟩)

omit [FiniteDimensional K V] in
lemma fibre : ker (last A C J) = range (embed A C J) := by
  ext z
  constructor
  · rcases z with ⟨⟨x,y⟩,hx⟩
    intro hy
    change y = 0 at hy
    subst y
    rw [mem_block, map_zero, map_zero, add_zero] at hx
    have hx' : x ∈ ker A := mem_ker.mpr hx.1
    have hx'' : (⟨x,hx'⟩ : ker A) ∈ ker (rect A C) := mem_ker.mpr hx.2
    exact ⟨⟨⟨x,hx'⟩,hx''⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact mem_ker.mpr rfl

variable [FiniteDimensional K W]

/-- The exact nullity of an alternating extension. No assumption on J
is necessary for this identity. -/
theorem nullity (ha : Alt A) (hl : ∀ y, A (L y) = C.flip y.val) :
    finrank K (ker (block A C J)) =
    finrank K (ker (rect A C)) + finrank K (ker (projected A C J L)) := by
  have inj : Function.Injective (embed A C J) :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.1) h))
  have inc : Function.Injective
      ((incoming A C).subtype.domRestrict (ker (projected A C J L))) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← (last A C J).finrank_range_add_finrank_ker, image_last A C J ha hl,
    fibre, finrank_range_of_inj inc, finrank_range_of_inj inj, add_comm]


/-- Expose the cross-block before the incoming diagonal. The very same
alternating correction works for every future value of J. -/
theorem fixed_shift (ha : Alt A) :
    ∃ H : Form K (incoming A C), Alt H ∧ ∀ J : Form K W,
    finrank K (ker (block A C J)) = finrank K (ker (rect A C)) +
      finrank K (ker (H + (incoming A C).dualRestrict.comp (J.domRestrict (incoming A C)))) := by
  obtain ⟨L,hl⟩ := exists_lift A C ha
  refine ⟨correction A C L,alt_correction A C ha hl,fun J => ?_⟩
  rw [nullity A C J ha hl, projected, comp_add]

variable {U E : Type} [AddCommGroup U] [Module K U] [AddCommGroup E] [Module K E]

/-- A submatrix of the rectangular map. Its domain may be any
complement embedded in the old radical. Its rows can be any linear
observations of the incoming covectors. -/
abbrev sample (ι : E →ₗ[K] ker A) (π : Dual K W →ₗ[K] U) :=
  π.comp ((rect A C).comp ι)

omit [FiniteDimensional K W] in
lemma rank_sample (ι : E →ₗ[K] ker A) (π : Dual K W →ₗ[K] U) :
    finrank K (range (sample A C ι π)) ≤ finrank K (range (rect A C)) := by
  have h := range_comp_le_range ι (rect A C)
  have dm := Submodule.finiteDimensional_of_le h
  rw [sample, range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono h)

/-- The late-row deficiency suffices, without knowledge of any other
entry in the rectangular map. -/
theorem extension (ha : Alt A) (ι : E →ₗ[K] ker A) (π : Dual K W →ₗ[K] U)
    (aF : ℕ) (hs : finrank K (ker A) ≤ aF + finrank K E) :
    ∃ H : Form K (incoming A C), Alt H ∧ ∀ J : Form K W,
    finrank K (ker (block A C J)) ≤ max aF (finrank K (ker A) - finrank K U) +
      ((min (finrank K U) (finrank K E) - finrank K (range (sample A C ι π))) +
      finrank K (ker (H + (incoming A C).dualRestrict.comp (J.domRestrict (incoming A C))))) := by
  obtain ⟨H,h,form⟩ := fixed_shift A C ha
  refine ⟨H,h,fun J => ?_⟩
  have hr := (rect A C).finrank_range_add_finrank_ker
  have hq := rank_sample A C ι π
  rw [form]
  omega

omit [FiniteDimensional K W] in
/-- A vector from the old radical that vanishes on all neighbours
also vanishes against the principal restriction to the non-neighbours.
The restriction map is injective on these vectors. -/
lemma principal [FiniteDimensional K E] (f : E →ₗ[K] V) (proj : ker A →ₗ[K] U)
    (lift : ker proj →ₗ[K] E) (back : ∀ x, f (lift x) = x.val.val) :
    finrank K (ker A) ≤
      finrank K (ker (f.dualMap.comp (A.comp f))) + finrank K (range proj) := by
  have piece (x : ker proj) : lift x ∈ ker (f.dualMap.comp (A.comp f)) := by
    rw [mem_ker, comp_apply, comp_apply, back, mem_ker.mp x.val.property, map_zero]
  have inj : Function.Injective (lift.codRestrict _ piece) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    rw [← back, ← back]
    exact congrArg f (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  have t := proj.finrank_range_add_finrank_ker
  omega

end
end PerfectJoint.Schur
