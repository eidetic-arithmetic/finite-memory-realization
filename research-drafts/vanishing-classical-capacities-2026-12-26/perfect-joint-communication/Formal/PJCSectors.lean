import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PerfectJoint.Sectors
open Module LinearMap
noncomputable section

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

/-!
# Surviving Pauli labels of a Bell sector

We use the difference map so the rank identity works in arbitrary
characteristic. In the binary application addition equals subtraction.
-/

abbrev diff (K U : Type) [Field K] [AddCommGroup U] [Module K U] :=
  LinearMap.fst K U U - LinearMap.snd K U U

variable (G H R : Submodule K U)

abbrev survive := (G.prod H) ⊓ R.comap (diff K U)

lemma mem (x y : U) :
    (x,y) ∈ survive G H R ↔ (x ∈ G ∧ y ∈ H) ∧ x-y ∈ R := Iff.rfl

abbrev charge := (diff K U).domRestrict (survive G H R)

theorem range_charge : range (charge G H R) = R ⊓ (G ⊔ H) := by
  ext z
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩, rfl⟩
    rw [mem] at h
    exact ⟨h.2, Submodule.mem_sup.mpr
      ⟨x, h.1.1, -y, H.neg_mem h.1.2, (sub_eq_add_neg x y).symm⟩⟩
  · intro h
    obtain ⟨x,hx,y,hy,hz⟩ := Submodule.mem_sup.mp h.2
    have hh : (x, -y) ∈ survive G H R := by
      rw [mem, sub_neg_eq_add, hz]
      exact ⟨⟨hx,H.neg_mem hy⟩,h.1⟩
    exact ⟨⟨(x,-y),hh⟩, show x - -y = z by rw [sub_neg_eq_add, hz]⟩

def diag : ↥(G ⊓ H) →ₗ[K] survive G H R :=
  (((G ⊓ H).subtype).prod (G ⊓ H).subtype).codRestrict _ (by
    intro x
    exact (mem ..).mpr ⟨x.property, by simp⟩)

theorem diag_inj : Function.Injective (diag G H R) := by
  intro x y h
  exact Subtype.ext (congrArg (fun p : survive G H R => p.val.1) h)

theorem ker_charge : ker (charge G H R) = range (diag G H R) := by
  ext z
  rcases z with ⟨⟨x,y⟩,h⟩
  constructor
  · intro hz
    have e : x = y := sub_eq_zero.mp (mem_ker.mp hz)
    subst y
    exact ⟨⟨x, ((mem ..).mp h).1⟩, rfl⟩
  · rintro ⟨a,e⟩
    rw [← e, mem_ker]
    exact sub_self a.val

theorem dimension [FiniteDimensional K U] :
    finrank K (survive G H R) =
      finrank K ↥(G ⊓ H) + finrank K ↥(R ⊓ (G ⊔ H)) := by
  have eq := (charge G H R).finrank_range_add_finrank_ker
  rw [range_charge, ker_charge, LinearMap.finrank_range_of_inj (diag_inj ..),
    add_comm] at eq
  exact eq.symm

theorem commute (B : U →ₗ[K] U →ₗ[K] K)
    (left : ∀ z ∈ R, ∀ x, B z x = 0) (right : ∀ z ∈ R, ∀ x, B x z = 0)
    {x y u v : U} (h : (x,y) ∈ survive G H R) (k : (u,v) ∈ survive G H R) :
    B x u = B y v := by
  have a := left _ ((mem ..).mp h).2 u
  have b := right _ ((mem ..).mp k).2 y
  rw [map_sub, LinearMap.sub_apply] at a
  rw [map_sub] at b
  exact (sub_eq_zero.mp a).trans (sub_eq_zero.mp b)


/-- A linear functional vanishing on the kernel factors through the charge,
and the factor can be defined on the whole ambient space. -/
lemma through {A : Type} [AddCommGroup A] [Module K A]
    (f : A →ₗ[K] U) (g : A →ₗ[K] K) (h : ker f ≤ ker g) :
    ∃ a : U →ₗ[K] K, g = a.comp f := by
  let _ : Module.Projective K (range f) :=
    Module.Projective.of_basis (Basis.ofVectorSpace K (range f))
  obtain ⟨s, hs⟩ := exists_rightInverse_of_surjective f.rangeRestrict f.range_rangeRestrict
  obtain ⟨a, ha⟩ := (g.comp s).exists_extend
  refine ⟨a, ?_⟩
  ext x
  have step : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  have e := mem_ker.mp (h (mem_ker.mpr
    (show f (x-s (f.rangeRestrict x)) = 0 by rw [map_sub, step, sub_self])))
  rw [map_sub] at e
  exact (sub_eq_zero.mp e).trans (LinearMap.congr_fun ha (f.rangeRestrict x)).symm

/-- The symbols need only cover the diagonal. All other characters are
supplied by independent signs on the radical. -/
theorem signs {W : Type} (letters : W → Module.Dual K (survive G H R))
    (cover : ∀ t : Module.Dual K ↥(G ⊓ H),
      ∃ w, (letters w).comp (diag G H R) = t)
    (desired : Module.Dual K (survive G H R)) :
    ∃ w, ∃ z : Module.Dual K U, desired = letters w + z.comp (charge G H R) := by
  obtain ⟨w, hw⟩ := cover (desired.comp (diag G H R))
  have k : ker (charge G H R) ≤ ker (desired - letters w) := by
    rw [ker_charge]
    rintro _ ⟨a,rfl⟩
    rw [mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (LinearMap.congr_fun hw a).symm
  obtain ⟨z, hz⟩ := through _ _ k
  exact ⟨w, z, by rw [← hz, add_sub_cancel]⟩

theorem incidence [FiniteDimensional K U] [FiniteDimensional K V]
    (J : U →ₗ[K] U) (D : U →ₗ[K] V) (L : V →ₗ[K] U)
    (W : Submodule K U) (fixed : ∀ x ∈ W, J x = x) :
    finrank K W ≤ finrank K V + finrank K ↥(W ⊓ ker (J - LinearMap.id + L.comp D)) := by
  let f := D.domRestrict W
  let e : ker f →ₗ[K] U := W.subtype.comp (ker f).subtype
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  have incl : range e ≤ W ⊓ ker (J - LinearMap.id + L.comp D) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x.val.property, mem_ker.mpr ?_⟩
    have he : D (e x) = 0 := mem_ker.mp x.property
    change J (e x) - e x + L (D (e x)) = 0
    rw [he, map_zero, fixed (e x) x.val.property, sub_self, add_zero]
  have h := Submodule.finrank_mono incl
  rw [LinearMap.finrank_range_of_inj inj] at h
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (range f).finrank_le h

end
end PerfectJoint.Sectors
