import Sampling

/-!
# Thinning by commuting expectations

Elementary projections act on a state type, which may also carry a
reference. Idempotence and commutation are sufficient for the entire
lattice calculation. The analytic inputs are the entropy gain identity
for a single projection and data processing for a single projection.
The entropy set function need not be monotone increasing.
-/

namespace PerfectJoint.Thinning
open Std Lean.Grind AddCommMonoid AddCommGroup NatModule OrderedAdd
open PerfectJoint.Sampling

variable {I X R B : Type}

/-- The transformations commute. No joint diagonalization of their
implementing unitaries is assumed. -/
structure Projections (I X : Type) where
  E : I → X → X
  idem : ∀ i x, E i (E i x) = E i x
  commute : ∀ i j x, E i (E j x) = E j (E i x)

namespace Projections
variable (P : Projections I X)

def run : List I → X → X
  | [], x => x
  | i :: is, x => P.E i (run is x)

theorem move (i : I) (is : List I) (x : X) :
    P.run is (P.E i x) = P.E i (P.run is x) := by
  induction is with
  | nil => rfl
  | cons j is ih => rw [run, ih, P.commute, run]

theorem fixed (i : I) (is : List I) (hi : i ∈ is) (x : X) :
    P.E i (P.run is x) = P.run is x := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · rw [run, P.idem]
    · rw [run, P.commute, ih h]

theorem absorb {is js : List I} (h : js ⊆ is) (x : X) :
    P.run is (P.run js x) = P.run is x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [run, P.move, P.fixed _ is (h (List.mem_cons_self ..))]
    exact ih (fun _ hk => h (List.mem_cons_of_mem j hk))

variable [DecidableEq I]

def complement (all kept : List I) := all.filter (fun i => decide (i ∉ kept))

theorem outside (i : I) (all kept : List I) :
    i ∈ complement all kept ↔ i ∈ all ∧ i ∉ kept := by
  simp [complement]

def keep (all kept : List I) (x : X) := P.run (complement all kept) x

theorem keep_full (all : List I) (x : X) : P.keep all all x = x := by
  have h : complement all all = [] := by
    cases e : complement all all with
    | nil => rfl
    | cons i is =>
      have := (outside i all all).mp (by rw [e]; exact List.mem_cons_self ..)
      exact False.elim (this.2 this.1)
  rw [keep, h, run]

theorem restrict (all : List I) {s t : List I} (h : s ⊆ t) (x : X) :
    P.keep all s (P.keep all t x) = P.keep all s x := by
  apply P.absorb
  intro i hi
  obtain ⟨hmem, hn⟩ := (outside i all t).mp hi
  exact (outside i all s).mpr ⟨hmem, fun his => hn (h his)⟩

omit [DecidableEq I] in
/-- Equal sets of projections give equal maps even with different orders
and arbitrary repetitions. -/
theorem same {is js : List I} (h : js ⊆ is) (h' : is ⊆ js) (x : X) :
    P.run is x = P.run js x := by
  rw [← P.absorb h x]
  clear h
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [run, ih (fun _ hk => h' (List.mem_cons_of_mem i hk)),
        P.fixed i js (h' (List.mem_cons_self ..))]

theorem erase_one (all : List I) (i : I) (hi : i ∈ all) (s : List I)
    (hs : i ∉ s) (x : X) :
    P.E i (P.keep all (i :: s) x) = P.keep all s x := by
  change P.run (i :: complement all (i :: s)) x = P.run (complement all s) x
  apply P.same
  · intro j hj
    obtain ⟨hmem, hn⟩ := (outside j all s).mp hj
    by_cases he : j = i
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons.mpr (.inr ((outside ..).mpr
        ⟨hmem, fun h => (List.mem_cons.mp h).elim he hn⟩))
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact (outside ..).mpr ⟨hi, hs⟩
    · obtain ⟨hmem, hn⟩ := (outside ..).mp h
      exact (outside ..).mpr ⟨hmem, fun h => hn (List.mem_cons_of_mem i h)⟩

end Projections

variable [IntModule R] [LE R] [IsPreorder R] [OrderedAdd R]

/-- Analytic inputs for the entropy argument. -/
structure Entropy (P : Projections I X) (R : Type) [IntModule R] [LE R] where
  H : X → R
  D : X → X → R
  gain : ∀ i x, H (P.E i x) - H x = D x (P.E i x)
  dpi : ∀ i x y, D (P.E i x) (P.E i y) ≤ D x y

namespace Entropy
variable {P : Projections I X} (A : Entropy P R)

omit [OrderedAdd R] in
theorem composite (is : List I) (x y : X) :
    A.D (P.run is x) (P.run is y) ≤ A.D x y := by
  induction is with
  | nil => exact le_refl _
  | cons i is ih => exact le_trans (A.dpi i _ _) ih

variable [DecidableEq I] (all : List I) (full : ∀ i, i ∈ all) (x : X)

/-- Entropy relative to the fully averaged output. -/
def relative (s : List I) := A.H (P.keep all s x) - A.H (P.keep all [] x)

include full in
theorem diminishing : SSA (A.relative all x) := by
  intro i s t _ hi h
  let f := P.keep all (i :: s)
  have h₁ : f (P.keep all (i :: t) x) = P.keep all (i :: s) x :=
    P.restrict all (List.Sublist.subset (h.cons_cons i)) x
  have h₂ : f (P.keep all t x) = P.keep all s x := by
    rw [← P.erase_one all i (full i) t hi x]
    change P.run _ (P.E i _) = _
    rw [P.move]
    exact (congrArg (P.E i) h₁).trans (P.erase_one all i (full i) s
      (fun h' => hi (h.subset h')) x)
  have bound : A.D (f (P.keep all (i :: t) x)) (f (P.keep all t x)) ≤
      A.D (P.keep all (i :: t) x) (P.keep all t x) := A.composite _ _ _
  have eq (l : List I) (hn : i ∉ l) :
      A.H (P.keep all l x) - A.H (P.keep all (i :: l) x) =
      A.D (P.keep all (i :: l) x) (P.keep all l x) := by
    simpa only [P.erase_one all i (full i) l hn x] using A.gain i (P.keep all (i :: l) x)
  rw [h₁, h₂, ← eq s (fun hs => hi (h.subset hs)), ← eq t hi] at bound
  unfold increment relative
  have shift (a b c : R) : a - c - (b - c) = -(b - a) := by
    rw [neg_sub, sub_eq_iff]
    apply (add_left_inj c).mp
    rw [add_assoc, sub_add_cancel, sub_add_cancel, sub_add_cancel]
  rw [shift, shift, neg_le_iff, neg_neg]
  exact bound

include full in
/-- For a regular finite distribution of masks the fraction is m/(kN),
where N is the length of the list of samples. -/
theorem thinning (take : B → I → Bool) (samples : List B) (hn : all.Nodup)
    (k m : Nat) (balance : ∀ i ∈ all, k * samples.countP (fun s => take s i) = m) :
    m • (A.H x - A.H (P.keep all [] x)) ≤
    k • (samples.map fun s => A.H (P.keep all (all.filter (take s)) x) -
                          A.H (P.keep all [] x)).sum := by
  have e := sampling (A.relative all x) (sub_self _) (A.diminishing all full x)
    take samples all hn k m balance
  simpa only [total, relative, P.keep_full] using e

end Entropy
end PerfectJoint.Thinning
