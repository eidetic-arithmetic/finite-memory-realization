import Std

/-!
# Sampling conditional entropy

The reference system is held fixed throughout. `H xs` models the entropy of
the indicated registers conditional on that reference. The only entropy
hypotheses are normalization and strong subadditivity in diminishing
increments form. In particular neither conditional entropies nor the
increments in the chain rule are assumed nonnegative.

The scalar type can be any ordered additive group with integer scalar
multiplication. All inequalities are stated with denominators cleared.
-/

namespace PerfectJoint.Sampling

open Std Lean.Grind AddCommMonoid AddCommGroup NatModule OrderedAdd

variable {I T R : Type} [IntModule R] [LE R] [IsPreorder R] [OrderedAdd R]

/-- The difference is the single-register conditional entropy given
the fixed reference and the indicated list. We use a right-to-left order. -/
def increment (H : List I → R) (i : I) (xs : List I) : R :=
  H (i :: xs) - H xs

def SSA (H : List I → R) : Prop :=
  ∀ (i : I) (ys xs : List I), xs.Nodup → i ∉ xs → ys.Sublist xs →
    increment H i xs ≤ increment H i ys

omit [LE R] [IsPreorder R] [OrderedAdd R] in
theorem chain (H : List I → R) (i : I) (xs : List I) :
    increment H i xs + H xs = H (i :: xs) :=
  sub_add_cancel

/-- Each list entry is one equiprobable sample. Repetitions are allowed. -/
def total (H : List I → R) (take : T → I → Bool) (samples : List T) (xs : List I) :=
  (samples.map fun s => H (xs.filter (take s))).sum

/-- On inserting a position, the aggregate increase is at least its full
chain increment times its *exact* number of inclusions. -/
theorem insert_bound (H : List I → R) (hssa : SSA H) (take : T → I → Bool)
    (samples : List T) (i : I) (xs : List I) (hn : xs.Nodup) (hi : i ∉ xs) :
    samples.countP (fun s => take s i) • increment H i xs + total H take samples xs ≤
      total H take samples (i :: xs) := by
  induction samples with
  | nil =>
    simp only [total, List.countP_nil, zero_nsmul, zero_add, List.map_nil, le_refl]
  | cons s ss ih =>
    change _ + (H (xs.filter (take s)) + total H take ss xs) ≤
      H ((i :: xs).filter (take s)) + total H take ss (i :: xs)
    rw [List.countP_cons, List.filter_cons]
    cases h : take s i with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [add_left_comm]
      exact add_le_right _ ih
    | true =>
      simp only [ite_true, add_nsmul, one_nsmul]
      have he := add_le_left (hssa i _ xs hn hi (List.filter_sublist (p := take s)))
        (H (xs.filter (take s)))
      rw [chain] at he
      rw [add_assoc, ← add_assoc (increment H i xs), add_left_comm]
      exact add_le_add he ih

/-- A regular multiset of arbitrary subsets. If every position appears
exactly m times, take k = 1. For inclusion probability 1/k take
m = samples.length. The proof needs equality of the counts even for
negative chain increments. -/
theorem sampling (H : List I → R) (h0 : H [] = 0) (hssa : SSA H)
    (take : T → I → Bool) (samples : List T) (xs : List I) (hn : xs.Nodup)
    (k m : Nat) (balance : ∀ i ∈ xs, k * samples.countP (fun s => take s i) = m) :
    m • H xs ≤ k • total H take samples xs := by
  induction xs with
  | nil =>
    have hz : total H take samples [] = 0 := by
      unfold total
      induction samples with
      | nil => rfl
      | cons s ss ih =>
        rw [List.map_cons, List.sum_cons, List.filter_nil, h0, zero_add]
        exact ih (by simp)
    rw [hz, h0, nsmul_zero, nsmul_zero]
    exact le_refl _
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    have htail := ih ht (fun j hj => balance j (List.mem_cons_of_mem i hj))
    have hstep := nsmul_le_nsmul (k := k) (insert_bound H hssa take samples i xs ht hi)
    rw [nsmul_add, ← mul_nsmul, balance i (List.mem_cons_self ..)] at hstep
    rw [← chain H i xs, nsmul_add]
    exact le_trans (add_le_right _ htail) hstep

section Groups
variable {G A : Type} [DecidableEq G] [DecidableEq A]

/-- Independent uniform choices, one label per group, presented as a list
of inclusion masks. Each branch contributes every continuation exactly once. -/
def draws (labels : List A) : List G → List (G × A → Bool)
  | [] => [fun _ => false]
  | g :: groups =>
    labels.flatMap fun a => (draws labels groups).map fun rest p =>
      if p.1 = g then a == p.2 else rest p

private theorem sum_const {B : Type} (l : List B) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sum_hits (labels : List A) (a : A) (c : Nat) :
    (labels.map fun b => if (b == a) then c else 0).sum = labels.count a * c := by
  induction labels with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    cases h : b == a <;> simp [Nat.succ_mul, Nat.add_comm]

theorem draws_length (labels : List A) (groups : List G) :
    (draws labels groups).length = labels.length ^ groups.length := by
  induction groups with
  | nil => simp [draws]
  | cons g gs ih =>
    rw [draws, List.length_flatMap]
    simp only [List.length_map, sum_const, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- Every position has inclusion probability 1/K in the uniform product.
This identity of natural numbers does not require division. -/
theorem draws_count (labels : List A) (hn : labels.Nodup) (groups : List G)
    (g : G) (hg : g ∈ groups) (a : A) (ha : a ∈ labels) :
    labels.length * (draws labels groups).countP (fun s => s (g,a)) =
      (draws labels groups).length := by
  induction groups with
  | nil => simp at hg
  | cons b bs ih =>
    rw [draws, List.countP_flatMap, List.length_flatMap]
    simp only [List.length_map, sum_const, Function.comp_def, List.countP_map]
    by_cases h : g = b
    · have eq (c : A) :
          ((draws labels bs).countP (fun _ => c == a)) =
            if (c == a) then (draws labels bs).length else 0 := by
        cases hca : c == a <;> simp [List.countP_true, List.countP_false]
      simp only [h, ↓reduceIte, eq, sum_hits, hn.count, ha, Nat.one_mul]
    · have tail := ih ((List.mem_cons.mp hg).resolve_left h)
      simp only [h, ↓reduceIte, sum_const, tail]

/-- All nK positions, grouped by use. -/
def grid (groups : List G) (labels : List A) : List (G × A) :=
  groups.flatMap fun g => labels.map fun a => (g,a)

omit [DecidableEq G] [DecidableEq A] in
theorem grid_nodup (groups : List G) (labels : List A) (hg : groups.Nodup)
    (ha : labels.Nodup) : (grid groups labels).Nodup := by
  unfold grid
  induction groups with
  | nil => exact List.nodup_nil
  | cons g gs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hg
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_, ih ht, ?_⟩
    · exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) ha
    · intro a h₁ b h₂
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨k, hks, h⟩ := List.mem_flatMap.mp h₂
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      intro eq
      have he : g = k := congrArg Prod.fst eq
      exact hn (he.symm ▸ hks)

/-- For nonempty labels of size K, dividing by K times the number of draws
over the reals gives E H(selected | R) ≥ H(all | R) / K. -/
theorem grouped_sampling (H : List (G × A) → R) (h0 : H [] = 0) (hssa : SSA H)
    (groups : List G) (labels : List A) (hg : groups.Nodup) (ha : labels.Nodup) :
    (labels.length ^ groups.length) • H (grid groups labels) ≤
      labels.length • total H id (draws labels groups) (grid groups labels) := by
  rw [← draws_length labels groups]
  apply sampling H h0 hssa id _ _ (grid_nodup groups labels hg ha)
  intro p hp
  obtain ⟨g, hgs, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨a, has, rfl⟩ := List.mem_map.mp h
  exact draws_count labels ha groups g hgs a has

/-- The second sampling bound uses two further inputs. The entropy of all
unconditioned outputs is at least the number of positions times the rate
(log output dimension minus deficit). Mutual information with the reference
is at most twice its log dimension. No hypothesis on a sampled subsystem
is needed. -/
theorem grouped_reference (H : List (G × A) → R) (h0 : H [] = 0) (hssa : SSA H)
    (groups : List G) (labels : List A) (hg : groups.Nodup) (ha : labels.Nodup)
    (rate entropy logRef : R)
    (lower : (groups.length * labels.length) • rate ≤ entropy)
    (loss : entropy - H (grid groups labels) ≤ (2 : Nat) • logRef) :
    (labels.length ^ groups.length) •
      ((groups.length * labels.length) • rate - (2 : Nat) • logRef) ≤
        labels.length • total H id (draws labels groups) (grid groups labels) := by
  apply le_trans _ (grouped_sampling H h0 hssa groups labels hg ha)
  apply nsmul_le_nsmul
  apply (add_le_left_iff ((2 : Nat) • logRef)).mpr
  rw [sub_add_cancel]
  have h := add_le_left loss (H (grid groups labels))
  rw [sub_add_cancel, add_comm] at h
  exact le_trans lower h

end Groups
end PerfectJoint.Sampling
