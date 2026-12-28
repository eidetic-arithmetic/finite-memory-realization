import Std

/-!
# Rectangular zero-error counts

The converse uses two particular outcomes of the reported switches.
A message can have many possible letter strings. Within a string its
conditional state is unrestricted. The only input from quantum theory
is that every two outputs of the remaining individual block overlap.
-/

namespace PerfectJoint.Alphabet

variable {L n a c M : Nat}

abbrev Word (L n : Nat) := Fin n → Fin L

def number (L : Nat) : (n : Nat) → Word L n → Fin (L ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, w =>
    let t := number L n (fun i => w i.succ)
    ⟨(w 0).val + L * t.val, by
      have h := Nat.mul_le_mul_left L t.isLt
      rw [Nat.mul_succ, Nat.mul_comm L (L ^ n)] at h
      rw [Nat.pow_succ]
      have := (w 0).isLt
      omega⟩

def letters (h : 0 < L) : (n : Nat) → Fin (L ^ n) → Word L n
  | 0, _ => Fin.elim0
  | n + 1, m =>
    Fin.cases ⟨m.val % L, Nat.mod_lt _ h⟩
      (letters h n ⟨m.val / L, (Nat.div_lt_iff_lt_mul h).mpr
        (by rw [← Nat.pow_succ]; exact m.isLt)⟩)

theorem read_letters (h : 0 < L) (n : Nat) (m : Fin (L ^ n)) :
    number L n (letters h n m) = m := by
  induction n with
  | zero =>
    apply Fin.ext
    have := m.isLt
    change m.val < 1 at this
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)).symm
  | succ n ih =>
    apply Fin.ext
    simp only [letters, number, Fin.cases_zero, Fin.cases_succ, ih, Nat.mod_add_div]

theorem read_number (h : 0 < L) (n : Nat) (w : Word L n) :
    letters h n (number L n w) = w := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [letters, number, Fin.cases_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (w 0).isLt]
    · let t := number L n (fun i => w i.succ)
      have e : ((w 0).val + L * t.val) / L = t.val := by
        rw [Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (w 0).isLt, Nat.zero_add]
      have e' (ht : ((w 0).val + L * t.val) / L < L ^ n) :
          (⟨((w 0).val + L * t.val) / L, ht⟩ : Fin (L ^ n)) = t := Fin.ext e
      simp only [letters, number, Fin.cases_succ]
      dsimp only [t] at e'
      rw [e']
      exact congrFun (ih (fun i => w i.succ)) j

private theorem count_bound {X : Type} [DecidableEq X] (xs ys : List X)
    (h : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    have hx := sub (List.mem_cons_self ..)
    have tail : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; exact hn (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have e := ih _ ht tail
    rw [List.length_erase_of_mem hx] at e
    have := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

theorem word_bound (h : 0 < L) (w : Fin M → Word L n)
    (hw : Function.Injective w) : M ≤ L ^ n := by
  let f := fun i => number L n (w i)
  have hf : Function.Injective f := by
    intro i j hij
    apply hw
    simpa only [f, read_number] using congrArg (letters h n) hij
  have hd : ((List.finRange M).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (hf eq))
      (List.nodup_finRange M))
  have b := count_bound _ (List.finRange (L ^ n)) hd (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using b

/-- A branch consists of all possible strings and conditional states.
The relation overlap is nonorthogonality after the remaining channel.
Its arguments can be states of the entire remaining block. -/
structure Branch (L n M : Nat) (X : Type) where
  possible : Fin M → Word L n → X → Prop
  nonempty : ∀ i, ∃ w x, possible i w x
  overlap : X → X → Prop
  noPair : ∀ x y, overlap x y
  separates : ∀ i j w x y, possible i w x → possible j w y → overlap x y → i = j

theorem one_sided {X : Type} (h : 0 < L) (b : Branch L n M X) : M ≤ L ^ n := by
  let w i := Classical.choose (b.nonempty i)
  have hit (i) : ∃ x, b.possible i (w i) x := Classical.choose_spec (b.nonempty i)
  apply word_bound h w
  intro i j he
  obtain ⟨x, hx⟩ := hit i
  obtain ⟨y, hy⟩ := hit j
  rw [he] at hx
  exact b.separates i j (w j) x y hx hy (b.noPair x y)

/-- All letters on the first side and all originals on the second,
and the reverse pattern, give the two bounds. -/
theorem rectangle_upper {X Y : Type} (h : 0 < L)
    (left : Branch L a M X) (right : Branch L c M Y) :
    M ≤ L ^ min a c := by
  by_cases ha : a ≤ c
  · rw [Nat.min_eq_left ha]; exact one_sided h left
  · rw [Nat.min_eq_right (Nat.le_of_not_le ha)]; exact one_sided h right

/-- The three locally useful outcomes of a matched pair. If both
letters are observed we may ignore the second. -/
inductive Observation (L : Nat) (Z : Type)
  | first (i : Fin L)
  | second (i : Fin L)
  | original (z : Z)

variable {Z : Type}

def consistent (support : Fin L → Z → Prop) (i : Fin L) : Observation L Z → Prop
  | .first j => j = i
  | .second j => j = i
  | .original z => support i z

def read (decode : Z → Fin L) : Observation L Z → Fin L
  | .first j => j
  | .second j => j
  | .original z => decode z

/-- Use exactly the matched pairs. This is a decoder for all switch
patterns, including an empty block on either side. -/
theorem rectangle_achieved (h : 0 < L) (support : Fin L → Z → Prop)
    (decode : Z → Fin L) (perfect : ∀ i z, support i z → decode z = i)
    (m : Fin (L ^ min a c)) (out : Fin (min a c) → Observation L Z)
    (possible : ∀ i, consistent support (letters h _ m i) (out i)) :
    number L _ (fun i => read decode (out i)) = m := by
  have e : (fun i => read decode (out i)) = letters h _ m := by
    funext i
    have hi := possible i
    cases ho : out i with
    | first j => rw [ho] at hi; exact hi
    | second j => rw [ho] at hi; exact hi
    | original z => rw [ho] at hi; exact perfect _ z hi
  rw [e, read_letters]

end PerfectJoint.Alphabet
