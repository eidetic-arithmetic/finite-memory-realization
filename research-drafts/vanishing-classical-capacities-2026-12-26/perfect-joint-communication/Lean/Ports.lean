import Std

/-!
# Commutators at distinct output ports

Coordinates are Boolean functions. Lists specify finite coordinate sets,
and a qubit has one X and one Z coordinate. The auxiliary graph uses the
strict upper *block* triangle. The diagonal blocks vanish in their entirety.
-/

namespace PerfectJoint.Ports

variable {A B C : Type}

abbrev Vec (A : Type) := A → Bool
abbrev Mat (A B : Type) := A → B → Bool
abbrev Axis (A : Type) := A × Bool

def parity : List A → Vec A → Bool
  | [], _ => false
  | x :: xs, f => f x ^^ parity xs f

def dot (xs : List A) (x y : Vec A) := parity xs fun i => x i && y i
def mv (ys : List B) (M : Mat A B) (y : Vec B) : Vec A := fun i => dot ys (M i) y
def tr (M : Mat A B) : Mat B A := fun i j => M j i
def add (x y : Vec A) : Vec A := fun i => x i ^^ y i

theorem parity_zero (xs : List A) : parity xs (fun _ => false) = false := by
  induction xs <;> simp [parity, *]

theorem parity_add (xs : List A) (f g : Vec A) :
    parity xs (fun i => f i ^^ g i) = (parity xs f ^^ parity xs g) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [parity, ih]
    have rearrange : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact rearrange _ _ _ _

theorem parity_single [DecidableEq A] (xs : List A) (hn : xs.Nodup)
    (i : A) (hi : i ∈ xs) (f : Vec A) :
    parity xs (fun j => if j = i then f j else false) = f i := by
  induction xs with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    rw [parity]
    by_cases e : j = i
    · subst j
      have hz (l : List A) (h : i ∉ l) :
          parity l (fun j => if j = i then f j else false) = false := by
        induction l with
        | nil => rfl
        | cons k ks hk =>
          simp only [List.mem_cons, not_or] at h
          rw [parity, ite_eq_right (Ne.symm h.1), hk h.2]
          rfl
      rw [hz js hj, ite_eq_left rfl, Bool.xor_false]
    · rw [ite_eq_right e, ih ht ((List.mem_cons.mp hi).resolve_left (Ne.symm e)),
        Bool.false_xor]

theorem dot_comm (xs : List A) (x y : Vec A) : dot xs x y = dot xs y x := by
  unfold dot
  apply congrArg (parity xs)
  funext i
  exact Bool.and_comm _ _

theorem dot_add (xs : List A) (x y z : Vec A) :
    dot xs x (add y z) = (dot xs x y ^^ dot xs x z) := by
  unfold dot
  rw [← parity_add]
  apply congrArg (parity xs)
  funext i
  unfold add
  cases x i <;> simp

theorem mv_add (xs : List A) (M : Mat B A) (x y : Vec A) :
    mv xs M (add x y) = add (mv xs M x) (mv xs M y) := by
  funext i
  exact dot_add xs _ _ _

theorem transfer (xs : List A) (ys : List B) (M : Mat A B) (x : Vec A) (y : Vec B) :
    dot xs x (mv ys M y) = dot ys (mv xs (tr M) x) y := by
  induction xs with
  | nil => simp [dot, mv, parity, parity_zero]
  | cons i is ih =>
    have split : mv (i :: is) (tr M) x =
        add (fun j => M i j && x i) (mv is (tr M) x) := rfl
    rw [split, dot_comm ys, dot_add, dot_comm ys y (mv _ _ _), ← ih]
    change ((x i && dot ys (M i) y) ^^ dot is x (mv ys M y)) = _
    cases x i <;> simp [dot, parity_zero, Bool.and_comm]

def axes (xs : List A) := xs.flatMap fun i => [(i,false), (i,true)]
def J (x : Vec (Axis A)) : Vec (Axis A) := fun p => x (p.1, !p.2)

theorem swap_twice (x : Vec (Axis A)) : J (J x) = x := by
  funext p
  simp [J]

theorem swap_transfer (xs : List A) (x y : Vec (Axis A)) :
    dot (axes xs) x (J y) = dot (axes xs) (J x) y := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change ((x (i,false) && y (i,true)) ^^ ((x (i,true) && y (i,false)) ^^
      dot (axes is) x (J y))) = ((x (i,true) && y (i,false)) ^^
        ((x (i,false) && y (i,true)) ^^ dot (axes is) (J x) y))
    rw [ih]
    have rearrange : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by decide
    exact rearrange _ _ _

def symp (xs : List A) (x y : Vec (Axis A)) := dot (axes xs) x (J y)

theorem symp_comm (xs : List A) (x y : Vec (Axis A)) :
    symp xs x y = symp xs y x := by
  unfold symp
  rw [swap_transfer, dot_comm]


/-- Family of factor maps from q qubits to the original K qubits.
Commutator cancellation works for arbitrary matrices, including
overlapping images. There are L ports. -/
abbrev Family (L : Nat) (A B : Type) := Fin L → Mat (Axis B) (Axis A)
abbrev Aux (L : Nat) (A : Type) := (Fin L → Vec (Axis A)) × (Fin L → Vec (Axis A))

variable {L : Nat} (qs : List A) (ks : List B) (F : Family L A B)

/-- The strict upper triangle has block Jq Fᵢᵀ Jk Fⱼ Jq at i < j. -/
def upper (i j : Fin L) (v : Vec (Axis A)) : Vec (Axis A) :=
  if i < j then J (mv (axes ks) (tr (F i)) (J (mv (axes qs) (F j) (J v))))
  else fun _ => false

theorem upper_entry (i j : Fin L) (u v : Vec (Axis A)) :
    dot (axes qs) u (upper qs ks F i j v) =
    if i < j then symp ks (mv (axes qs) (F i) (J u)) (mv (axes qs) (F j) (J v))
    else false := by
  unfold upper
  split
  · rw [swap_transfer, transfer]
    rfl
  · simp [dot, parity_zero]

/-- Restriction of x ↦ (x,Hx) to one direct summand. -/
def T (i : Fin L) (u : Vec (Axis A)) : Aux L A :=
  (fun j => if j = i then u else fun _ => false, fun j => upper qs ks F j i u)

theorem injective (i : Fin L) (u v : Vec (Axis A))
    (h : T qs ks F i u = T qs ks F i v) : u = v := by
  simpa [T] using congrArg (fun x : Aux L A => x.1 i) h

def bracket (ports : List (Fin L)) (x y : Aux L A) :=
  (parity ports fun i => dot (axes qs) (x.1 i) (y.2 i)) ^^
    (parity ports fun i => dot (axes qs) (y.1 i) (x.2 i))

theorem half (ports : List (Fin L)) (hn : ports.Nodup)
    (i j : Fin L) (hi : i ∈ ports) (u v : Vec (Axis A)) :
    (parity ports fun k => dot (axes qs) ((T qs ks F i u).1 k)
      ((T qs ks F j v).2 k)) = dot (axes qs) u (upper qs ks F i j v) := by
  refine Eq.trans ?_ (parity_single ports hn i hi
    (fun k => dot (axes qs) u (upper qs ks F k j v)))
  apply congrArg (parity ports)
  funext k
  by_cases h : k = i <;> simp [T, h, dot, parity_zero]

/-- The two halves of H + Hᵀ. At equal ports both halves vanish. -/
theorem prescribed (ports : List (Fin L)) (hn : ports.Nodup)
    (i j : Fin L) (hi : i ∈ ports) (hj : j ∈ ports) (u v : Vec (Axis A)) :
    bracket qs ports (T qs ks F i u) (T qs ks F j v) =
    if i = j then false else
      symp ks (mv (axes qs) (F i) (J u)) (mv (axes qs) (F j) (J v)) := by
  rw [bracket, half qs ks F ports hn i j hi, half qs ks F ports hn j i hj,
    upper_entry, upper_entry]
  by_cases e : i = j
  · subst j
    simp
  · rw [ite_eq_right e]
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ j < i), Bool.xor_false]
    · rw [ite_eq_right h, ite_eq_left (by omega : j < i), Bool.false_xor, symp_comm]

theorem add_T (i : Fin L) (u v : Vec (Axis A)) :
    T qs ks F i (add u v) =
      (fun j => add ((T qs ks F i u).1 j) ((T qs ks F i v).1 j),
       fun j => add ((T qs ks F i u).2 j) ((T qs ks F i v).2 j)) := by
  have ja {D : Type} (x y : Vec (Axis D)) : J (add x y) = add (J x) (J y) := rfl
  apply Prod.ext
  · funext j a
    by_cases h : j = i <;> simp [T, h, add]
  · funext j a
    by_cases h : j < i
    · simp only [T, upper, h, ite_true, ja, mv_add]
    · simp [T, upper, h, add]

/-- The two surviving pullbacks commute despite the overlap of the factors. -/
theorem cancellation (ports : List (Fin L)) (hn : ports.Nodup)
    (i j : Fin L) (hi : i ∈ ports) (hj : j ∈ ports) (hne : i ≠ j)
    (x y v w : Vec (Axis A)) (hv : v = J x) (hw : w = J y) :
    (bracket qs ports (T qs ks F i x) (T qs ks F j y) ^^
      symp ks (mv (axes qs) (F i) v) (mv (axes qs) (F j) w)) = false := by
  rw [prescribed qs ks F ports hn i j hi hj, ite_eq_right hne, hv, hw, Bool.xor_self]

/-- A list containing exactly one copy of every key. -/
structure Keys (A : Type) where
  words : List (Vec A)
  all : ∀ z, z ∈ words
  distinct : words.Nodup

theorem reindex (keys : Keys A) (d : Vec A) :
    (keys.words.map (add d)).Perm keys.words := by
  have invol : ∀ z, add d (add d z) = z := by
    intro z
    funext i
    unfold add
    cases d i <;> simp
  have distinct : (keys.words.map (add d)).Nodup := by
    refine List.Pairwise.map (add d) ?_ keys.distinct
    intro a b ne eq
    exact ne ((invol a).symm.trans ((congrArg (add d) eq).trans (invol b)))
  refine (List.perm_ext_iff_of_nodup distinct keys.distinct).mpr ?_
  intro z
  exact ⟨fun _ => keys.all z, fun _ => List.mem_map.mpr ⟨add d z, keys.all _, invol z⟩⟩

def sign (b : Bool) : Int := if b then -1 else 1
def sum (l : List A) (f : A → Int) := (l.map f).sum

theorem perm_sum {xs ys : List A} (h : xs.Perm ys) (f : A → Int) :
    sum xs f = sum ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun a => f x + a) ih
  | swap x y l =>
    change f y + (f x + sum l f) = f x + (f y + sum l f)
    omega
  | trans _ _ ih ij => exact ih.trans ij

theorem sum_neg (xs : List A) (f : A → Int) :
    sum xs (fun i => -f i) = -sum xs f := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change -f i + sum is _ = -(f i + sum is f)
    rw [ih]
    omega

theorem character_kill (xs : List A) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs)
    (keys : Keys A) (a b : Vec A) (ne : a ≠ b) :
    sum keys.words (fun z => sign (dot xs (add a b) z)) = 0 := by
  classical
  have diff : ∃ i, a i ≠ b i := by
    exact Classical.byContradiction (fun h =>
      ne (funext fun i => Classical.byContradiction (fun he => h ⟨i, he⟩)))
  obtain ⟨i, hi⟩ := diff
  let d : Vec A := fun j => decide (j = i)
  have hd : dot xs (add a b) d = true := by
    calc
      _ = parity xs (fun j => if j = i then add a b j else false) := by
        apply congrArg (parity xs)
        funext j
        by_cases h : j = i <;> simp [d, h]
      _ = add a b i := parity_single xs hn i (hall i) _
      _ = true := by
        unfold add
        cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢
  let f := fun z => sign (dot xs (add a b) z)
  have flip : (f ∘ add d) = fun z => -f z := by
    funext z
    dsimp only [Function.comp, f]
    rw [dot_add, hd]
    cases dot xs (add a b) z <;> rfl
  have h : sum keys.words (f ∘ add d) = sum keys.words f := by
    simpa only [sum, List.map_map] using perm_sum (reindex keys d) f
  rw [flip, sum_neg] at h
  change sum keys.words f = 0
  omega

variable (xs : List C) (E : Mat C (Axis A))

/-- Exponent contributed by the two displacements for key z.
The target displacement has dual label E z. -/
def exponent (u : Vec C) (v z : Vec (Axis A)) :=
  dot xs u (mv (axes qs) E z) ^^ symp qs v z

theorem exponent_eq (u : Vec C) (v z : Vec (Axis A)) :
    exponent qs xs E u v z =
      dot (axes qs) (add (mv xs (tr E) u) (J v)) z := by
  rw [exponent, transfer, symp, swap_transfer, dot_comm _ (add _ _),
    dot_add, dot_comm _ z, dot_comm _ z]

open scoped Classical

def keySum (keys : Keys (Axis A)) (u : Vec C) (v : Vec (Axis A)) :=
  sum keys.words fun z => sign (exponent qs xs E u v z)

/-- Exact uniform-key average, with the denominator cleared. -/
theorem key_filter (hn : (axes qs).Nodup) (hall : ∀ i, i ∈ axes qs)
    (keys : Keys (Axis A)) (u : Vec C) (v : Vec (Axis A)) :
    keySum qs xs E keys u v =
      if v = J (mv xs (tr E) u) then (keys.words.length : Int) else 0 := by
  unfold keySum
  simp only [exponent_eq]
  split
  · next eq =>
      subst v
      have zero (x : Vec (Axis A)) (z : Vec (Axis A)) :
          dot (axes qs) (add x x) z = false := by
        simp [dot, add, parity_zero]
      simp only [swap_twice, zero]
      suffices h : ∀ l : List (Vec (Axis A)), sum l (fun _ => sign false) = l.length from h _
      intro l
      induction l with
      | nil => rfl
      | cons z l ih =>
        change (1 : Int) + sum l _ = ((l.length + 1 : Nat) : Int)
        omega
  · next ne =>
      apply character_kill _ hn hall keys
      intro eq
      exact ne (by rw [eq, swap_twice])

/-- Distinct ports commute on all terms which survive the key average. -/
theorem commuting_survivors (ports : List (Fin L)) (hn : ports.Nodup)
    (i j : Fin L) (hi : i ∈ ports) (hj : j ∈ ports) (hne : i ≠ j)
    (hq : (axes qs).Nodup) (hall : ∀ a, a ∈ axes qs) (keys : Keys (Axis A))
    (u s : Vec C) (v w : Vec (Axis A))
    (hv : keySum qs xs E keys u v ≠ 0) (hw : keySum qs xs E keys s w ≠ 0) :
    (bracket qs ports (T qs ks F i (mv xs (tr E) u)) (T qs ks F j (mv xs (tr E) s)) ^^
      symp ks (mv (axes qs) (F i) v) (mv (axes qs) (F j) w)) = false := by
  rw [key_filter qs xs E hq hall] at hv hw
  apply cancellation qs ks F ports hn i j hi hj hne
  · split at hv
    · assumption
    · contradiction
  · split at hw
    · assumption
    · contradiction

/-- Sum of the restrictions applied to arbitrary local coefficients. -/
def synth (coeff : Fin L → Vec (Axis A)) : Aux L A :=
  (fun j a => parity (List.finRange L) (fun i => (T qs ks F i (coeff i)).1 j a),
   fun j a => parity (List.finRange L) (fun i => (T qs ks F i (coeff i)).2 j a))

/-- The entire direct-sum map has a left inverse. This gives independence
of the auxiliary generators even across ports. -/
theorem independent (coeff : Fin L → Vec (Axis A)) :
    (synth qs ks F coeff).1 = coeff := by
  funext j a
  refine Eq.trans ?_ (parity_single (List.finRange L) (List.nodup_finRange L)
    j (List.mem_finRange j) (fun i => coeff i a))
  apply congrArg (parity (List.finRange L))
  funext i
  by_cases e : j = i
  · subst j
    simp [T]
  · simp [T, e, Ne.symm e]

theorem axes_complete (l : List A) (hall : ∀ i, i ∈ l) :
    ∀ a, a ∈ axes l := by
  rintro ⟨i,b⟩
  refine List.mem_flatMap.mpr ⟨i, hall i, ?_⟩
  cases b <;> simp

theorem axes_distinct (l : List A) (hn : l.Nodup) : (axes l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have fresh (b : Bool) : (a,b) ∉ axes l := by
      intro h
      obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      simp at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ha hi
    change ((a,false) :: (a,true) :: axes l).Nodup
    simp [fresh, ih ht]

/-- Specialization to all L ports. q and k count qubits, c counts
target label bits. E may be any matrix, including padding with zeros. -/
theorem finite_ports {q k c : Nat} (family : Family L (Fin q) (Fin k))
    (embed : Mat (Fin c) (Axis (Fin q))) (keys : Keys (Axis (Fin q)))
    (i j : Fin L) (ne : i ≠ j) (u s : Vec (Fin c)) (v w : Vec (Axis (Fin q)))
    (hv : keySum (List.finRange q) (List.finRange c) embed keys u v ≠ 0)
    (hw : keySum (List.finRange q) (List.finRange c) embed keys s w ≠ 0) :
    let qubits := List.finRange q
    let input := List.finRange k
    let control := fun a x => T qubits input family a (mv (List.finRange c) (tr embed) x)
    (bracket qubits (List.finRange L) (control i u) (control j s) ^^
      symp input (mv (axes qubits) (family i) v) (mv (axes qubits) (family j) w)) = false :=
  commuting_survivors (List.finRange q) (List.finRange k) family (List.finRange c) embed
    (List.finRange L) (List.nodup_finRange L) i j (List.mem_finRange i)
    (List.mem_finRange j) ne (axes_distinct _ (List.nodup_finRange q))
    (axes_complete _ List.mem_finRange) keys u s v w hv hw

end PerfectJoint.Ports
