import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The direction condition and five-point cliques

The first lemma isolates the only degree-three test needed of the
sampled directions. The rest of the proof works with equivalence classes
given by coordinates, and does not require an entire affine plane.
-/

namespace PerfectJoint.Geometry
open Finset

variable {S D F : Type}

/-- Every two distinct points can share a coordinate in at most one
direction. A coordinate value names the corresponding parallel line. -/
structure Net (S D F : Type) where
  val : D → S → F
  unique : ∀ {a b : S} {i j : D}, a ≠ b → val i a = val i b → val j a = val j b → i = j

namespace Net

variable (N : Net S D F)
def near (a b : S) : Prop := ∃ i, N.val i a = N.val i b
def clique (H : Finset S) : Prop := ∀ a ∈ H, ∀ b ∈ H, a ≠ b → N.near a b

/-- In a quadrangle without collinear triples, opposite sides are
parallel. Express the four exclusions by comparing actual heights. -/
def Parallel : Prop :=
  ∀ {a b c d : S} {i j : D},
    a ≠ b → c ≠ d →
    N.val i a = N.val i b → N.val j c = N.val j d →
    N.val i a ≠ N.val i c → N.val i a ≠ N.val i d →
    N.val j c ≠ N.val j a → N.val j c ≠ N.val j b →
    N.near a c → N.near b c → N.near a d → N.near b d →
    i = j

lemma near_flip {a b : S} (h : N.near a b) : N.near b a := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩

end Net

section Slopes
variable [Field F]

def affine (slope : D → F) (inj : Function.Injective slope) : Net (F × F) D F where
  val i a := a.2 - slope i * a.1
  unique := by
    intro a b i j hab hi hj
    have h : a.1 - b.1 ≠ 0 := by
      intro e
      have e' := sub_eq_zero.mp e
      rw [e'] at hi
      exact hab (Prod.ext e' (sub_left_inj.mp hi))
    apply inj
    apply mul_right_cancel₀ h
    linear_combination hj - hi

/-- A consequence of avoiding nonzero polynomials of degree at most
three on tuples of at most six distinct slopes. Only w needs to be
distinct from every other index. The first inequality is its nonzero
linear coefficient, evaluated at the other five slopes. -/
def Test (s : D → F) : Prop :=
  ∀ x y z u v w, w ≠ x → w ≠ y → w ≠ z → w ≠ u → w ≠ v →
    (s x-s z)*(s u-s v) ≠ (s x-s v)*(s y-s z) →
    (s y-s w)*(s x-s z)*(s u-s v) ≠ (s u-s w)*(s x-s v)*(s y-s z)

lemma coord_ne {a b : F × F} {i : F} (h : a ≠ b)
    (eq : a.2-i*a.1 = b.2-i*b.1) : a.1-b.1 ≠ 0 := by
  intro e
  have e' := sub_eq_zero.mp e
  rw [e'] at eq
  exact h (Prod.ext e' (sub_left_inj.mp eq))

lemma slopes_parallel (s : D → F) (inj : Function.Injective s) (test : Test s) :
    (affine s inj).Parallel := by
  intro a b c d x w hab hcd hx hw hac had hca hcb ac bc ad bd
  obtain ⟨y, hy⟩ := ac
  obtain ⟨z, hz⟩ := bc
  obtain ⟨u, hu⟩ := ad
  obtain ⟨v, hv⟩ := bd
  by_contra e
  have wy : w ≠ y := by intro h; subst y; exact hca hy.symm
  have wz : w ≠ z := by intro h; subst z; exact hcb hz.symm
  have wu : w ≠ u := by intro h; subst u; exact hca (hw.trans hu.symm)
  have wv : w ≠ v := by intro h; subst v; exact hcb (hw.trans hv.symm)
  have yz : s y ≠ s z := by
    intro h
    have h' := inj h
    subst z
    have xy := (affine s inj).unique hab hx (hy.trans hz.symm)
    subst y
    exact hac hy
  have uv : s u ≠ s v := by
    intro h
    have h' := inj h
    subst v
    have xu := (affine s inj).unique hab hx (hu.trans hv.symm)
    subst u
    exact had hu
  simp only [affine] at hx hw hy hz hu hv
  have ax := coord_ne hab hx
  have cd := coord_ne hcd hw
  have left : (s y-s z)*(a.1-c.1) = (s x-s z)*(a.1-b.1) := by
    linear_combination hx + hz - hy
  have right : (s u-s v)*(a.1-d.1) = (s x-s v)*(a.1-b.1) := by
    linear_combination hx + hv - hu
  have join : (s y-s w)*(a.1-c.1) = (s u-s w)*(a.1-d.1) := by
    linear_combination hu - hw - hy
  apply test x y z u v w (Ne.symm e) wy wz wu wv
  · intro eq
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr yz) (sub_ne_zero.mpr uv)) cd
    linear_combination (s y-s z)*right - (s u-s v)*left - (a.1-b.1)*eq
  · apply mul_right_cancel₀ ax
    linear_combination (s y-s z)*(s u-s v)*join -
      (s y-s w)*(s u-s v)*left + (s u-s w)*(s y-s z)*right

end Slopes


section Cliques

private lemma pick_five [DecidableEq S] (H : Finset S) (h : 5 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, ∃ e ∈ H,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < H.card by omega)
  have ca := card_erase_of_mem ha
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (H.erase a).card by omega)
  have cb := card_erase_of_mem hb
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((H.erase a).erase b).card by omega)
  have cc := card_erase_of_mem hc
  obtain ⟨d, hd, e, he, hde⟩ := one_lt_card.mp
    (show 1 < (((H.erase a).erase b).erase c).card by omega)
  simp only [mem_erase] at hb hc hd he
  exact ⟨a, ha, b, hb.2, c, hc.2.2, d, hd.2.2.2, e, he.2.2.2,
    Ne.symm hb.1, Ne.symm hc.2.1, Ne.symm hd.2.2.1, Ne.symm he.2.2.1,
    Ne.symm hc.1, Ne.symm hd.2.1, Ne.symm he.2.1, Ne.symm hd.1, Ne.symm he.1, hde⟩

namespace Net
variable {N : Net S D F} {H : Finset S}

/-- Every five-point clique has a collinear triple. -/
theorem triple (par : N.Parallel) (hc : N.clique H) (large : 5 ≤ H.card) :
    ∃ i a b c, a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      N.val i a = N.val i b ∧ N.val i a = N.val i c := by
  classical
  obtain ⟨a, ha, b, hb, c, hcc, d, hd, e, he, ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩ :=
    pick_five H large
  obtain ⟨i, hi⟩ := hc a ha b hb ab
  by_contra none
  have off (x) (hx : x ∈ H) (ax : a ≠ x) (bx : b ≠ x) : N.val i a ≠ N.val i x :=
    fun h => none ⟨i,a,b,x,ha,hb,hx,ab,ax,bx,hi,h⟩
  have same (x) (hx : x ∈ H) (ax : a ≠ x) (bx : b ≠ x) (cx : c ≠ x) :
      N.val i c = N.val i x := by
    obtain ⟨j, hj⟩ := hc c hcc x hx cx
    have ca : N.val j c ≠ N.val j a :=
      fun h => none ⟨j,c,x,a,hcc,hx,ha,cx,Ne.symm ac,Ne.symm ax,hj,h⟩
    have cb : N.val j c ≠ N.val j b :=
      fun h => none ⟨j,c,x,b,hcc,hx,hb,cx,Ne.symm bc,Ne.symm bx,hj,h⟩
    have eq := par ab cx hi hj (off c hcc ac bc) (off x hx ax bx) ca cb
      (hc a ha c hcc ac) (hc b hb c hcc bc) (hc a ha x hx ax) (hc b hb x hx bx)
    rw [eq, hj]
  exact none ⟨i,c,d,e,hcc,hd,he,cd,ce,de,same d hd ad bd cd,same e he ae be ce⟩

/-- For two outsiders c,d of a three-point line, their joining
direction is the direction of the line. -/
lemma outsiders_parallel (par : N.Parallel) (hc : N.clique H)
    {a b e c d : S} {i j : D}
    (ha : a ∈ H) (hb : b ∈ H) (he : e ∈ H) (hcc : c ∈ H) (hd : d ∈ H)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (cd : c ≠ d)
    (hi : N.val i a = N.val i b) (hi' : N.val i a = N.val i e)
    (ac : N.val i a ≠ N.val i c) (ad : N.val i a ≠ N.val i d)
    (hj : N.val j c = N.val j d) : i = j := by
  by_contra bad
  have use (x y : S) (hx : x ∈ H) (hy : y ∈ H) (xy : x ≠ y)
      (sx : N.val i a = N.val i x) (sy : N.val i a = N.val i y)
      (ex : N.val j c ≠ N.val j x) (ey : N.val j c ≠ N.val j y) : False := by
    have xc : N.val i x ≠ N.val i c := fun h => ac (sx.trans h)
    have xd : N.val i x ≠ N.val i d := fun h => ad (sx.trans h)
    have yc : N.val i y ≠ N.val i c := fun h => ac (sy.trans h)
    have yd : N.val i y ≠ N.val i d := fun h => ad (sy.trans h)
    exact bad (par xy cd (sx.symm.trans sy) hj xc xd ex ey
      (hc x hx c hcc (fun e => xc (congrArg _ e))) (hc y hy c hcc (fun e => yc (congrArg _ e)))
      (hc x hx d hd (fun e => xd (congrArg _ e))) (hc y hy d hd (fun e => yd (congrArg _ e))))
  by_cases ja : N.val j c = N.val j a
  · exact use b e hb he be hi hi'
      (fun h => bad (N.unique ab hi (ja.symm.trans h)))
      (fun h => bad (N.unique ae hi' (ja.symm.trans h)))
  by_cases jb : N.val j c = N.val j b
  · exact use a e ha he ae rfl hi' ja
      (fun h => bad (N.unique be (hi.symm.trans hi') (jb.symm.trans h)))
  exact use a b ha hb ab rfl hi ja jb


/-- A clique on two parallel lines cannot have three points on one
and two points on the other. Compare the direction ac to bd and ed. -/
lemma no_three_two (par : N.Parallel) (hc : N.clique H)
    {a b e c d : S} {i : D}
    (ha : a ∈ H) (hb : b ∈ H) (he : e ∈ H) (hcc : c ∈ H) (hd : d ∈ H)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (cd : c ≠ d)
    (hi : N.val i a = N.val i b) (hi' : N.val i a = N.val i e)
    (ac : N.val i a ≠ N.val i c) (ad : N.val i a ≠ N.val i d) : False := by
  obtain ⟨j,hj⟩ := hc c hcc d hd cd
  have eq := outsiders_parallel par hc ha hb he hcc hd ab ae be cd hi hi' ac ad hj
  subst j
  have ac' : a ≠ c := fun h => ac (congrArg _ h)
  have ad' : a ≠ d := fun h => ad (congrArg _ h)
  obtain ⟨k,hk⟩ := hc a ha c hcc ac'
  have ik : i ≠ k := fun h => ac (by rw [h,hk])
  have same (x : S) (hx : x ∈ H) (ax : a ≠ x) (ix : N.val i a = N.val i x) :
      N.val k x = N.val k d := by
    have xd : x ≠ d := fun h => ad (ix.trans (congrArg _ h))
    have cx : c ≠ x := fun h => ac (ix.trans (congrArg _ h.symm))
    obtain ⟨l,hl⟩ := hc x hx d hd xd
    have il : i ≠ l := fun h => ad (ix.trans (by rw [h,hl]))
    have kx : N.val k a ≠ N.val k x := fun h => ik (N.unique ax ix h)
    have kd : N.val k a ≠ N.val k d := fun h => ik (N.unique cd hj (hk.symm.trans h))
    have la : N.val l x ≠ N.val l a := fun h => il (N.unique ax ix h.symm)
    have lc : N.val l x ≠ N.val l c := fun h => il (N.unique cd hj (h.symm.trans hl))
    have e := par ac' xd hk hl kx kd la lc
      (hc a ha x hx ax) (hc c hcc x hx cx) (hc a ha d hd ad') (hc c hcc d hd cd)
    rw [e,hl]
  exact ik (N.unique be (hi.symm.trans hi') ((same b hb ab hi).trans (same e he ae hi').symm))

theorem near_line (par : N.Parallel) (hc : N.clique H) (large : 5 ≤ H.card) :
    ∃ i z e, ∀ a ∈ H, a ≠ e → N.val i a = z := by
  obtain ⟨i,a,b,e,ha,hb,he,ab,ae,be,hi,hi'⟩ := triple par hc large
  by_cases out : ∃ c ∈ H, N.val i a ≠ N.val i c
  · obtain ⟨c,hcc,ac⟩ := out
    refine ⟨i,N.val i a,c,?_⟩
    intro d hd dc
    by_contra bad
    exact no_three_two par hc ha hb he hcc hd ab ae be dc.symm hi hi' ac (Ne.symm bad)
  exact ⟨i,N.val i a,a,fun d hd _ => by_contra (fun h => out ⟨d,hd,Ne.symm h⟩)⟩

def Noncollinear (N : Net S D F) (H : Finset S) : Prop :=
  ∀ i z, ∃ a ∈ H, N.val i a ≠ z

def touches (N : Net S D F) (H : Finset S) (p : S) : Prop :=
  ∀ x ∈ H, N.near p x

variable [DecidableEq S]

lemma add_touch {p : S} (hc : N.clique H) (hp : N.touches H p) :
    N.clique (insert p H) := by
  intro a ha b hb ab
  rcases mem_insert.mp ha with ha'|ha'
  · rw [ha'] at ab ⊢
    exact hp b ((mem_insert.mp hb).resolve_left (Ne.symm ab))
  rcases mem_insert.mp hb with hb'|hb'
  · rw [hb']
    exact N.near_flip (hp a ha')
  exact hc a ha' b hb' ab

lemma anchored_line (par : N.Parallel) (hc : N.clique H) (nc : N.Noncollinear H)
    (four : H.card = 4) {p : S} (hp : N.touches H p) (fresh : p ∉ H) :
    ∃ i e, ∀ x ∈ H, x ≠ e → N.val i x = N.val i p := by
  obtain ⟨i,z,e,h⟩ := near_line par (add_touch hc hp)
    (by rw [card_insert_of_notMem fresh, four])
  obtain ⟨a,ha,bad⟩ := nc i z
  have ae : a = e := by_contra (fun ne => bad (h a (mem_insert_of_mem ha) ne))
  have pe : p ≠ e := fun t => fresh (t.symm ▸ ae ▸ ha)
  exact ⟨i,e,fun x hx xe =>
    (h x (mem_insert_of_mem hx) xe).trans (h p (mem_insert_self _ _) pe).symm⟩

/-- Two points adjacent in the *free-entry graph* cannot both touch a
noncollinear clique of four. Points already in the clique are allowed. -/
theorem no_edge_after_four (par : N.Parallel) (hc : N.clique H)
    (nc : N.Noncollinear H) (four : H.card = 4) {p q : S}
    (hp : N.touches H p) (hq : N.touches H q) : N.near p q := by
  by_cases ph : p ∈ H
  · exact N.near_flip (hq p ph)
  by_cases qh : q ∈ H
  · exact hp q qh
  obtain ⟨i,e,h⟩ := anchored_line par hc nc four hp ph
  obtain ⟨j,f,k⟩ := anchored_line par hc nc four hq qh
  have a := pred_card_le_card_erase (s := H) (a := e)
  have b := pred_card_le_card_erase (s := H.erase e) (a := f)
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp
    (show 1 < ((H.erase e).erase f).card by omega)
  simp only [mem_erase] at hx hy
  have ix := h x hx.2.2 hx.2.1
  have jx := k x hx.2.2 hx.1
  have ij := N.unique xy (ix.trans (h y hy.2.2 hy.2.1).symm)
    (jx.trans (k y hy.2.2 hy.1).symm)
  subst j
  exact ⟨i, ix.symm.trans jx⟩

end Net
end Cliques
end PerfectJoint.Geometry
