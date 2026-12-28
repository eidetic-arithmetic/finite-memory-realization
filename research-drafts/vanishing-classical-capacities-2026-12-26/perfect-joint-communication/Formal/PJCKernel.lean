import PJCDrift
import PJCDirections

/-!
# Four restrictions suffice

The costs below are deterministic. A deletion order can depend on one
line that it must avoid. It need not minimize any sum of costs. The
path estimate is used only along one order at a time. Vertices with a
common setting are permitted throughout.
-/

namespace PerfectJoint.Geometry
open Finset Drift
open scoped Classical
noncomputable section

variable {V S D F : Type}

structure Plan (V S D F : Type) where
  net : Net S D F
  site : V → S
  a : Finset V → ℝ
  cost : Finset V → V → ℝ
  d : ℝ

namespace Plan
variable (G : Plan V S D F)

def plain (T : Finset V) : Prop :=
  ∀ v ∈ T, ∀ w ∈ T, G.net.near (G.site v) (G.site w)

def left (T : Finset V) (v : V) :=
  (T.erase v).filter (fun w => G.net.near (G.site w) (G.site v))

/-- A deletion is allowed only if an unrelated setting remains. -/
inductive Walk (good : S → Prop) : Finset V → List ℝ → Prop
  | stop (T) (h : G.plain T) : Walk good T []
  | step {T : Finset V} {v w : V} {zs : List ℝ}
      (hv : v ∈ T) (hw : w ∈ T) (edge : ¬G.net.near (G.site v) (G.site w))
      (ok : good (G.site v)) (tail : Walk good (T.erase v) zs) :
      Walk good T (G.cost T v :: zs)

def Order (good : S → Prop) : Prop :=
  (∀ p, good p) ∨ ∃ i z, ∀ p, good p ↔ G.net.val i p ≠ z

def Rule (B : ℝ) : Prop :=
  (∀ T, G.plain T → G.a T ≤ B) ∧
  ∀ T v, v ∈ T → G.a T ≤ max (G.a (G.left T v)) (G.a (T.erase v) - G.d) + G.cost T v

def Small (U : Finset V) (u : ℝ) : Prop :=
  ∀ T ⊆ U, ∀ good, G.Order good → ∃ zs, G.Walk good T zs ∧ excursion G.d zs ≤ u

def touches (T : Finset V) (H : Finset S) : Prop :=
  ∀ x ∈ T, G.net.touches H (G.site x)

variable {G} {T U : Finset V} {H : Finset S} {u B M : ℝ}

/-- Endpoint selection requires no regularity of the graph. An edge has
an endpoint off any specified line. -/
lemma exist_delete {good : S → Prop} (order : G.Order good) (edge : ¬G.plain T) :
    ∃ v ∈ T, ∃ w ∈ T, ¬G.net.near (G.site v) (G.site w) ∧ good (G.site v) := by
  unfold plain at edge
  push Not at edge
  obtain ⟨v,hv,w,hw,e⟩ := edge
  rcases order with h|⟨i,z,h⟩
  · exact ⟨v,hv,w,hw,e,h _⟩
  by_cases onLine : G.net.val i (G.site v) = z
  · have off : G.net.val i (G.site w) ≠ z := fun t => e ⟨i,onLine.trans t.symm⟩
    exact ⟨w,hw,v,hv,fun r => e (G.net.near_flip r),(h _).mpr off⟩
  exact ⟨v,hv,w,hw,e,(h _).mpr onLine⟩

theorem exists_walk {good : S → Prop} (order : G.Order good) (T : Finset V) :
    ∃ zs, G.Walk good T zs := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : G.plain T
    · exact ⟨[],Walk.stop _ h⟩
    obtain ⟨v,hv,w,hw,e,ok⟩ := exist_delete order h
    obtain ⟨zs,tail⟩ := ih _ (erase_ssubset hv)
    exact ⟨_,Walk.step hv hw e ok tail⟩

lemma touches_mono (ht : G.touches T H) (sub : U ⊆ T) : G.touches U H :=
  fun x hx => ht x (sub hx)

/-- In each application of a rule we may charge the non-neighbour
term or pay the drift and continue down the same path. -/
theorem unroll (rule : G.Rule B) {good : S → Prop} {zs : List ℝ}
    (walk : G.Walk good T zs) (base : B ≤ M)
    (side : ∀ R ⊆ T, ∀ v ∈ R, ∀ w ∈ R, ¬G.net.near (G.site v) (G.site w) →
      good (G.site v) → G.a (G.left R v) ≤ M) :
    G.a T ≤ M + excursion G.d zs := by
  induction walk with
  | stop T h => simpa [excursion] using (rule.1 T h).trans base
  | @step T v w zs hv hw edge ok _ ih =>
    have htail := ih (fun R sub => side R (sub.trans (erase_subset _ _)))
    have hs := side T (Subset.refl _) v hv w hw edge ok
    apply (rule.2 T v hv).trans
    rw [excursion]
    have h₀ := le_max_left (0:ℝ) (excursion G.d zs - G.d)
    have h₁ := le_max_right (0:ℝ) (excursion G.d zs - G.d)
    have h₂ := le_max_right (0:ℝ) (G.cost T v + max 0 (excursion G.d zs - G.d))
    rcases le_total (G.a (G.left T v)) (G.a (T.erase v) - G.d) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith

lemma touches_left (ht : G.touches T H) (v : V) :
    G.touches (G.left T v) (insert (G.site v) H) := by
  intro x hx s hs
  obtain ⟨hm,rel⟩ := mem_filter.mp hx
  rcases mem_insert.mp hs with h|h
  · rw [h]
    exact rel
  exact ht x (mem_of_mem_erase hm) s h

/-- At two anchors, forbid the line they determine. At every other
stage use the unrestricted order. -/
lemma choose_order (hc : G.net.clique H)
    (hn : 3 ≤ H.card → G.net.Noncollinear H) :
    ∃ good, G.Order good ∧ ∀ p, good p → p ∉ H →
      3 ≤ (insert p H).card → G.net.Noncollinear (insert p H) := by
  by_cases two : H.card = 2
  · obtain ⟨a,b,ab,h⟩ := card_eq_two.mp two
    have ha : a ∈ H := by simp [h]
    have hb : b ∈ H := by simp [h]
    obtain ⟨i,hi⟩ := hc a ha b hb ab
    refine ⟨fun p => G.net.val i p ≠ G.net.val i a,
      Or.inr ⟨i,G.net.val i a,fun _ => Iff.rfl⟩,?_⟩
    intro p off _ _ j z
    by_contra none
    push Not at none
    have ja := none a (mem_insert_of_mem ha)
    have jb := none b (mem_insert_of_mem hb)
    have eq := G.net.unique ab hi (ja.trans jb.symm)
    subst j
    exact off ((none p (mem_insert_self ..)).trans ja.symm)
  refine ⟨fun _ => True, Or.inl (fun _ => True.intro),?_⟩
  intro p _ fresh three i z
  rw [card_insert_of_notMem fresh] at three
  obtain ⟨a,ha,bad⟩ := hn (by omega) i z
  exact ⟨a,mem_insert_of_mem ha,bad⟩

/-- The number of paid paths is bounded solely in terms of the number
of recorded settings. There is no multiplicative charge per deletion. -/
theorem descent (par : G.net.Parallel) (rule : G.Rule B)
    (small : G.Small U u) (hu : 0 ≤ u) (sub : T ⊆ U) (ht : G.touches T H)
    (hc : G.net.clique H) (hn : 3 ≤ H.card → G.net.Noncollinear H)
    (n : ℕ) (sz : H.card + n = 4) : G.a T ≤ B + n*u := by
  induction n generalizing T H with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact rule.1 _ (fun v hv w hw =>
      Net.no_edge_after_four par hc (hn (by omega)) (by omega) (ht v hv) (ht w hw))
  | succ n ih =>
    obtain ⟨good,go,hn'⟩ := choose_order hc hn
    obtain ⟨zs,walk,lvl⟩ := small T sub good go
    have side : ∀ R ⊆ T, ∀ v ∈ R, ∀ w ∈ R, ¬G.net.near (G.site v) (G.site w) →
        good (G.site v) → G.a (G.left R v) ≤ B + n*u := by
      intro R rs v hv w hw edge ok
      have fresh : G.site v ∉ H := fun h => edge (G.net.near_flip (ht w (rs hw) _ h))
      have rl : G.left R v ⊆ R := (filter_subset _ _).trans (erase_subset _ _)
      apply ih (rl.trans (rs.trans sub)) (touches_left (touches_mono ht rs) v)
        (Net.add_touch hc (ht v (rs hv))) (hn' _ ok fresh)
      rw [card_insert_of_notMem fresh]
      omega
    refine (unroll rule walk (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)*u)) side).trans ?_
    push_cast
    linarith

theorem four_paths (par : G.net.Parallel) (rule : G.Rule B)
    (small : G.Small U u) (hu : 0 ≤ u) : G.a U ≤ B + 4*u := by
  have ht : G.touches U ∅ := by simp [touches, Net.touches]
  have hc : G.net.clique ∅ := by simp [Net.clique]
  have hn : 3 ≤ (∅ : Finset S).card → G.net.Noncollinear ∅ := by simp
  simpa using descent par rule small hu (Subset.refl U) ht hc hn 4 rfl

end Plan
end
end PerfectJoint.Geometry
