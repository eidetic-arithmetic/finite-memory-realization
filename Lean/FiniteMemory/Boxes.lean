import FiniteMemory.Endpoints

/-!
An eight-slot description of the control vectors. For any target box,
the convex hull below is the hull of the actual endpoint vectors. No
strict side length assumption is needed.
-/

namespace FiniteMemory
noncomputable section
open Function Finset

abbrev Grid := Fin 8 → ℝ
abbrev Active := Fin 9 → ℝ

def moments (v : Grid) : Active :=
  ![1, v 0 * v 1, ((v 0 + v 1)/2)*((v 2 + v 3)/2), v 2*v 3,
    (v 4 + v 5)/2, (v 6 + v 7)/2, v 4*v 5, ((v 4 + v 5)/2)*((v 6 + v 7)/2), v 6*v 7]

def slots (x y p q : Slots) : Grid :=
  ![x false,x true,y false,y true,p false,p true,q false,q true]

def slack (a b c : ℝ) (m : Active) : ℝ :=
  m 6 + a^2*m 0 + b^2*m 8 - 2*a*m 4 + 2*a*b*m 5 - 2*b*m 7 +
  (m 1 - (1+c)*m 2 + c*m 3)

theorem slack_moments (a b c : ℝ) (x y p q : Slots) :
    slack a b c (moments (slots x y p q)) =
      mismatchCoeff a b p q + clockCoeff c x y := by
  simp [slack,moments,slots,mismatchCoeff,clockCoeff,prod,mean]
  ring

theorem slack_point (a b c x y p q : ℝ) :
    slack a b c (moments ![x,x,y,y,p,p,q,q]) = mismatch a b p q + clock c x y := by
  simp [slack,moments,mismatch,clock]
  ring

set_option maxHeartbeats 2000000 in
theorem interpolate (v : Grid) (i : Fin 8) (l h t : ℝ) :
    moments (update v i ((1-t)*l+t*h)) =
      (1-t) • moments (update v i l) + t • moments (update v i h) := by
  funext j
  fin_cases j <;> fin_cases i <;> norm_num [moments, Function.update] <;> ring

def vertices (l h : Grid) : Set Active :=
  moments '' {v : Grid | ∀ i, v i = l i ∨ v i = h i}

theorem convex_slots (l h : Grid) (S : Finset (Fin 8)) (v : Grid)
    (hv : ∀ i, l i ≤ v i ∧ v i ≤ h i)
    (he : ∀ i, i ∉ S → v i = l i ∨ v i = h i) :
    moments v ∈ convexHull ℝ (vertices l h) := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    apply subset_convexHull ℝ (vertices l h)
    exact ⟨v,fun i => he i (by simp), rfl⟩
  | @insert i S hi ih =>
    have hlo := (hv i).1
    have hhi := (hv i).2
    have endpoint (a : ℝ) (ha : a = l i ∨ a = h i) :
        moments (update v i a) ∈ convexHull ℝ (vertices l h) := by
      apply ih
      · intro k
        by_cases e : k = i
        · subst k
          rw [update_self]
          rcases ha with rfl|rfl <;> constructor <;> linarith
        · rw [update_of_ne e]
          exact hv k
      · intro k hk
        by_cases e : k = i
        · subst k
          rw [update_self]
          exact ha
        · rw [update_of_ne e]
          exact he k (by simp [e,hk])
    rcases (hlo.trans hhi).eq_or_lt with eq|lt
    · have e : update v i (l i) = v := by
        rw [show l i = v i by linarith]
        simp
      simpa only [e] using endpoint (l i) (Or.inl rfl)
    let t := (v i-l i)/(h i-l i)
    have hp : 0 < h i-l i := sub_pos.mpr lt
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hp.le
    have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hx : (1-t)*l i + t*h i = v i := by
      dsimp [t]
      field_simp
      ring
    have mem := (convex_convexHull ℝ (vertices l h))
      (endpoint (l i) (Or.inl rfl)) (endpoint (h i) (Or.inr rfl))
      (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    rw [← interpolate,hx] at mem
    simpa using mem

theorem in_box (l h v : Grid) (hv : ∀ i, l i ≤ v i ∧ v i ≤ h i) :
    moments v ∈ convexHull ℝ (vertices l h) :=
  convex_slots l h univ v hv (by simp)

/-- Scaling either clock and applying independent affine maps to p and q. -/
def move (α β a b d e : ℝ) (v : Grid) : Grid :=
  ![α*v 0,α*v 1,β*v 2,β*v 3,a+b*v 4,a+b*v 5,d+e*v 6,d+e*v 7]

def push (α β a b d e : ℝ) (m : Active) : Active :=
  ![m 0,α^2*m 1,α*β*m 2,β^2*m 3,a*m 0+b*m 4,d*m 0+e*m 5,
    a^2*m 0+2*a*b*m 4+b^2*m 6,a*d*m 0+b*d*m 4+a*e*m 5+b*e*m 7,
    d^2*m 0+2*d*e*m 5+e^2*m 8]

theorem push_moments (α β a b d e : ℝ) (v : Grid) :
    push α β a b d e (moments v) = moments (move α β a b d e v) := by
  funext j
  fin_cases j <;> norm_num [push,moments,move] <;> ring

theorem target_hull (α β a b d e : ℝ) (v l h : Grid)
    (hm : ∀ i, l i ≤ move α β a b d e v i ∧ move α β a b d e v i ≤ h i) :
    push α β a b d e (moments v) ∈ convexHull ℝ (vertices l h) := by
  rw [push_moments]
  exact in_box l h _ hm

end
end FiniteMemory
