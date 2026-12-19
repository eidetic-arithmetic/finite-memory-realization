import Mathlib

/-! Dyadic clocks and the nonnegative rank obstruction. -/

namespace FiniteMemory
open Finset
noncomputable section

def tick (i : ℕ) : ℝ := (1/2:ℝ)^i

def Dyadic (x : ℝ) : Prop := x = 0 ∨ ∃ i, x = tick i

def clock (c x y : ℝ) : ℝ := (x-y)*(x-c*y)

theorem tick_pos (i : ℕ) : 0 < tick i := by
  unfold tick
  positivity

theorem tick_succ (i : ℕ) : tick (i+1) = tick i / 2 := by
  unfold tick
  rw [pow_succ]
  ring

theorem tick_decreases : StrictAnti tick :=
  pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)

theorem tick_le_half {i j : ℕ} (h : i < j) : tick j ≤ tick i / 2 := by
  rw [← tick_succ]
  exact tick_decreases.antitone h

theorem dyadic_step {x y : ℝ} (hx : Dyadic x) (hy : Dyadic y) :
    y ≤ x ∨ x ≤ y/2 := by
  rcases hx with rfl | ⟨i,rfl⟩ <;> rcases hy with rfl | ⟨j,rfl⟩
  · exact Or.inl le_rfl
  · exact Or.inr (by linarith [tick_pos j])
  · exact Or.inl (tick_pos i).le
  · rcases le_or_gt i j with h|h
    · exact Or.inl (tick_decreases.antitone h)
    · exact Or.inr (tick_le_half h)

theorem clock_nonneg {c x y : ℝ} (hc : 1/2 ≤ c) (h1 : c ≤ 1)
    (hx : Dyadic x) (hy : Dyadic y) : 0 ≤ clock c x y := by
  have yn : 0 ≤ y := by
    rcases hy with rfl | ⟨j,rfl⟩
    · exact le_rfl
    · exact (tick_pos j).le
  unfold clock
  rcases dyadic_step hx hy with h|h
  · exact mul_nonneg (by linarith) (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)

theorem forbidden_interval {s : ℝ} (i : ℕ)
    (h : tick (i+1) < s) (h' : s < tick i) : clock (1/2) s (tick i) < 0 := by
  rw [tick_succ] at h
  exact mul_neg_of_neg_of_pos (sub_neg.mpr h') (by linarith)

def panel {n : ℕ} (c : ℝ) (i j : Fin n) : ℝ := clock c (tick i.val) (tick j.val)

theorem panel_nonneg {c : ℝ} (hc : 1/2 ≤ c) (h1 : c ≤ 1) {n : ℕ} (i j : Fin n) :
    0 ≤ panel c i j :=
  clock_nonneg hc h1 (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_,rfl⟩)

theorem square_zero_iff {n : ℕ} (i j : Fin n) : panel 1 i j = 0 ↔ i = j := by
  simp only [panel,clock,one_mul,mul_eq_zero,or_self,sub_eq_zero]
  exact ⟨fun e => Fin.ext (tick_decreases.injective e), fun e => by rw [e]⟩

/-- A nonnegative factorization with a fixed number of coordinates. -/
def ClassicalFactor {n : ℕ} (F : Fin n → Fin n → ℝ) (r : ℕ) : Prop :=
  ∃ A B : Fin n → Fin r → ℝ,
    (∀ i k, 0 ≤ A i k) ∧ (∀ j k, 0 ≤ B j k) ∧
    ∀ i j, F i j = ∑ k, A i k * B j k

theorem support_bound {n r : ℕ} {F : Fin n → Fin n → ℝ}
    (hz : ∀ i j, F i j = 0 ↔ i = j) (hf : ClassicalFactor F r) : n ≤ 2^r := by
  classical
  obtain ⟨A,B,ha,hb,h⟩ := hf
  let S := fun i => univ.filter (fun k => 0 < A i k)
  have inj : Function.Injective S := by
    intro i j eq
    apply (hz i j).mp
    rw [h]
    have hj := (hz j j).mpr rfl
    rw [h, sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (ha j k) (hb j k))] at hj
    apply sum_eq_zero
    intro k hk
    by_cases hp : 0 < A i k
    · have hm : k ∈ S i := mem_filter.mpr ⟨hk,hp⟩
      rw [eq] at hm
      have hpk : 0 < A j k := (mem_filter.mp hm).2
      rw [(mul_eq_zero.mp (hj k hk)).resolve_left hpk.ne',mul_zero]
    · rw [le_antisymm (le_of_not_gt hp) (ha i k), zero_mul]
  simpa using Fintype.card_le_of_injective S inj

theorem classical_obstruction {n r : ℕ} (hf : ClassicalFactor (panel (n:=n) 1) r) :
    n ≤ 2^r := support_bound square_zero_iff hf

end
end FiniteMemory
