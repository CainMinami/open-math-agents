import OMAStatements.S_mo_283197_c2

namespace Counterexample
open OMA.S_mo_283197_c2

def full : SimpleGraph (Fin 6) where
  Adj i j := (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val)
  symm := by constructor; intro i j h; exact Or.symm h
  loopless := by constructor; intro i; omega

def reduced : SimpleGraph (Fin 6) where
  Adj i j := full.Adj i j ∧ ¬ (i = 2 ∧ j = 5 ∨ i = 5 ∧ j = 2)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by have := h.2; tauto⟩
  loopless := by constructor; intro i h; exact full.loopless.irrefl i h.1

noncomputable def directions : Fin 6 → Fin 4 → ℝ :=
  ![![1,0,0,0], ![4/5,3/5,0,0], ![3/5,4/5,0,0],
    ![0,0,1,0], ![0,0,4/5,3/5], ![0,0,3/5,4/5]]

set_option maxHeartbeats 1500000 in
lemma realize : Representable 4 full := by
  refine ⟨directions, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [directions, dotProduct, Fin.sum_univ_succ]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [full, directions, dotProduct, Fin.sum_univ_succ] at *

lemma pair_zero {x y a : ℝ} (ha : |a| ≠ 1)
    (hx : x + y * a = 0) (hy : x * a + y = 0) : x = 0 ∧ y = 0 := by
  have hn : 1 - a * a ≠ 0 := by
    intro he
    have hp : (a - 1) * (a + 1) = 0 := by linarith
    apply ha
    rcases mul_eq_zero.mp hp with h | h
    · rw [show a = 1 by linarith, abs_one]
    · rw [show a = -1 by linarith, abs_neg, abs_one]
  have hz : y * (1 - a * a) = 0 := by linear_combination hy - a * hx
  have h := (mul_eq_zero.mp hz).resolve_right hn
  exact ⟨by simpa [h] using hx, h⟩

/- Testing a dependence against vertex 5 eliminates coefficient 2.
The two pairs (0,1) and (3,4) span perpendicular planes. -/
lemma impossible : ¬ Representable 4 reduced := by
  rintro ⟨v, unit, faithful⟩
  have edge (i j : Fin 6) (h : reduced.Adj i j) :
      dotProduct (v i) (v j) = 0 := (faithful i j h.ne).2.mp h
  have missing : dotProduct (v 2) (v 5) ≠ 0 := by
    intro h
    have hh := (faithful 2 5 (by decide)).2.mpr h
    exact hh.2 (Or.inl ⟨rfl, rfl⟩)
  have e05 := edge 0 5 (by unfold reduced full; decide)
  have e15 := edge 1 5 (by unfold reduced full; decide)
  have e03 := edge 0 3 (by unfold reduced full; decide)
  have e04 := edge 0 4 (by unfold reduced full; decide)
  have e13 := edge 1 3 (by unfold reduced full; decide)
  have e14 := edge 1 4 (by unfold reduced full; decide)
  have lin : LinearIndependent ℝ (![v 0, v 1, v 2, v 3, v 4] : Fin 5 → Fin 4 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have test (j : Fin 6) := congrArg (fun w : Fin 4 → ℝ => dotProduct w (v j)) hc
    simp [smul_dotProduct, Fin.sum_univ_succ, add_dotProduct] at test
    have t := test 5
    -- First eliminate the two right-hand coefficients using the right plane.
    have t3 := test 3
    have t4 := test 4
    have e23 := edge 2 3 (by unfold reduced full; decide)
    have e24 := edge 2 4 (by unfold reduced full; decide)
    simp [unit, e03, e04, e13, e14, e23, e24, dotProduct_comm (v 4) (v 3)] at t3 t4
    obtain ⟨h3, h4⟩ := pair_zero (faithful 3 4 (by decide)).1 t3 t4
    simp [h3, h4, e05, e15, missing] at t
    have t0 := test 0
    have t1 := test 1
    simp [unit, t, h3, h4, dotProduct_comm (v 1) (v 0)] at t0 t1
    obtain ⟨h0, h1⟩ := pair_zero (faithful 0 1 (by decide)).1 t0 t1
    intro i
    fin_cases i <;> simp [h0, h1, t, h3, h4]
  have bound := lin.fintype_card_le_finrank
  simp at bound

end Counterexample

open Counterexample in
theorem OMA.solution : type_of% @OMA.S_mo_283197_c2.main := by
  intro _ec
  exact ⟨6, 4, full, reduced, fun _ _ h => h.1, realize, impossible⟩

