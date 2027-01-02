import OMAStatements.S_mo_132350_c2

open OMA.S_mo_132350_c2

namespace OMA.P_mo_132350_c2

private lemma bound_hit (d : ℕ) : Bound d hit := by
  classical
  intro n a s hs hd
  have hinj : Function.Injective (fun i : Fin n => fun k : Fin d => decide (a.c k ≤ (s i).c k)) := by
    intro i j hij
    by_contra hne
    apply hd i j hne
    intro k
    have hk : decide (a.c k ≤ (s i).c k) = decide (a.c k ≤ (s j).c k) := congrFun hij k
    rw [decide_eq_decide] at hk
    have hri := (hs i).1
    have hrj := (hs j).1
    have hxi := abs_lt.mp ((hs i).2 k)
    have hxj := abs_lt.mp ((hs j).2 k)
    rw [abs_lt]
    rcases le_or_gt (a.c k) ((s i).c k) with h1 | h1
    · have h2 : a.c k ≤ (s j).c k := hk.mp h1
      constructor <;> linarith
    · have h2 : (s j).c k < a.c k := lt_of_not_ge fun h => not_le_of_gt h1 (hk.mpr h)
      constructor <;> linarith
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

private lemma bound_touch_zero : Bound 0 touch := by
  intro n a s _ hd
  by_contra hlt
  simp only [pow_zero, not_le] at hlt
  exact hd ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun k => k.elim0)

private lemma fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private lemma not_bound_touch (d : ℕ) (hd : 1 ≤ d) : ¬ Bound d touch := by
  intro hB
  let e : Fin (3 ^ d) ≃ (Fin d → Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let coord (x : Fin 3) : ℝ := ((x.val : ℝ) - 1) * 2
  let a : Cube d := ⟨fun _ => 0, 1, one_pos⟩
  let s : Fin (3 ^ d) → Cube d := fun i => ⟨fun k => coord (e i k), 1, one_pos⟩
  have hle := hB (3 ^ d) a s ?_ ?_
  · have hlt : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  · intro i
    refine ⟨le_rfl, fun k => ?_⟩
    simp only [a, s, coord, zero_sub, abs_neg]
    rcases fin3_cases (e i k) with h | h | h <;> simp [h] <;> norm_num
  · intro i j hij hhit
    apply hij
    apply e.injective
    funext k
    have hk := hhit k
    simp only [s, coord] at hk
    rcases fin3_cases (e i k) with h1 | h1 | h1 <;>
      rcases fin3_cases (e j k) with h2 | h2 | h2 <;>
      simp [h1, h2] at hk ⊢ <;> norm_num at hk

end OMA.P_mo_132350_c2

open OMA.P_mo_132350_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132350_c2.main := by
  refine ⟨bound_hit, fun d => ⟨?_, ?_⟩⟩
  · intro hB
    by_contra hne
    exact not_bound_touch d (by omega) hB
  · rintro rfl
    exact bound_touch_zero
