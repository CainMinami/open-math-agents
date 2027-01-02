import OMAStatements.S_mo_509066_c2
import Mathlib.Init

open OMA.S_mo_509066_c2

private theorem exchange_twice {n : Nat} (e : Pair n) (i : Fin n) :
    exchange e (exchange e i) = i := by
  unfold exchange
  split <;> split <;> grind

private theorem cut_twice {n : Nat} (f : MapN n) (e : Pair n) :
    cut (cut f e) e = f := by
  funext i
  unfold cut
  rw [exchange_twice]

private theorem perm_cut {n : Nat} {f : MapN n} (hf : Perm f) (e : Pair n) :
    Perm (cut f e) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun i => exchange e (g i), fun i => ?_⟩
  simp only [cut, (hg _).1, exchange_twice, (hg _).2, and_self]

open Classical in
private noncomputable def move {n : Nat} (pick : MapN n → Pair n) : State n → State n
  | (f, none) => (cut f (pick f), some (pick f, false))
  | (f, some (e, false)) =>
    if Long (cut f e) ∧ pick (cut f e) = e then (cut f e, none)
    else (f, some (e, false))
  | (f, some (e, true)) => (f, some (e, true))

theorem OMA.solution : type_of% @OMA.S_mo_509066_c2.main := by
  intro n _ pick hd
  refine ⟨?_, move pick, ?_, ?_⟩
  · intro f es
    induction es with
    | nil => simp [fiber, sign]
    | cons e es ih => simp [fiber, sign, ih]
  · rintro ⟨f, mark⟩ ⟨hf, hl⟩
    change Perm f at hf
    rcases mark with _ | ⟨e, b⟩
    · have h : Long f := hl rfl
      exact ⟨⟨perm_cut hf _, by simp [move]⟩, by simp [move, cut_twice, h], by intro; rfl⟩
    · cases b with
      | true => exact ⟨⟨hf, hl⟩, rfl, fun h => False.elim (h rfl)⟩
      | false =>
        by_cases h : Long (cut f e) ∧ pick (cut f e) = e
        · rw [move, if_pos h]
          exact ⟨⟨perm_cut hf e, fun _ => h.1⟩, by simp [move, h.2, cut_twice], by intro; rfl⟩
        · rw [move, if_neg h]
          exact ⟨⟨hf, hl⟩, by simp [move, h], fun h' => False.elim (h' rfl)⟩
  · intro f hf _
    refine ⟨rfl, ?_⟩
    intro heq
    obtain ⟨g, hg⟩ := hf
    have h := congrArg g (congrFun heq (pick f).1)
    simp only [cut, exchange, if_true, (hg _).1] at h
    exact hd f h.symm
