import OMAStatements.S_mo_302098_c2

open OMA.S_mo_302098_c2
open scoped Classical

namespace Counting
variable {n : ℕ}

def summaryOf (w : List (Fin n)) : State n :=
  (w.toFinset, fun i j => ((reduced w i j).head?, (reduced w i j).length))

lemma extend (w : List (Fin n)) (x : Fin n) :
    summaryOf (x :: w) = step x (summaryOf w) := by
  apply Prod.ext
  · simp [summaryOf, step]
  funext i j
  by_cases h : x = i ∨ x = j
  · simp [summaryOf, step, reduced, h, collapse]
    split <;> simp_all
  · simp [summaryOf, step, reduced, h]

def good (c : ℕ) (w : List (Fin n)) : Prop :=
  (∀ x : Fin n, x ∈ w) ∧ complexity w ≤ c

lemma terminal (c : ℕ) (w : List (Fin n)) :
    countDP c 0 (summaryOf w) = if good c w then 1 else 0 := by
  rw [countDP]
  apply if_congr _ rfl rfl
  simp [summaryOf, good, Finset.eq_univ_iff_forall, complexity, Finset.sup_le_iff,
    Prod.forall]

lemma recurrence (c m : ℕ) (w : List (Fin n)) :
    countDP c m (summaryOf w) =
      ∑ f : Fin m → Fin n, if good c (List.ofFn f ++ w) then 1 else 0 := by
  induction m generalizing w with
  | zero => simp [terminal]
  | succ m ih =>
    rw [countDP]
    simp_rw [← extend, ih]
    symm
    let g := fun p : Fin n × (Fin m → Fin n) =>
      if good c (List.ofFn p.2 ++ p.1 :: w) then 1 else (0 : ℕ)
    refine (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m+1) => Fin n)).symm
      _ g ?_).trans (Fintype.sum_prod_type g)
    intro f
    change (if good c (List.ofFn f ++ w) then 1 else 0) =
      if good c (List.ofFn (fun i : Fin m => f i.castSucc) ++ f (Fin.last m) :: w)
      then 1 else 0
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc, List.singleton_append]

end Counting

theorem OMA.solution : type_of% @OMA.S_mo_302098_c2.main := by
  intro n k c
  have h : initial n = Counting.summaryOf ([] : List (Fin n)) := by
    simp [initial, Counting.summaryOf, reduced, collapse]
  rw [h, Counting.recurrence]
  let P := fun f : Fin (n+k) → Fin n =>
    Function.Surjective f ∧ complexity (List.ofFn f) ≤ c
  calc
    _ = ∑ f : Fin (n+k) → Fin n, if P f then 1 else (0 : ℕ) := by
      dsimp only [P]
      rw [Finset.sum_boole, Nat.cast_id]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      apply if_congr _ rfl rfl
      simp [P, Counting.good, List.mem_ofFn, Function.Surjective]
