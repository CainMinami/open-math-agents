import OMAStatements.S_oeis_a186783_c2
import Mathlib.Data.Fin.Basic

open OMA.S_oeis_a186783_c2


private def sortingWord (s : State) : List (Fin 3) :=
  match 64 * s.1.val + 16 * s.2.1.val + 4 * s.2.2.1.val + s.2.2.2.val with
  | 30 => [1, 0, 2, 0, 1]
  | 39 => [1, 0, 2]
  | 45 => [2, 0]
  | 54 => [0, 1]
  | 57 => [0, 2, 0, 1, 0]
  | 75 => [0]
  | 78 => [1, 0, 2, 0, 1, 0]
  | 99 => [1, 0, 2, 0]
  | 108 => [2]
  | 114 => [0, 1, 0]
  | 120 => [0, 2, 0, 1]
  | 135 => [2, 0, 1, 1]
  | 141 => [0, 2, 0]
  | 147 => [2, 0, 1, 1, 0]
  | 156 => [0, 2]
  | 177 => [1, 1]
  | 180 => [1, 1, 0]
  | 198 => [1]
  | 201 => [2, 0, 1, 0]
  | 210 => [1, 0]
  | 216 => [2, 0, 1]
  | 225 => [0, 1, 1]
  | 228 => [0, 1, 1, 0]
  | _ => []

private def distance (s : State) : Nat := (sortingWord s).length

private theorem sortingCertificate :
    ∀ a b c d : I, valid (a,b,c,d) →
      run (sortingWord (a,b,c,d)) (a,b,c,d) = goal ∧
      distance (a,b,c,d) ≤ 6 ∧
      (distance (a,b,c,d) = 6 ↔ (a,b,c,d) = far) := by
  decide

private theorem edgeCertificate :
    ∀ (i : Fin 3) (a b c d : I),
      distance (a,b,c,d) ≤ distance (move i (a,b,c,d)) + 1 := by
  decide

private theorem distance_le_length (v : List (Fin 3)) (s : State)
    (h : run v s = goal) : distance s ≤ v.length := by
  induction v generalizing s with
  | nil =>
    change s = goal at h
    subst s
    decide
  | cons i v ih =>
    rcases s with ⟨a,b,c,d⟩
    exact Nat.le_trans (edgeCertificate i a b c d)
      (Nat.succ_le_succ (ih _ h))

theorem OMA.solution : type_of% @OMA.S_oeis_a186783_c2.main := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,c,d⟩ hs
  obtain ⟨hSort,hBound,hFar⟩ := sortingCertificate a b c d hs
  exact ⟨sortingWord (a,b,c,d), hSort, hBound, fun v hv => distance_le_length v _ hv, hFar⟩

