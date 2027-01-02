import OMAStatements.S_oeis_a006479_c2

open OMA.S_oeis_a006479_c2

private def searchSquares (l : List ℤ) := (l.map (fun x => x ^ 2)).sum

private theorem shift (l : List ℤ) :
    (l.map (· + 1)).sum = l.sum + (l.length : ℤ) ∧
    searchSquares (l.map (· + 1)) = searchSquares l + 2 * l.sum + (l.length : ℤ) := by
  induction l with
  | nil => simp [searchSquares]
  | cons x l ih =>
    unfold searchSquares at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih.1, ih.2]
    constructor <;> ring

private def moments (n : ℕ) : Prop :=
  ((costs n).length : ℤ) = Nat.fib n - (1 : ℤ) ∧
  (costs n).sum = u (n + 1) + 1 - Nat.fib (n + 2) ∧
  searchSquares (costs n) = -3 - 2 * u (n + 2) - 3 * u (n + 1)
    + 2 * v n + (Nat.fib (n + 5) : ℤ)

private theorem step (n : ℕ) (h : moments (n+1)) (k : moments (n+2)) :
    moments (n+3) := by
  unfold moments at *
  have append (l r : List ℤ) : searchSquares (l ++ 1 :: r) = searchSquares l + (1 + searchSquares r) := by
    simp [searchSquares]
  rw [costs]
  simp only [List.length_append, List.length_cons, List.length_map, Nat.cast_add,
    Nat.cast_one, List.sum_append, List.sum_cons, append, (shift _).1, (shift _).2,
    h.1, h.2.1, h.2.2, k.1, k.2.1, k.2.2]
  simp only [v, u, Nat.fib_add_two, Nat.cast_add]
  constructor
  · ring
  constructor <;> ring

private theorem both (n : ℕ) : moments (n+1) ∧ moments (n+2) := by
  induction n with
  | zero => norm_num [moments, costs, searchSquares, u, v, Nat.fib]
  | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a006479_c2.main := by
  intro n
  cases n with
  | zero => norm_num [a, costs, u, v, Nat.fib]
  | succ n => exact (both n).1.2.2
