import OMAStatements.S_oeis_a373034_c2
import Mathlib.Tactic

open OMA.S_oeis_a373034_c2

private theorem cube_dist_bound (n : Nat) (x y : Cube n) :
    OMA.S_oeis_a373034_c2.dist n x y ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Cube n × Bool at x y
    change OMA.S_oeis_a373034_c2.dist n x.1 y.1 + (if x.2 = y.2 then 0 else 1) ≤ n + 1
    have h := ih x.1 y.1
    split <;> omega

private theorem cube_dist_zero (n : Nat) (x y : Cube n) :
    OMA.S_oeis_a373034_c2.dist n x y = 0 ↔ x = y := by
  induction n with
  | zero =>
    change 0 = 0 ↔ x = y
    exact ⟨fun _ => Subsingleton.elim (α := Unit) x y, fun _ => rfl⟩
  | succ n ih =>
    change Cube n × Bool at x y
    rcases x with ⟨x, a⟩
    rcases y with ⟨y, b⟩
    change OMA.S_oeis_a373034_c2.dist n x y +
      (if a = b then 0 else 1) = 0 ↔
      ((x, a) : Cube n × Bool) = (y, b)
    by_cases h : a = b
    · subst a
      simp [ih, Prod.mk.injEq]
    · simp [h, Prod.mk.injEq]

private theorem cube_vertex_dist (n k : Nat) (hk : k ≤ n) :
    OMA.S_oeis_a373034_c2.dist n (vertex n 0) (vertex n k) = k := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => exact (cube_dist_zero _ _ _).2 rfl
    | succ k =>
      change OMA.S_oeis_a373034_c2.dist n (vertex n 0) (vertex n k) + 1 = k + 1
      rw [ih k (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a373034_c2.main := by
  intro n
  constructor
  · intro x y a b
    change OMA.S_oeis_a373034_c2.dist n x y + (if a = b then 0 else 1) = 1 ↔ _
    by_cases h : a = b
    · simp [h]
    · simp [h, cube_dist_zero]
  · intro C hC
    constructor
    · intro h k hk
      have hd := cube_vertex_dist n k hk
      have hsame : C (vertex n 0, false) (vertex n k, false) =
          row (n+1) C k := by
        unfold row
        apply hC
        rw [cube_vertex_dist (n+1) k (by omega)]
        simpa [OMA.S_oeis_a373034_c2.dist] using hd
      have hcross : C (vertex n 0, false) (vertex n k, true) =
          row (n+1) C (k+1) := by
        unfold row
        apply hC
        rw [cube_vertex_dist (n+1) (k+1) (by omega)]
        change OMA.S_oeis_a373034_c2.dist n (vertex n 0) (vertex n k) + 1 = k + 1
        rw [hd]
      simpa only [hsame, hcross] using h (vertex n 0) (vertex n k)
    · intro h x y
      let k := OMA.S_oeis_a373034_c2.dist n x y
      have hk : k ≤ n := cube_dist_bound n x y
      have hsame : C (x,false) (y,false) = row (n+1) C k := by
        unfold row
        apply hC
        rw [cube_vertex_dist (n+1) k (by omega)]
        simp [OMA.S_oeis_a373034_c2.dist, k]
      have hcross : C (x,false) (y,true) = row (n+1) C (k+1) := by
        unfold row
        apply hC
        rw [cube_vertex_dist (n+1) (k+1) (by omega)]
        simp [OMA.S_oeis_a373034_c2.dist, k]
      rw [hsame, hcross]
      exact h k hk
