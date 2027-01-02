import OMAStatements.S_oeis_a230140_c2
import Mathlib

/-!
# Reduction oeis-a230140-c2.R1

Split both claims at `n = 300`. `H1` is the pair of claims for `n ≤ 300` and is proved below as
`H1_holds` from explicit witness tables, checked by trial division in the kernel (every number
involved is below `54 * 54 = 2916`). `H2` is the open pair of claims for `n > 300`.
-/

namespace OMA.R_oeis_a230140_c2_R1

open OMA.S_oeis_a230140_c2

/-- Both claims for `n ≤ 300`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → n ≤ 300 → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)) ∧
    (∀ n : ℕ, 12 < n → n ≤ 300 → ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1))

/-- Both claims for `n > 300`. -/
def H2 : Prop :=
  (∀ n : ℕ, 300 < n → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)) ∧
    (∀ n : ℕ, 300 < n → ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1))

/-- A bounded trial-division certificate gives primality. -/
theorem pt {x : ℕ} (h : (decide (x < 2916) && decide (2 ≤ x) && (List.range 54).all fun d => decide (d ≤ 1) || decide (x < d * d) || decide (x % d ≠ 0)) = true) : Nat.Prime x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨hx, h2⟩, h⟩ := h
  by_contra hp
  have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hlt : x.minFac < 54 := by nlinarith
  rcases h x.minFac hlt with (e | e) | e
  · omega
  · nlinarith
  · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Every `2 < n ≤ 300` has witnesses passing the trial-division checks. -/
theorem table : ∀ n < 301, 2 < n → ∃ x y u v : ℕ,
    (0 < x ∧ x ≤ y ∧ y ≤ n - x - y ∧ x + y ≤ n ∧
      (decide ((6 * x - 1) < 2916) && decide (2 ≤ (6 * x - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * x - 1) < d * d) || decide ((6 * x - 1) % d ≠ 0)) = true ∧
      (decide ((6 * x - 1 + 2) < 2916) && decide (2 ≤ (6 * x - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * x - 1 + 2) < d * d) || decide ((6 * x - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * x - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * x - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * x - 1) - 5) < d * d) || decide ((2 * (6 * x - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * y - 1) < 2916) && decide (2 ≤ (6 * y - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * y - 1) < d * d) || decide ((6 * y - 1) % d ≠ 0)) = true ∧
      (decide ((6 * y - 1 + 2) < 2916) && decide (2 ≤ (6 * y - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * y - 1 + 2) < d * d) || decide ((6 * y - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * y - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * y - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * y - 1) - 5) < d * d) || decide ((2 * (6 * y - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * (n - x - y) - 1) < 2916) && decide (2 ≤ (6 * (n - x - y) - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - x - y) - 1) < d * d) || decide ((6 * (n - x - y) - 1) % d ≠ 0)) = true ∧
      (decide ((6 * (n - x - y) - 1 + 2) < 2916) && decide (2 ≤ (6 * (n - x - y) - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - x - y) - 1 + 2) < d * d) || decide ((6 * (n - x - y) - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * (n - x - y) - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * (n - x - y) - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * (n - x - y) - 1) - 5) < d * d) || decide ((2 * (6 * (n - x - y) - 1) - 5) % d ≠ 0)) = true ∧
      (12 < n → 0 < u ∧ u < v ∧ v < n - u - v ∧ u + v ≤ n ∧
      (decide ((6 * u - 1) < 2916) && decide (2 ≤ (6 * u - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * u - 1) < d * d) || decide ((6 * u - 1) % d ≠ 0)) = true ∧
      (decide ((6 * u - 1 + 2) < 2916) && decide (2 ≤ (6 * u - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * u - 1 + 2) < d * d) || decide ((6 * u - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * u - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * u - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * u - 1) - 5) < d * d) || decide ((2 * (6 * u - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * v - 1) < 2916) && decide (2 ≤ (6 * v - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * v - 1) < d * d) || decide ((6 * v - 1) % d ≠ 0)) = true ∧
      (decide ((6 * v - 1 + 2) < 2916) && decide (2 ≤ (6 * v - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * v - 1 + 2) < d * d) || decide ((6 * v - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * v - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * v - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * v - 1) - 5) < d * d) || decide ((2 * (6 * v - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * (n - u - v) - 1) < 2916) && decide (2 ≤ (6 * (n - u - v) - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - u - v) - 1) < d * d) || decide ((6 * (n - u - v) - 1) % d ≠ 0)) = true ∧
      (decide ((6 * (n - u - v) - 1 + 2) < 2916) && decide (2 ≤ (6 * (n - u - v) - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - u - v) - 1 + 2) < d * d) || decide ((6 * (n - u - v) - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * (n - u - v) - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * (n - u - v) - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * (n - u - v) - 1) - 5) < d * d) || decide ((2 * (6 * (n - u - v) - 1) - 5) % d ≠ 0)) = true)) := by
  intro n hn h
  exact ⟨_, _, _, _, (by decide +kernel : ∀ n < 301, 2 < n → (fun x y u v =>
    (0 < x ∧ x ≤ y ∧ y ≤ n - x - y ∧ x + y ≤ n ∧
      (decide ((6 * x - 1) < 2916) && decide (2 ≤ (6 * x - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * x - 1) < d * d) || decide ((6 * x - 1) % d ≠ 0)) = true ∧
      (decide ((6 * x - 1 + 2) < 2916) && decide (2 ≤ (6 * x - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * x - 1 + 2) < d * d) || decide ((6 * x - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * x - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * x - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * x - 1) - 5) < d * d) || decide ((2 * (6 * x - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * y - 1) < 2916) && decide (2 ≤ (6 * y - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * y - 1) < d * d) || decide ((6 * y - 1) % d ≠ 0)) = true ∧
      (decide ((6 * y - 1 + 2) < 2916) && decide (2 ≤ (6 * y - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * y - 1 + 2) < d * d) || decide ((6 * y - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * y - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * y - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * y - 1) - 5) < d * d) || decide ((2 * (6 * y - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * (n - x - y) - 1) < 2916) && decide (2 ≤ (6 * (n - x - y) - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - x - y) - 1) < d * d) || decide ((6 * (n - x - y) - 1) % d ≠ 0)) = true ∧
      (decide ((6 * (n - x - y) - 1 + 2) < 2916) && decide (2 ≤ (6 * (n - x - y) - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - x - y) - 1 + 2) < d * d) || decide ((6 * (n - x - y) - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * (n - x - y) - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * (n - x - y) - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * (n - x - y) - 1) - 5) < d * d) || decide ((2 * (6 * (n - x - y) - 1) - 5) % d ≠ 0)) = true ∧
      (12 < n → 0 < u ∧ u < v ∧ v < n - u - v ∧ u + v ≤ n ∧
      (decide ((6 * u - 1) < 2916) && decide (2 ≤ (6 * u - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * u - 1) < d * d) || decide ((6 * u - 1) % d ≠ 0)) = true ∧
      (decide ((6 * u - 1 + 2) < 2916) && decide (2 ≤ (6 * u - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * u - 1 + 2) < d * d) || decide ((6 * u - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * u - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * u - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * u - 1) - 5) < d * d) || decide ((2 * (6 * u - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * v - 1) < 2916) && decide (2 ≤ (6 * v - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * v - 1) < d * d) || decide ((6 * v - 1) % d ≠ 0)) = true ∧
      (decide ((6 * v - 1 + 2) < 2916) && decide (2 ≤ (6 * v - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * v - 1 + 2) < d * d) || decide ((6 * v - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * v - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * v - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * v - 1) - 5) < d * d) || decide ((2 * (6 * v - 1) - 5) % d ≠ 0)) = true ∧
      (decide ((6 * (n - u - v) - 1) < 2916) && decide (2 ≤ (6 * (n - u - v) - 1)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - u - v) - 1) < d * d) || decide ((6 * (n - u - v) - 1) % d ≠ 0)) = true ∧
      (decide ((6 * (n - u - v) - 1 + 2) < 2916) && decide (2 ≤ (6 * (n - u - v) - 1 + 2)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((6 * (n - u - v) - 1 + 2) < d * d) || decide ((6 * (n - u - v) - 1 + 2) % d ≠ 0)) = true ∧
      (decide ((2 * (6 * (n - u - v) - 1) - 5) < 2916) && decide (2 ≤ (2 * (6 * (n - u - v) - 1) - 5)) && (List.range 54).all fun d => decide (d ≤ 1) || decide ((2 * (6 * (n - u - v) - 1) - 5) < d * d) || decide ((2 * (6 * (n - u - v) - 1) - 5) % d ≠ 0)) = true)))
      ([0,0,0,1,1,1,2,1,2,3,2,1,2,3,1,5,1,2,3,2,5,1,2,3,2,5,2,3,1,5,10,2,10,5,10,1,12,3,3,5,5,12,2,3,10,5,12,1,2,3,10,17,12,3,12,5,10,17,12,17,10,1,12,17,17,17,3,17,2,23,10,23,12,23,3,25,23,17,23,23,25,23,2,23,23,25,23,2,25,23,30,25,12,30,23,1,30,3,30,33,23,25,17,23,33,25,30,30,23,33,25,17,30,33,38,30,12,23,33,25,30,17,23,38,30,1,2,33,38,25,25,12,38,23,30,25,12,33,33,1,30,47,38,33,25,1,47,3,38,5,3,47,33,1,10,3,52,33,25,12,30,17,38,25,12,10,47,23,30,25,23,47,25,1,30,3,52,33,3,38,33,2,38,33,12,33,2,12,33,17,38,47,17,38,47,23,52,25,23,47,25,1,2,3,52,5,3,1,2,3,10,5,12,10,5,12,72,17,12,47,17,12,47,23,52,25,23,52,25,23,30,25,25,33,47,25,30,23,38,33,30,38,2,33,72,38,2,47,38,5,47,72,52,47,47,52,12,47,52,52,25,47,52,25,25,23,52,25,30,25,30,1,72,3,2,72,38,3,72,72,10,72,72,3,10,47,72,17,2,47,52,17,52,23,52,25,52,23,12,25,100].getD n 0)
      ([0,0,0,1,1,2,2,3,3,3,3,5,5,5,3,5,5,5,5,5,5,10,10,10,10,10,12,12,10,12,10,12,10,5,12,17,12,17,12,17,12,12,17,17,17,17,17,23,23,23,17,17,17,25,17,25,23,17,23,17,25,30,25,23,17,23,30,25,33,23,30,23,30,25,33,25,23,30,25,23,25,25,33,30,23,30,30,38,30,33,30,33,33,30,33,47,33,47,30,33,30,38,38,33,33,33,38,30,38,38,38,47,30,33,38,38,52,47,38,47,38,52,47,38,47,52,52,47,38,52,33,47,47,38,52,38,52,52,33,38,38,47,52,38,47,72,47,72,38,72,47,52,47,52,72,52,52,52,33,47,30,72,52,38,52,52,47,72,38,72,47,52,47,72,72,72,52,72,72,38,47,72,72,47,72,52,47,72,52,72,52,72,72,52,47,72,72,72,72,52,72,100,100,100,52,100,100,103,103,103,100,103,100,100,72,100,72,100,103,72,100,72,72,100,72,100,100,72,100,103,100,103,100,100,52,103,103,107,100,103,103,100,103,103,72,100,107,100,103,107,100,72,100,103,100,100,107,103,103,100,100,107,103,103,47,107,107,107,103,107,103,135,100,135,135,100,103,137,103,100,135,72,103,137,137,103,107,135,143,107,103,137,103,135,107,135,107,137,143,137,100].getD n 0)
      ([0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,1,2,3,2,3,1,2,1,2,3,1,5,1,2,1,2,3,3,5,2,1,2,3,10,5,1,2,3,2,5,1,5,1,1,10,3,12,5,12,2,1,2,10,12,12,3,12,10,1,17,3,12,5,1,17,3,17,10,3,12,5,5,23,2,17,23,2,12,12,17,23,2,25,12,5,23,12,25,23,10,25,12,1,17,23,30,17,23,5,25,1,17,23,10,25,12,2,23,12,30,17,12,33,17,30,2,23,33,25,1,2,3,23,30,25,12,33,23,10,25,12,38,5,1,30,17,23,33,25,12,5,23,1,25,3,1,33,1,30,3,23,33,25,12,5,23,38,25,12,10,25,12,30,17,23,47,25,1,2,3,1,5,3,25,33,2,10,33,12,33,2,12,33,17,38,12,17,38,12,23,17,25,23,47,25,12,30,30,1,33,3,25,5,2,38,1,2,10,5,12,1,10,3,47,17,12,47,33,52,38,23,52,25,12,23,52,25,30,47,25,33,30,3,1,30,38,2,33,2,38,2,5,38,5,47,1,10,3,47,52,12,47,23,52,25,23,52,25,25,23,23,25,30,25,30,33,30,38,2,72,38,5,38,72,38,1,72,3,12,47,1,52,10,47,52,47,52,47,52,23,52,25,52,5,1].getD n 0)
      ([0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,3,5,5,5,5,5,3,3,10,10,10,2,10,10,10,12,12,12,5,12,10,12,12,12,12,12,17,17,17,17,17,12,17,17,23,17,23,17,23,17,23,25,25,23,17,23,25,17,23,30,23,30,25,30,30,23,30,25,30,33,30,33,25,25,30,30,25,33,33,25,30,30,38,30,30,38,30,33,30,33,38,33,38,25,30,30,33,38,33,47,33,33,38,38,47,38,47,38,38,30,38,47,33,38,30,38,47,47,38,47,52,52,52,33,47,33,47,47,38,52,38,52,47,33,38,38,52,47,38,47,33,38,52,47,52,47,47,47,52,52,52,33,52,33,47,52,38,52,38,52,52,38,52,38,52,47,52,47,72,72,72,72,72,72,47,47,72,72,47,72,52,47,72,52,72,52,72,72,52,47,72,72,72,72,52,72,52,72,38,100,72,100,47,100,100,72,103,103,100,72,100,72,100,72,72,100,72,72,47,72,52,100,72,100,25,100,72,100,100,52,103,100,100,100,103,103,100,103,103,107,100,107,107,103,107,100,107,107,107,100,100,107,103,100,100,100,103,103,103,47,107,100,107,103,107,103,103,107,100,135,100,103,135,103,100,107,137,103,137,135,103,72,100,135,107,103,107,103,103,107,135,107,135,103,52,107].getD n 0)) n hn h⟩

theorem H1_holds : H1 := by
  constructor
  · intro n hn hN
    obtain ⟨x, y, u, v, h1, h2, h3, h4, a1, a2, a3, b1, b2, b3, c1, c2, c3, -⟩ :=
      table n (by omega) hn
    exact ⟨x, y, n - x - y, h1, h2, h3, by omega, (⟨pt a1, pt a2, pt a3⟩ : _ ∧ _ ∧ _), (⟨pt b1, pt b2, pt b3⟩ : _ ∧ _ ∧ _),
      (⟨pt c1, pt c2, pt c3⟩ : _ ∧ _ ∧ _)⟩
  · intro n hn hN
    obtain ⟨x, y, u, v, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := table n (by omega) (by omega)
    obtain ⟨h1, h2, h3, h4, a1, a2, a3, b1, b2, b3, c1, c2, c3⟩ := h hn
    exact ⟨u, v, n - u - v, h1, h2, h3, by omega, (⟨pt a1, pt a2, pt a3⟩ : _ ∧ _ ∧ _), (⟨pt b1, pt b2, pt b3⟩ : _ ∧ _ ∧ _),
      (⟨pt c1, pt c2, pt c3⟩ : _ ∧ _ ∧ _)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230140_c2.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases h : n ≤ 300
    · exact h1.1 n hn h
    · exact h2.1 n (by omega)
  · by_cases h : n ≤ 300
    · exact h1.2 n hn h
    · exact h2.2 n (by omega)

end OMA.R_oeis_a230140_c2_R1
