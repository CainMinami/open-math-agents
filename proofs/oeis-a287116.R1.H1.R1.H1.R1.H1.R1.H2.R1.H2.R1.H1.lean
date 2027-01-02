import OMAReductions.R_oeis_a287116_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: the contributors of the A287116 reductions for the two shift tests.
-- Source: https://oeis.org/A287116
-- The earlier 17 mod 32 case also uses a table of linear shifts.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0550baddd4d56458489321b230bf151f360c596f/proofs/oeis-a287116.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
A periodic obstruction for the 0 mod 32 case.
For each nonsquare r in this class in (600,1200], one of 10 tests works
at every r + 422499 * t. We need only shifts with a or a*k at most 3
and divisors at most 59. The tags (a,0,q) use the linear shift.
-/

private def tests : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 3), (1, 0, 7), (1, 0, 11), (1, 0, 31), (1, 0, 59),
   (2, 0, 7), (2, 0, 31), (3, 0, 11), (1, 1, 7), (3, 1, 59)]

private def hit (r : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (a, k, q) := w
  decide (q ∣ 422499 ∧ q ≤ 59 ∧ 0 < a ∧
    ((a ≤ 3 ∧ q ∣ r + a ∧ 4 * a ∣ q + 1) ∨
     (0 < k ∧ a * k ≤ 3 ∧ q ∣ r + 4 * a * a * k ∧ 4 * a * k ∣ q + 1)))

private theorem cover : ∀ i : Fin 19,
    let r := 608 + 32 * i.val
    r = 32 * 32 ∨ tests.any (hit r) = true := by
  decide +kernel

private theorem sift (r t : ℕ) (lo : 600 < r) (hi : r ≤ 1200) (res : r % 32 = 0)
    (lin : ∀ a q : ℕ, 0 < a → a ≤ 3 → q ≤ 59 → q ∣ r + 422499 * t + a →
      ¬ 4 * a ∣ q + 1)
    (quad : ∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 3 → q ≤ 59 →
      q ∣ r + 422499 * t + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) : IsSquare r := by
  have h := cover ⟨(r - 608) / 32, by omega⟩
  dsimp only at h
  rw [show 608 + 32 * ((r - 608) / 32) = r by omega] at h
  rcases h with hs | h
  · exact ⟨32, hs⟩
  obtain ⟨⟨a, k, q⟩, _, yes⟩ := List.any_eq_true.mp h
  simp only [hit, decide_eq_true_eq] at yes
  obtain ⟨hp, hq, ha, good⟩ := yes
  have lift (d : ℕ) (hd : q ∣ r + d) : q ∣ r + 422499 * t + d := by
    rw [add_right_comm]
    exact dvd_add hd (dvd_mul_of_dvd_left hp _)
  rcases good with ⟨le, div, bad⟩ | ⟨hk, le, div, bad⟩
  · exact (lin a q ha le hq (lift _ div) bad).elim
  · exact (quad a k q ha hk le hq (lift _ div) bad).elim

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi res nonsquare _ lin quad
  apply False.elim
  apply nonsquare
  apply sift n 0 lo hi res
  · intro a q ha le _ hd
    exact lin a q ha (by omega) (by simpa using hd)
  · intro a k q ha hk le _ hd
    exact quad a k q ha hk (by omega) (by simpa using hd)
