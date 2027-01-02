import OMAStatements.S_oeis_a107878_c2
open Polynomial Finset OMA.S_oeis_a107878_c2

private noncomputable def b (e n : ℕ) : ℤ := ((1 - X : ℤ[X]) ^ e).coeff n

private lemma unitCoeff (m : ℕ) : ((1 - X : ℤ[X]) ^ m).coeff 0 = 1 := by
  change constantCoeff ((1 - X : ℤ[X]) ^ m) = 1
  rw [map_pow, map_sub, map_one]
  simp [coeff_X]

private lemma stepB (e n : ℕ) : b (e+1) (n+1) = b e (n+1) - b e n := by
  simp [b, pow_succ, mul_sub]

private lemma telescope (u r n : ℕ) :
    b (r+u) (n+1) + (∑ j ∈ range u, b (r+u-(j+1)) n) = b r (n+1) := by
  induction u generalizing r with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, ← add_assoc, show r + (u+1) = (r+1)+u by omega,
        ih (r+1), show r+1+u-(u+1) = r by omega, stepB]
    ring

private lemma expansion (n u d : ℕ) (E : ℕ → ℕ) (hu : u ≤ E 0)
    (h : ∀ k, E (k+1) = E k + (d+k)) :
    (∑ k ∈ range (n+1), (nested k u d : ℤ) * b (E k) (n-k)) =
      b (E 0-u) n := by
  induction n generalizing u d E with
  | zero => simp [nested, b, unitCoeff]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [nested, Nat.cast_sum, sum_mul, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero, Nat.cast_one, one_mul]
    rw [sum_comm, add_comm]
    have hs : ∀ j ∈ range u, (∑ k ∈ range (n+1),
        (nested k (j+1+d) (d+1) : ℤ) * b (E (k+1)) (n-k)) =
        b (E 0-(j+1)) n := by
      intro j hj
      have hj' := mem_range.mp hj
      have he : E 1 = E 0 + d := by simpa using h 0
      have t := ih (j+1+d) (d+1) (fun k => E (k+1)) (by dsimp; omega)
        (by intro k; rw [h (k+1)]; congr 1; omega)
      exact t.trans (by dsimp; rw [show E 1 - (j+1+d) = E 0-(j+1) by omega])
    rw [sum_congr rfl hs]
    simpa only [Nat.sub_add_cancel hu] using telescope u (E 0-u) n

private lemma valid : satisfiesGF (fun n => nested n 1 2) := by
  intro n
  have t := expansion n 1 2 (fun k => (k+1)*(k+2)/2) (by decide)
    (by
      intro k
      rw [show (k+1+1)*(k+1+2) = (k+1)*(k+2) + 2*(2+k) by ring]
      omega)
  simpa [b] using t

theorem OMA.solution : type_of% @OMA.S_oeis_a107878_c2.main := by
  intro a
  constructor
  · intro ha n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := (ha n).trans (valid n).symm
      rw [sum_range_succ, sum_range_succ] at t
      have eq := sum_congr (s₁ := range n) rfl
        (fun k hk => congrArg (fun x : ℕ => (x : ℤ) *
          b ((k+1)*(k+2)/2) (n-k)) (ih k (mem_range.mp hk)))
      unfold b at eq
      rw [eq] at t
      have e := add_left_cancel t
      simpa [unitCoeff] using e
  · intro h
    rw [show a = fun n => nested n 1 2 from funext h]
    exact valid
