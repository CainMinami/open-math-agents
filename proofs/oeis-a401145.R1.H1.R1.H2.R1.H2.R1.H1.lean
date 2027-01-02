import OMAReductions.R_oeis_a401145_R1_H1_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A401145 (Akash Suresh)
-- Credit: @Jakeybakeypants (statement, PR #14046), @jarrettbranch and
-- @josephabickel (parent reductions), @walterreade (interval splits).
-- For n = 307 + 4*i choose the smaller summand from row i.
private def smallPart (i : ℕ) : ℕ :=
  ([1,2,2,2,3,1,1,6,1,4,6,1,1,3,5,
    1,2,13,1,3,1,7,2,1,4,2,1,1,3,4,
    1,2,2,1,5,5,4,2,2,5,5,1,8,2,4,
    5,24,2,1,3,1,1,12,2,3,3,1,1,2,4,
    1,6,1,1,3,2,2,2,2,9,3,1,3,6,4] : List ℕ).getD i 0

private def checkPair (n x : ℕ) : Bool :=
  let q := n + x*(n-x)
  decide (0 < x ∧ 2*x < n ∧ 1 < q ∧ q < 109^2 ∧ Nat.gcd q (Nat.factorial 108) = 1)

-- Fixed factorial test as in @AmbiguousBazooka's https://lefttosolve.com/r/178273.
-- Every composite below 109² has a prime divisor at most 108.
private theorem prime_of_check {q : ℕ} (lo : 1 < q) (hi : q < 109^2)
    (hc : Nat.gcd q (Nat.factorial 108) = 1) : q.Prime := by
  by_contra hn
  have hmin : 108 < q.minFac :=
    (Nat.coprime_factorial_iff (show q ≠ 1 by omega)).mp
      (show q.Coprime (Nat.factorial 108) from hc)
  have hs : 109^2 ≤ q.minFac^2 :=
    Nat.pow_le_pow_left (show 109 ≤ q.minFac by omega) 2
  exact (not_le.mpr hi) (hs.trans (Nat.minFac_sq_le_self (by omega) hn))

private def checkBlock (b : ℕ) : Bool :=
  (List.range 15).all fun j =>
    checkPair (307 + 4*(15*b+j)) (smallPart (15*b+j))

private theorem block0 : checkBlock 0 = true := by decide +kernel
private theorem block1 : checkBlock 1 = true := by decide +kernel
private theorem block2 : checkBlock 2 = true := by decide +kernel
private theorem block3 : checkBlock 3 = true := by decide +kernel
private theorem block4 : checkBlock 4 = true := by decide +kernel

private theorem pair_exists (n : ℕ) (lo : 303 < n) (hi : n ≤ 606) (hr : n % 4 = 3) :
    ∃ x : ℕ, 0 < x ∧ 2*x < n ∧ Nat.Prime (n + x*(n-x)) := by
  have cert : ([0,1,2,3,4] : List ℕ).all checkBlock = true := by
    simp only [List.all_cons, block0, block1, block2, block3, block4,
      Bool.true_and, List.all_nil]
  rw [← show List.range 5 = [0,1,2,3,4] by decide] at cert
  let k := (n - 307) / 4
  have hk : k < 75 := by dsimp [k]; omega
  have hn : 307 + 4*k = n := by dsimp [k]; omega
  have row := List.all_eq_true.1 cert (k / 15) (List.mem_range.2 (by omega))
  unfold checkBlock at row
  have h : checkPair (307 + 4*(15*(k/15) + k%15)) (smallPart (15*(k/15) + k%15)) = true :=
    List.all_eq_true.1 row (k % 15) (List.mem_range.2 (by omega))
  rw [Nat.div_add_mod k 15, hn] at h
  unfold checkPair at h
  obtain ⟨hx, hlt, hq, hu, hc⟩ := of_decide_eq_true h
  exact ⟨smallPart k, hx, hlt, prime_of_check hq hu hc⟩

theorem OMA.solution : OMA.R_oeis_a401145_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ hr
  obtain ⟨x, hx, hlt, hp⟩ := pair_exists n lo hi hr
  have hne : x ∉ ({n - x} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  refine ⟨{x, n-x}, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  · rw [Finset.sum_insert hne, Finset.sum_singleton]
    omega
  · rw [Finset.prod_insert hne, Finset.prod_singleton]
    exact hp
