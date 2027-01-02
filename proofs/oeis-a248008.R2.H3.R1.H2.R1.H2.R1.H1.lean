import OMAReductions.R_oeis_a248008_R2_H3_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss (SigmaWindow.evalSigma and its correctness proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404391
-- Source: https://oeis.org/A248008 (Zhi-Wei Sun)

open ArithmeticFunction

private def evalSigma : ℕ → ℕ → ℕ
  | 0, n => sigma 1 n
  | k+1, n =>
    if n ≤ 1 then n else
      let p := n.minFac
      let a := n.factorization p
      (∑ i ∈ Finset.range (a+1), p^i) * evalSigma k (n / p^a)

private theorem spec (k n : ℕ) : evalSigma k n = sigma 1 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [evalSigma]
    split
    · rename_i hn
      interval_cases n <;> simp
    · rename_i hn
      let p := n.minFac
      let a := n.factorization p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have h : Nat.Coprime (p^a) (n / p^a) :=
        (Nat.coprime_ordCompl hp (n := n) (by omega)).pow_left a
      have he : p^a * (n / p^a) = n := Nat.ordProj_mul_ordCompl_eq_self n p
      change (∑ i ∈ Finset.range (a+1), p^i) * evalSigma k (n / p^a) = _
      rw [ih, ← sigma_one_apply_prime_pow hp, ← isMultiplicative_sigma.map_mul_of_coprime h,
        he]

-- 各行の先頭は順に n = 61, 76, 91, 106 に対応する。
private def witnesses : List ℕ :=
  [1, 22, 28, 38, 19, 12, 1, 22, 36, 26, 1, 3, 1, 10, 18,
   8, 16, 34, 1, 13, 7, 9, 1, 44, 23, 42, 30, 20, 1, 9,
   5, 58, 35, 18, 9, 9, 1, 14, 5, 24, 1, 10, 1, 1, 23,
   29, 1, 123, 1, 16, 41, 8, 1, 14, 29, 24, 51, 17, 25, 16]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀ i : Fin 60,
    let n := 61 + i.val
    let m := witnesses.getD i.val 0
    0 < m ∧ evalSigma 6 (m * n) % (m + n) = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a248008_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  let i : Fin 60 := ⟨n - 61, by omega⟩
  have h := checked i
  dsimp only at h
  rw [show 61 + i.val = n by dsimp [i]; omega, spec] at h
  exact ⟨_, h.1, Nat.dvd_of_mod_eq_zero h.2⟩
