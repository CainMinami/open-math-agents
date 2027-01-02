import OMAReductions.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a245688.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a245688.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Credit: Codex (GPT-6, interval 1201–2400)
-- Credit: @charlesbreeze (with GPT-6, interval ending at 1200 and residue argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419724
-- Credit: @walterreade (interval split)
-- Credit: @trador01 (statement with Claude Code, claude-opus-5-5)
-- Source: https://oeis.org/A245688 (OEIS Foundation, CC BY-SA 4.0)
-- Credit: @hafidh561 (R2 finite Fibonacci index argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/161847
-- Credit: @benfavre (preceding interval ending at 600)
-- Source: https://lefttosolve.com/r/175929
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/oeis-a245688.R2.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/oeis-a245688.R2.H1.R1.H2.R1.H1.lean

/-!
The first two factors give 6 Fₖ ≤ n² + 1, so k < 31.
The triple (5, 15, 17) at n = 2207 is excluded by the hypothesis on i.
For all remaining triples in range, the product minus one fails at least
one square test modulo 72, 67 or 17.
-/

private def qr (d x : ℕ) : Bool :=
  (List.range d).any fun a => a^2 % d == x % d

private lemma qr_sq {d : ℕ} (hd : 0 < d) (n : ℕ) : qr d (n^2) = true := by
  apply List.any_eq_true.mpr
  refine ⟨n % d, List.mem_range.mpr (Nat.mod_lt n hd), beq_iff_eq.mpr ?_⟩
  rw [← Nat.pow_mod]

set_option maxHeartbeats 3000000 in
private lemma residue_check : ∀ i j k : Fin 31,
    2 < i.val → i.val ≠ 5 → i.val < j.val → j.val < k.val →
    let p := Nat.fib i * Nat.fib j * Nat.fib k
    1201^2 + 1 ≤ p → p ≤ 2400^2 + 1 →
    qr 72 (p-1) = true → qr 67 (p-1) = true → qr 17 (p-1) = true → False := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n i j k lo hi _ hi' hij hjk eq hi5 _ _
  have i3 : 2 < i := lt_of_not_ge fun h =>
    hi'.not_ge (by simpa using Nat.fib_mono h)
  have ij : i < j := lt_of_not_ge fun h => hij.not_ge (Nat.fib_mono h)
  have jk : j < k := lt_of_not_ge fun h => hjk.not_ge (Nat.fib_mono h)
  have hb : 6 * Nat.fib k ≤ n^2 + 1 := by
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ Nat.fib i by omega)
      (show 3 ≤ Nat.fib j by omega))
  have hmax := Nat.pow_le_pow_left hi 2
  have hmin := Nat.pow_le_pow_left (show 1201 ≤ n from lo) 2
  have hk : k < 31 := by
    by_contra! h
    have ht := Nat.fib_mono h
    rw [show Nat.fib 31 = 1346269 by decide] at ht
    omega
  have bad := residue_check ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ i3 hi5 ij jk
  dsimp only at bad
  rw [← eq, Nat.add_sub_cancel] at bad
  exact (bad (by omega) (by omega) (qr_sq (by decide) n)
    (qr_sq (by decide) n) (qr_sq (by decide) n)).elim
