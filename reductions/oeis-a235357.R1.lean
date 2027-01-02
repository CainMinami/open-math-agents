import OMAStatements.S_oeis_a235357

-- Reduction oeis-a235357.R1 of A235357: Primes of the form q(m) - 1 with m - 1 and m + 1 both prime, where q(.) is the strict partition function (A000009).
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a235357_R1

open OMA.S_oeis_a235357

-- OEIS A235343(ii), equivalently the positivity conjecture of A235358,
-- would give witnesses for every n > 1234. Here unboundedly many suffice.
-- Clear the denominator to require an integral centre m.
def H1 : Prop :=
  ∀ B : ℕ, ∃ n k m : ℕ, B < n ∧ 0 < k ∧ k < n ∧
    8 * m = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (m - 1).Prime ∧ (m + 1).Prime ∧ (q m - 1).Prime

-- A finite-fibre estimate for the weighted sum of totients.
-- Apply the square bound to both inputs. Their totients sum to
-- 8*m - 7*φ(k), at most 8*m - 7 because k is positive.
-- For the individual square bound see DSM.totient_sq_ge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/proofs/Erdos999.erdos_999.R1.H1.lean#L2217-L2257 (via LTS Wiki)
def H2 : Prop :=
  ∀ n k m : ℕ, 0 < k → k < n →
    8 * m = 8 * Nat.totient k + Nat.totient (n - k) →
    n ≤ 2 * (8 * m - 7) ^ 2

-- The two-part injection is also used by @detochenko in desk note
-- 3444301 on A235357. Use @betaww's version including the singleton.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/oeis-a000009.R8.H2.R1.H2.R1.lean#L57-L94 (via LTS Wiki)
private theorem half_le_distinct (n : ℕ) : (n - 1) / 2 + 1 ≤ q n := by
  classical
  by_cases hn : n = 0
  · subst n
    change 1 ≤ (Nat.Partition.distincts 0).card
    apply Finset.one_le_card.mpr
    let empty : Nat.Partition 0 := ⟨0, by simp, rfl⟩
    exact ⟨empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.nodup_zero⟩⟩
  let J := Fin ((n - 1) / 2 + 1)
  have hsmall (j : J) : 2 * j.val < n := by
    have := j.isLt
    omega
  let split (j : J) : Nat.Partition n :=
    Nat.Partition.ofSums n ({j.val, n - j.val} : Multiset ℕ) (by
      have := hsmall j
      simp
      omega)
  have hcard : (Finset.univ : Finset J).card ≤ (Nat.Partition.distincts n).card := by
    apply Finset.card_le_card_of_injOn split
    · intro j _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (({j.val, n - j.val} : Multiset ℕ).filter (fun x => x ≠ 0)).Nodup
      have hj := hsmall j
      apply Multiset.Nodup.filter
      change (j.val ::ₘ (n - j.val) ::ₘ 0).Nodup
      simp [show j.val ≠ n - j.val by omega]
    · intro i _ j _ h
      have hi := hsmall i
      have hj := hsmall j
      have hm : n - i.val ∈ (split i).parts := by
        simp [split, Nat.Partition.ofSums, show n - i.val ≠ 0 by omega]
      rw [h] at hm
      have hv : n - i.val = j.val ∨ n - i.val = n - j.val := by
        simpa [split, Nat.Partition.ofSums, show n - i.val ≠ 0 by omega] using hm
      apply Fin.ext
      omega
  simpa [J, q] using hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235357.main := by
  intro supports fibres
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, k, m, hn, hk, hkn, he, hp, hq, hv⟩ :=
    supports (2 * (8 * (2 * B + 2) - 7) ^ 2)
  have hm : 2 * B + 2 < m := by
    by_contra! h
    have hle : 8 * m - 7 ≤ 8 * (2 * B + 2) - 7 := by omega
    exact (not_le_of_gt hn) ((fibres n k m hk hkn he).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)))
  have lower := half_le_distinct m
  refine ⟨q m - 1, ⟨hv, m, hp, hq, ?_⟩, ?_⟩ <;> omega

end OMA.R_oeis_a235357_R1
