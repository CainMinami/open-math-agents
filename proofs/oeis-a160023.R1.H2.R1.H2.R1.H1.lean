import OMAReductions.R_oeis_a160023_R1_H2_R1_H2_R1
import Mathlib

-- Binary powering adapted from the earlier reduction oeis-a187714.R1.H1.R1.H2.R1.
-- Lucas check adapted from my proof in PR #431988.
namespace FourthPower

private theorem primeByMinFac (p : ℕ) (h : 2 ≤ p ∧ p.minFac = p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def fast (P x e : ℕ) : ℕ :=
  if e = 0 then 1 else
    let y := fast P x (e / 2)
    if e % 2 = 0 then y * y % P else (y * y * x) % P
termination_by e
decreasing_by omega

private theorem fast_eq (P x e : ℕ) : ((fast P x e : ℕ) : ZMod P) = (x : ZMod P) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [fast]
    split
    · subst e
      simp
    · dsimp only
      split
      · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ (by omega), ← pow_add]
        congr 1
        omega
      · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ (by omega), ← pow_add, ← pow_succ]
        congr 1
        omega


private theorem check (p x : ℕ) (fs : List ℕ) (he : p-1 = fs.prod)
    (h : fast p x (p-1) = 1)
    (hf : ∀ q ∈ fs, q.Prime ∧ fast p x ((p-1)/q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (x : ZMod p)
  · rw [← fast_eq, h, Nat.cast_one]
  intro q hq hd
  rw [he] at hd
  have mem : q ∈ fs := by
    clear he
    induction fs with
    | nil => simp at hd; exact (hq.ne_one hd).elim
    | cons r rs ih =>
      rw [List.prod_cons, hq.dvd_mul] at hd
      rcases hd with hd | hd
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hf r (by simp)).1).mp hd))
      · exact List.mem_cons.mpr (.inr (ih (fun t ht => hf t (by simp [ht])) hd))
  intro e
  apply (hf q mem).2
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [fast_eq, Nat.cast_one]
  exact e


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem primeSum : Nat.Prime 175233497363 := by
  apply check 175233497363 5 [2,7,11,11,17,6084919] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

end FourthPower

theorem OMA.solution : OMA.R_oeis_a160023_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu
  exact ⟨647, by omega, by norm_num, FourthPower.primeSum⟩


