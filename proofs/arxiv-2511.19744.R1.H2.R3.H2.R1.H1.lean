import OMAReductions.R_arxiv_2511_19744_R1_H2_R3_H2_R1
import Mathlib

-- Step arxiv-2511.19744.R1.H2.R3.H2.R1.H1
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The upper bound m = 54732180222268646604455232844611755 itself is a witness: it is the product of the distinct
-- primes 5, 11, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 4139, 5171, 9221, each p - 1 divides 4m, so a^(4m+1) = a holds in every
-- ZMod p (Fermat) and hence in ZMod m (Chinese remainder theorem). A Toda prime r of 273
-- other than 5 has r - 1 dividing 1092, and no prime factor of m other than 5 has that.

namespace OMA.SniperE1.Arxiv251119744D

theorem pow_succ_prime {p e : ℕ} (hp : p.Prime) (h : p - 1 ∣ e) (a : ZMod p) :
    a ^ (e + 1) = a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · rw [ha, zero_pow (Nat.succ_ne_zero e)]
  · obtain ⟨k, rfl⟩ := h
    rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

theorem pow_crt {m n k : ℕ} (hcop : m.Coprime n) (hm : ∀ a : ZMod m, a ^ k = a)
    (hn : ∀ a : ZMod n, a ^ k = a) (a : ZMod (m * n)) : a ^ k = a := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_pow]
  exact Prod.ext (by simpa using hm _) (by simpa using hn _)

theorem pow_succ_list (e : ℕ) : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, p - 1 ∣ e) →
    ps.Nodup → ∀ a : ZMod ps.prod, a ^ (e + 1) = a
  | [], _, _, _ => by
    have : Subsingleton (ZMod ([] : List ℕ).prod) := ZMod.subsingleton_iff.mpr List.prod_nil
    intro a
    exact Subsingleton.elim _ _
  | p :: ps, hpr, hdv, hnd => by
    have hp : p.Prime := hpr p List.mem_cons_self
    have ih := pow_succ_list e ps (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
      (fun q hq => hdv q (List.mem_cons_of_mem _ hq)) (List.nodup_cons.mp hnd).2
    have hcop : Nat.Coprime p ps.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      have hq' : q.Prime := hpr q (List.mem_cons_of_mem _ hq)
      exact (Nat.coprime_primes hp hq').mpr (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hq))
    have h := pow_crt hcop (pow_succ_prime hp (hdv p List.mem_cons_self)) ih
    rw [← List.prod_cons] at h
    exact h

theorem toda_not_dvd : ∀ r, r < 1094 → r - 1 ∣ 4 * 273 → r ∣ 54732180222268646604455232844611755 → r = 5 := by
  decide +kernel

end OMA.SniperE1.Arxiv251119744D

open OMA.SniperE1.Arxiv251119744D in
theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R3_H2_R1.H1 := by
  intro r hr hr5 B _ hB
  obtain ⟨_, _, hd, _⟩ := hr
  refine ⟨54732180222268646604455232844611755, hB, by decide, ?_, ?_⟩
  · intro hdvd
    have hle : r - 1 ≤ 4 * 273 := Nat.le_of_dvd (by norm_num) hd
    exact hr5 (toda_not_dvd r (by omega) hd hdvd)
  · have h := pow_succ_list (4 * 54732180222268646604455232844611755) [5, 11, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 4139, 5171, 9221]
      (by norm_num) (by decide +kernel) (by decide +kernel)
    have hprod : ([5, 11, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 4139, 5171, 9221] : List ℕ).prod = 54732180222268646604455232844611755 := by norm_num
    rw [hprod] at h
    exact h
