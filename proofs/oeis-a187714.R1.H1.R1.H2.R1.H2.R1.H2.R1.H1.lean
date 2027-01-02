import OMAReductions.R_oeis_a187714_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Binary powering adapted from the earlier reduction oeis-a187714.R1.H1.R1.H2.R1.
namespace RieselWindow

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
private theorem pr14788607 : Nat.Prime 14788607 := by
  apply check 14788607 5 [2, 7, 17, 62137] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr15132671 : Nat.Prime 15132671 := by
  apply check 15132671 7 [2, 5, 7, 7, 89, 347] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr15181823 : Nat.Prime 15181823 := by
  apply check 15181823 5 [2, 269, 28219] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr15820799 : Nat.Prime 15820799 := by
  apply check 15820799 11 [2, 7, 1130057] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr2069102591 : Nat.Prime 2069102591 := by
  apply check 2069102591 19 [2, 5, 71, 2914229] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr305823743 : Nat.Prime 305823743 := by
  apply check 305823743 5 [2, 7, 31, 704663] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr79994879 : Nat.Prime 79994879 := by
  apply check 79994879 29 [2, 43, 930173] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr43732991 : Nat.Prime 43732991 := by
  apply check 43732991 7 [2, 5, 7, 7, 149, 599] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr22308863 : Nat.Prime 22308863 := by
  apply check 22308863 5 [2, 17, 167, 3929] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr371145572351 : Nat.Prime 371145572351 := by
  apply check 371145572351 7 [2, 5, 5, 7, 20599, 51479] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr209359433 : Nat.Prime 209359433 := by
  apply check 209359433 3 [2, 2, 2, 23, 43, 47, 563] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr2931032063 : Nat.Prime 2931032063 := by
  apply check 2931032063 5 [2, 7, 209359433] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨pr209359433, by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr775225343 : Nat.Prime 775225343 := by
  apply check 775225343 5 [2, 593, 653647] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr6885691568947199 : Nat.Prime 6885691568947199 := by
  apply check 6885691568947199 7 [2, 7, 83, 1171, 16993, 297793] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr118491413 : Nat.Prime 118491413 := by
  apply check 118491413 2 [2, 2, 13, 2278681] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr106879254527 : Nat.Prime 106879254527 := by
  apply check 106879254527 5 [2, 11, 41, 118491413] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨pr118491413, by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr105357311 : Nat.Prime 105357311 := by
  apply check 105357311 11 [2, 5, 43, 89, 2753] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr52973567 : Nat.Prime 52973567 := by
  apply check 52973567 5 [2, 37, 715859] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr28911283 : Nat.Prime 28911283 := by
  apply check 28911283 3 [2, 3, 31, 37, 4201] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pr111308439551 : Nat.Prime 111308439551 := by
  apply check 111308439551 7 [2, 5, 5, 7, 11, 28911283] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨primeByMinFac _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨pr28911283, by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block0 (u : ℕ) (lo : 0 ≤ u) (hi : u < 25)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨7, by decide, (primeByMinFac 856703 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 214943 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 53927 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 27059 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 13577 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 54503 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 109391 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 13721 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 27539 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 110543 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 110927 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 13913 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 893567 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14009 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14057 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 28211 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14153 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 28403 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14249 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 57191 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 57383 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 115151 (by decide +kernel))⟩
  · exact ⟨11, by decide, pr14788607⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14489 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14537 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block25 (u : ℕ) (lo : 25 ≤ u) (hi : u < 50)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨4, by decide, (primeByMinFac 116687 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14633 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 29363 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 117839 (by decide +kernel))⟩
  · exact ⟨11, by decide, pr15132671⟩
  · exact ⟨11, by decide, pr15181823⟩
  · exact ⟨9, by decide, (primeByMinFac 3807743 (by decide +kernel))⟩
  · exact ⟨9, by decide, (primeByMinFac 3820031 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 14969 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15017 (by decide +kernel))).elim
  · exact ⟨8, by decide, (primeByMinFac 1928447 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 241823 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15161 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 973439 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 61031 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 61223 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 30707 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15401 (by decide +kernel))).elim
  · exact ⟨11, by decide, pr15820799⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15497 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 31091 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 249503 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15641 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 31379 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15737 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block50 (u : ℕ) (lo : 50 ≤ u) (hi : u < 75)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨18, by decide, pr2069102591⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 31667 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 15881 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 31859 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1022591 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 32051 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16073 (by decide +kernel))).elim
  · exact ⟨9, by decide, (primeByMinFac 4127231 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 64679 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16217 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 32531 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 522047 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16361 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1050239 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 65831 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 132047 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16553 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 33203 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16649 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 66791 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 133967 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 33587 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 538943 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16889 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 16937 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block75 (u : ℕ) (lo : 75 ≤ u) (hi : u < 100)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 67943 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 17033 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 273311 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 34259 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 68711 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 68903 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 138191 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 17321 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 34739 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 17417 (by decide +kernel))).elim
  · exact ⟨8, by decide, (primeByMinFac 2235647 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 35027 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 561983 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 17609 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 17657 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 70823 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 35507 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 35603 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 71399 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 286367 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 143567 (by decide +kernel))⟩
  · exact ⟨10, by decide, (primeByMinFac 9212927 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18041 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18089 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 72551 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block100 (u : ℕ) (lo : 100 ≤ u) (hi : u < 125)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨4, by decide, (primeByMinFac 145487 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18233 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 36563 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18329 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1176191 (by decide +kernel))⟩
  · exact ⟨7, by decide, (primeByMinFac 1179263 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 36947 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18521 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 37139 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18617 (by decide +kernel))).elim
  · exact ⟨15, by decide, pr305823743⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 18713 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 300191 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 37619 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 75431 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 37811 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 37907 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19001 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 609599 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 152783 (by decide +kernel))⟩
  · exact ⟨6, by decide, (primeByMinFac 612671 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 307103 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 307871 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19289 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 77351 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block125 (u : ℕ) (lo : 125 ≤ u) (hi : u < 150)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 77543 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19433 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 311711 (by decide +kernel))⟩
  · exact ⟨13, by decide, pr79994879⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19577 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 39251 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 629567 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 39443 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1265279 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 317087 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 158927 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19913 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 19961 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 80039 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 80231 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1286783 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 322463 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20201 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20249 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20297 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 651071 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20393 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20441 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 327839 (by decide +kernel))⟩
  · exact ⟨9, by decide, (primeByMinFac 5257727 (by decide +kernel))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block150 (u : ℕ) (lo : 150 ≤ u) (hi : u < 175)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨6, by decide, (primeByMinFac 658751 (by decide +kernel))⟩
  · exact ⟨8, by decide, (primeByMinFac 2641151 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20681 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 663359 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 332447 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 41651 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20873 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 20921 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 167759 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21017 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 42131 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 42227 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 42323 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 678719 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 170063 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 42611 (by decide +kernel))).elim
  · exact ⟨12, by decide, pr43732991⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21401 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 42899 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 85991 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 86183 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 172751 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 43283 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 694079 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21737 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block175 (u : ℕ) (lo : 175 ≤ u) (hi : u < 200)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨11, by decide, pr22308863⟩
  · exact ⟨5, by decide, (primeByMinFac 349343 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21881 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21929 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 21977 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 176207 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 22073 (by decide +kernel))).elim
  · exact ⟨25, by decide, pr371145572351⟩
  · exact ⟨9, by decide, (primeByMinFac 5675519 (by decide +kernel))⟩
  · exact ⟨4, by decide, (primeByMinFac 177743 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 44531 (by decide +kernel))).elim
  · exact ⟨9, by decide, (primeByMinFac 5712383 (by decide +kernel))⟩
  · exact ⟨18, by decide, pr2931032063⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 22409 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 359327 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 90023 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 360863 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 90407 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 90599 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 22697 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 45491 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 45587 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 91367 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 45779 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 22937 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block200 (u : ℕ) (lo : 200 ≤ u) (hi : u < 225)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 45971 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 184271 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23081 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1480319 (by decide +kernel))⟩
  · exact ⟨8, by decide, (primeByMinFac 2966783 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 46451 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 186191 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23321 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23369 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23417 (by decide +kernel))).elim
  · exact ⟨8, by decide, (primeByMinFac 3003647 (by decide +kernel))⟩
  · exact ⟨6, by decide, (primeByMinFac 752447 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23561 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23609 (by decide +kernel))).elim
  · exact ⟨16, by decide, pr775225343⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 94823 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23753 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23801 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 47699 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1529471 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 95783 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 23993 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 96167 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 48179 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24137 (by decide +kernel))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block225 (u : ℕ) (lo : 225 ≤ u) (hi : u < 250)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 48371 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 193871 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24281 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24329 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 97511 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 195407 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24473 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 49043 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 49139 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1575551 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 49331 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 197711 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 49523 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24809 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 99431 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 49811 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 24953 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 400031 (by decide +kernel))⟩
  · exact ⟨39, by decide, pr6885691568947199⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 25097 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 50291 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 50387 (by decide +kernel))).elim
  · exact ⟨7, by decide, (primeByMinFac 1615487 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 101159 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 405407 (by decide +kernel))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block250 (u : ℕ) (lo : 250 ≤ u) (hi : u < 275)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact ⟨6, by decide, (primeByMinFac 812351 (by decide +kernel))⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 50867 (by decide +kernel))).elim
  · exact ⟨23, by decide, pr106879254527⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 51059 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 25577 (by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 102503 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 25673 (by decide +kernel))).elim
  · exact ⟨13, by decide, pr105357311⟩
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 51539 (by decide +kernel))).elim
  · exact ⟨4, by decide, (primeByMinFac 206543 (by decide +kernel))⟩
  · exact ⟨12, by decide, pr52973567⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 25913 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 415391 (by decide +kernel))⟩
  · exact ⟨5, by decide, (primeByMinFac 416159 (by decide +kernel))⟩
  · exact (hf 3 (by decide) (by decide) (primeByMinFac 104231 (by decide +kernel))).elim
  · exact ⟨6, by decide, (primeByMinFac 835391 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26153 (by decide +kernel))).elim
  · exact ⟨5, by decide, (primeByMinFac 419231 (by decide +kernel))⟩
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26249 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26297 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 52691 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26393 (by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 52883 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26489 (by decide +kernel))).elim
  · exact ⟨23, by decide, pr111308439551⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem block275 (u : ℕ) (lo : 275 ≤ u) (hi : u < 278)
    (hs : ∀ b : ℕ, 12 * (557 + 2*u) + 9 ≠ b ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * (557 + 2*u) + 9) * 2 ^ k - 1) := by
  interval_cases u
  · exact (hf 2 (by decide) (by decide) (primeByMinFac 53171 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26633 (by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (primeByMinFac 26681 (by decide +kernel))).elim

end RieselWindow

open RieselWindow

theorem solveWindow : ∀ t : ℕ, 556 < t → t ≤ 1112 → t < 595724597476184067 → Odd t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1) := by
  rintro t lo hi _ ⟨v,hv⟩
  let u := v-278
  have eq : t = 557 + 2*u := by dsimp [u]; omega
  rw [eq]
  by_cases b0 : u < 25
  · exact block0 u (by omega) b0
  by_cases b25 : u < 50
  · exact block25 u (by omega) b25
  by_cases b50 : u < 75
  · exact block50 u (by omega) b50
  by_cases b75 : u < 100
  · exact block75 u (by omega) b75
  by_cases b100 : u < 125
  · exact block100 u (by omega) b100
  by_cases b125 : u < 150
  · exact block125 u (by omega) b125
  by_cases b150 : u < 175
  · exact block150 u (by omega) b150
  by_cases b175 : u < 200
  · exact block175 u (by omega) b175
  by_cases b200 : u < 225
  · exact block200 u (by omega) b200
  by_cases b225 : u < 250
  · exact block225 u (by omega) b225
  by_cases b250 : u < 275
  · exact block250 u (by omega) b250
  exact block275 u (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := solveWindow

