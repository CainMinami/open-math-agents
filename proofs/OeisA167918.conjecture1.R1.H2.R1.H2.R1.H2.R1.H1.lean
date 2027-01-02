import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Index and minimum lemmas adapted from OeisA167918.conjecture1.R2,
credit @perturbedmuffin. For cousin primes the central integer is a multiple
of three, while the only integer inside the twin pair is even. -/
namespace Cousin167918
open OeisA167918

lemma prime_nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_index_mono : Monotone P :=
  fun _ _ hij ↦ prime_nth_strict.monotone (Nat.sub_le_sub_right hij 1)

lemma prime_index_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : P i < P j :=
  prime_nth_strict (show i - 1 < j - 1 by omega)

lemma adjacent_indices {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ d, p < d → d < q → ¬d.Prime) :
    ∃ i, 0 < i ∧ P i = p ∧ P (i + 1) = q := by
  let s := Nat.count Nat.Prime p
  let t := Nat.count Nat.Prime q
  have hs : Nat.nth Nat.Prime s = p := Nat.nth_count hp
  have ht : Nat.nth Nat.Prime t = q := Nat.nth_count hq
  have hst : s < t := prime_nth_strict.lt_iff_lt.mp (by rwa [hs, ht])
  have hleft : p < Nat.nth Nat.Prime (s + 1) := by
    rw [← hs]
    exact prime_nth_strict (Nat.lt_succ_self s)
  have hright : Nat.nth Nat.Prime (s + 1) ≤ q := by
    rw [← ht]
    exact prime_nth_strict.monotone hst
  have heq := hright.eq_or_lt.resolve_right (fun h ↦ hgap _ hleft h
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s + 1)))
  exact ⟨s + 1, by omega, by simpa [P] using hs, by simpa [P] using heq⟩

lemma not_prime_of_proper_dvd {d n : ℕ} (h₁ : 1 < d) (h₂ : d < n) (hd : d ∣ n) :
    ¬n.Prime := fun hn ↦ ((Nat.dvd_prime hn).mp hd).elim (by omega) (by omega)


lemma sum_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : S i < S j :=
  add_lt_add (prime_index_strict hi hij) (prime_index_strict (by omega) (by omega))

lemma double_at_minimum {n k : ℕ} (hn : 0 < n) (hnk : n < k) (hk : S k = 2 * S n) :
    S (a n) = 2 * S n := by
  let indices := {i : ℕ | n < i ∧ S n ∣ S i}
  have hkmem : k ∈ indices := ⟨hnk, ⟨2, by simpa [mul_comm] using hk⟩⟩
  have ha : a n = sInf indices := by simp [a, hn.ne', indices]
  have hale : a n ≤ k := ha ▸ Nat.sInf_le hkmem
  have hamem : a n ∈ indices := ha ▸ Nat.sInf_mem ⟨k, hkmem⟩
  have hlt : S n < S (a n) := sum_strict hn hamem.1
  have hupper : S (a n) ≤ 2 * S n := by
    rw [← hk]
    exact (add_le_add (prime_index_mono hale) (prime_index_mono (by omega)))
  obtain ⟨r, hr⟩ := hamem.2
  have htwo : 2 ≤ r := by
    by_contra! h
    interval_cases r <;> simp_all
  exact le_antisymm hupper (by
    rw [hr, mul_comm 2]
    exact Nat.mul_le_mul_left _ htwo)


end Cousin167918

open OeisA167918 Cousin167918 in
theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t ht p q r s
  obtain ⟨n,hn,hl,hr⟩ := adjacent_indices p q (by omega) (by
    intro d h₁ h₂
    by_cases e : d = 6*t+3
    · exact not_prime_of_proper_dvd (d := 3) (by decide) (by omega) (by omega)
    · exact not_prime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega))
  obtain ⟨k,_,hL,hR⟩ := adjacent_indices r s (by omega) (by
    intro d h₁ h₂
    exact not_prime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega))
  have lt : n < k := by
    by_contra! h
    have hle := prime_index_mono h
    omega
  refine ⟨n,hn,hl,double_at_minimum hn lt ?_⟩
  unfold S
  rw [hl,hr,hL,hR]
  omega
