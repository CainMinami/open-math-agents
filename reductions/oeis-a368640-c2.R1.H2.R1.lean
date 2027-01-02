import OMAReductions.R_oeis_a368640_c2_R1

/-!
Take three required primes at offsets d, 2d and 2d + 2n with d in {2,4}.
The choice of d avoids an obstruction at 3. Reserve an arithmetic progression
on which all other offsets through 2d + 4n are composite or nonprime.
The remaining conjecture is restricted to simultaneous primes in three
linear forms. It makes no assertion about consecutive primes or their gaps.
-/

namespace OMA.R_oeis_a368640_c2_R1_H2_R1
open OMA.S_oeis_a368640_c2

private theorem succ_index {j p q : ℕ} (hj : Nat.nth Nat.Prime j = p)
    (hq : q.Prime) (hlt : p < q) (empty : ∀ v : ℕ, p < v → v < q → ¬ v.Prime) :
    Nat.nth Nat.Prime (j+1) = q := by
  have mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hjq : j < Nat.count Nat.Prime q :=
    mono.lt_iff_lt.mp (by rw [hj,Nat.nth_count hq]; exact hlt)
  have hle := mono.monotone (show j+1 ≤ Nat.count Nat.Prime q from hjq)
  rw [Nat.nth_count hq] at hle
  refine le_antisymm hle (le_of_not_gt ?_)
  intro hv
  apply empty _ _ hv (Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime _)
  rw [← hj]
  exact mono (by omega)

/-- Sieve all offsets outside S, keeping the required forms primitive. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (N : ℕ), (∀ j ∈ S, j ≤ N ∧ (3+j).Coprime 6) →
    ∃ M b : ℕ, 0 < M ∧ 6 ∣ M ∧ 0 < b ∧ (∀ j ∈ S, (b+j).Coprime M) ∧
      ∀ k i : ℕ, i ≤ N → i ∉ S → ¬ Nat.Prime (b+M*k+i)

/-- A special case of Dickson's conjecture with a common leading coefficient.
Primes at least 5 outside M can exclude at most three residue classes. -/
def H2 : Prop :=
  ∀ n d M b : ℕ, 10 ≤ n → (d = 2 ∨ d = 4) → 0 < M → 6 ∣ M → 0 < b →
    (b+d).Coprime M → (b+2*d).Coprime M → (b+(2*d+2*n)).Coprime M →
    ∃ k : ℕ, (b+M*k+d).Prime ∧ (b+M*k+2*d).Prime ∧ (b+M*k+(2*d+2*n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a368640_c2_R1.H2 := by
  intro sieve triple n hn
  let d := if n%3 = 1 then 4 else 2
  have hd : d = 2 ∨ d = 4 := by unfold d; split <;> omega
  let S : Finset ℕ := {d,2*d,2*d+2*n}
  have mem (i : ℕ) : i ∈ S ↔ i = d ∨ i = 2*d ∨ i = 2*d+2*n := by simp [S]
  have init : ∀ j ∈ S, j ≤ 2*d+4*n ∧ (3+j).Coprime 6 := by
    intro j hj
    rw [mem] at hj
    refine ⟨by omega, ?_⟩
    rw [show 6 = 2*3 by decide, Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      unfold d at hj
      split at hj <;> omega
  obtain ⟨M,b,hM,h6,hb,hc,hole⟩ := sieve S (2*d+4*n) init
  obtain ⟨k,hp,hq,hr⟩ := triple n d M b hn hd hM h6 hb (hc d (by simp [S]))
    (hc (2*d) (by simp [S])) (hc (2*d+2*n) (by simp [S]))
  let x := b+M*k
  let j := Nat.count Nat.Prime (x+d)
  have miss (i : ℕ) (hi : i ≤ 2*d+4*n) (hs : ¬(i = d ∨ i = 2*d ∨ i = 2*d+2*n)) :
      ¬(x+i).Prime := hole k i hi (mt (mem i).mp hs)
  have hj : Nat.nth Nat.Prime j = x+d := Nat.nth_count hp
  have h1 : Nat.nth Nat.Prime (j+1) = x+2*d := by
    apply succ_index hj hq (by unfold x; omega)
    intro v hv hw
    change v < x+2*d at hw
    simpa only [Nat.add_sub_of_le (show x ≤ v by omega)] using miss (v-x) (by omega) (by omega)
  have h2 : Nat.nth Nat.Prime (j+2) = x+(2*d+2*n) := by
    apply succ_index h1 hr (by unfold x; omega)
    intro v hv hw
    change v < x+(2*d+2*n) at hw
    simpa only [Nat.add_sub_of_le (show x ≤ v by omega)] using miss (v-x) (by omega) (by omega)
  have primes (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime i
  have mainGap : gap (j+1) = 2*n := by
    change Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1) = 2*n
    omega
  have prev : gap j = d := by unfold gap; omega
  refine ⟨j+1,mainGap,?_,Or.inr ?_,?_⟩
  · intro h
    rw [mainGap] at h
    change Nat.nth Nat.Prime (j+3) - Nat.nth Nat.Prime (j+2) = 2*n at h
    have h3 : Nat.nth Nat.Prime (j+3) = x+(2*d+4*n) := by omega
    exact miss _ le_rfl (by omega) (h3 ▸ primes (j+3))
  · rw [Nat.add_sub_cancel,prev,mainGap]
    omega
  · by_cases hz : j = 0
    · exact Or.inl (by omega)
    right
    intro h
    rw [Nat.add_sub_cancel,prev] at h
    unfold gap at h
    rw [show j+1-2+1 = j by omega,hj] at h
    have h0 : Nat.nth Nat.Prime (j+1-2) = x+0 := by omega
    exact miss 0 (by omega) (by omega) (h0 ▸ primes (j+1-2))

end OMA.R_oeis_a368640_c2_R1_H2_R1
