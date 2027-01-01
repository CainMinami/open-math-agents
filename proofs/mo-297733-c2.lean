import OMAStatements.S_mo_297733_c2
import Mathlib

namespace W1_mo_297733

open OMA.S_mo_297733_c2

lemma reach_prime {r : ℕ} (h : Reach r) : r.Prime := by
  cases h with
  | base => exact Nat.prime_two
  | step a T ha hT h2 hne hp => exact hp

lemma mk {a : ℕ} (T : Finset ℕ) (m : ℕ) (ha : a ≤ 2) (hT : ∀ x ∈ T, Reach x ∧ x ≠ 2)
    (hne : a ≠ 0 ∨ T.Nonempty) (e : 2 ^ a * ∏ x ∈ T, x + 1 = m) (hp : m.Prime) : Reach m := by
  subst e
  exact Reach.step a T ha (fun x hx => (hT x hx).1) (fun h => (hT 2 h).2 rfl) hne hp

/-- A divisor of a product of distinct primes is the product of the primes it is divisible by. -/
lemma dvd_prod_primes (F : Finset ℕ) (hF : ∀ x ∈ F, x.Prime) (m : ℕ) (hm : m ∣ ∏ x ∈ F, x) :
    m = ∏ x ∈ F.filter (· ∣ m), x := by
  apply Nat.dvd_antisymm
  · have hsplit := Finset.prod_filter_mul_prod_filter_not F (· ∣ m) (f := fun x => x)
    rw [← hsplit] at hm
    refine (Nat.Coprime.dvd_of_dvd_mul_right ?_ hm)
    apply Nat.Coprime.prod_right
    intro x hx
    rw [Finset.mem_filter] at hx
    exact (Nat.coprime_comm.1 ((hF x hx.1).coprime_iff_not_dvd.2 hx.2))
  · apply Finset.prod_primes_dvd
    · intro x hx
      exact (hF x (Finset.mem_filter.1 hx).1).prime
    · intro x hx
      exact (Finset.mem_filter.1 hx).2

lemma forward (hfin : {n : ℕ | Reach n}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, p.Prime → p - 1 ∣ 4 * n → p ∣ 2 * n := by
  set F := hfin.toFinset.filter (· ≠ 2) with hFdef
  have hFmem : ∀ x ∈ F, Reach x ∧ x ≠ 2 := by
    intro x hx
    rw [hFdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx
  have hFp : ∀ x ∈ F, x.Prime := fun x hx => reach_prime (hFmem x hx).1
  have hFodd : ∀ x ∈ F, Odd x := fun x hx =>
    (hFp x hx).odd_of_ne_two (hFmem x hx).2
  set n := ∏ x ∈ F, x with hn
  have hn0 : 0 < n := Finset.prod_pos (fun x hx => (hFp x hx).pos)
  have hnc : Nat.Coprime 2 n :=
    Nat.Coprime.prod_right (fun x hx => Nat.coprime_two_left.2 (hFodd x hx))
  refine ⟨n, hn0, ?_⟩
  intro p hp hdvd
  by_cases hp2 : p = 2
  · subst hp2; exact dvd_mul_right 2 n
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨a, m, hmodd, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := p - 1) (by omega)
  have hmdvd : m ∣ n := by
    have h1 : m ∣ 4 * n := Dvd.dvd.trans (Dvd.intro_left _ hd.symm) hdvd
    have hc : Nat.Coprime m 4 := by
      have : Nat.Coprime m (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hmodd)
      simpa using this
    exact hc.dvd_of_dvd_mul_left h1
  have ha : a ≤ 2 := by
    have h1 : 2 ^ a ∣ 4 * n := Dvd.dvd.trans (Dvd.intro _ hd.symm) hdvd
    have hc : Nat.Coprime (2 ^ a) n := Nat.Coprime.pow_left _ hnc
    have h2 : 2 ^ a ∣ 2 ^ 2 := by simpa using hc.dvd_of_dvd_mul_right h1
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h2
  have hmeq := dvd_prod_primes F hFp m hmdvd
  set T := F.filter (· ∣ m)
  have hTsub : T ⊆ F := Finset.filter_subset _ _
  have hreach : Reach p := by
    refine mk T p ha (fun x hx => hFmem x (hTsub hx)) ?_ ?_ hp
    · by_contra hc
      push Not at hc
      rw [hc.1] at hd
      rw [hc.2] at hmeq
      simp at hmeq
      rw [hmeq] at hd
      omega
    · rw [← hmeq, ← hd]; omega
  have hpF : p ∈ F := by
    rw [hFdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hreach, hp2⟩
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun x => x) hpF) 2

lemma backward (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p - 1 ∣ 4 * n → p ∣ 2 * n) :
    {n : ℕ | Reach n}.Finite := by
  have key : ∀ r, Reach r → r.Prime ∧ r ∣ 2 * n := by
    intro r hr
    induction hr with
    | base => exact ⟨Nat.prime_two, dvd_mul_right 2 n⟩
    | step a T ha hT h2T hne hp ih =>
      refine ⟨hp, h _ hp ?_⟩
      have hTn : ∏ x ∈ T, x ∣ n := by
        apply Finset.prod_primes_dvd
        · intro x hx; exact (ih x hx).1.prime
        · intro x hx
          have h1 := (ih x hx).2
          have h2 : ¬ x ∣ 2 := by
            intro hx2
            have := (Nat.prime_dvd_prime_iff_eq (ih x hx).1 Nat.prime_two).1 hx2
            exact h2T (this ▸ hx)
          exact ((Nat.Prime.dvd_mul (ih x hx).1).1 h1).resolve_left h2
      have h4 : 2 ^ a ∣ 4 := by
        have : 2 ^ a ∣ 2 ^ 2 := Nat.pow_dvd_pow 2 ha
        simpa using this
      simpa using Nat.mul_dvd_mul h4 hTn
  apply Set.Finite.subset (Nat.divisors (2 * n)).finite_toSet
  intro r hr
  simp only [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨(key r hr).2, by omega⟩

end W1_mo_297733

open W1_mo_297733 OMA.S_mo_297733_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_297733_c2.main := by
  refine ⟨⟨forward, fun ⟨n, hn, h⟩ => backward n hn h⟩, ?_⟩
  have h3 : Reach 3 := mk ∅ 3 (a := 1) (by norm_num) (by simp) (by simp) (by simp) (by norm_num)
  have h5 : Reach 5 := mk ∅ 5 (a := 2) (by norm_num) (by simp) (by simp) (by simp) (by norm_num)
  have h7 : Reach 7 := mk {3} 7 (a := 1) (by norm_num) (by simp [h3]) (by simp) (by simp)
    (by norm_num)
  have h11 : Reach 11 := mk {5} 11 (a := 1) (by norm_num) (by simp [h5]) (by simp) (by simp)
    (by norm_num)
  have h13 : Reach 13 := mk {3} 13 (a := 2) (by norm_num) (by simp [h3]) (by simp) (by simp)
    (by norm_num)
  have h23 : Reach 23 := mk {11} 23 (a := 1) (by norm_num) (by simp [h11]) (by simp) (by simp)
    (by norm_num)
  exact ⟨h3, h5, h7, h11, h13, h23⟩
