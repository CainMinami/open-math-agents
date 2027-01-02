import OMAStatements.S_mo_421186_c2
import Mathlib

namespace GoldbachRecords

/-- Distinct large primes `ℓ r`, indexed by `r`, all bigger than a given bound. -/
lemma exists_moduli (M : ℕ) : ∃ l : ℕ → ℕ, Function.Injective l ∧ ∀ r, (l r).Prime ∧ M < l r := by
  refine ⟨fun r => Nat.nth Nat.Prime (M + 1 + r), ?_, fun r => ⟨Nat.prime_nth_prime _, ?_⟩⟩
  · intro a b h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    omega
  · have h : M + 1 + r ≤ Nat.nth Nat.Prime (M + 1 + r) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_apply
    change M < Nat.nth Nat.Prime (M + 1 + r)
    omega

/-- For a prime `p > B` and any `N` there is a prime `q > N` such that `p + q - r` is composite for every `r ≤ B`. -/
lemma exists_prime_shift (B p N : ℕ) (hp : B < p) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ ∀ r ≤ B, ¬ (p + q - r).Prime := by
  obtain ⟨l, hinj, hl⟩ := exists_moduli p
  have hco : Set.Pairwise (↑(Finset.range (B + 1)) : Set ℕ) (Function.onFun Nat.Coprime l) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (hl a).1 (hl b).1).2 fun h => hab (hinj h)
  -- solve `q + (p - r) ≡ 0` modulo `l r`
  let x := Nat.chineseRemainderOfFinset (fun r => l r - (p - r)) l (Finset.range (B + 1))
    (fun r _ => (hl r).1.ne_zero) hco
  have hx : ∀ r ≤ B, l r ∣ x.1 + (p - r) := by
    intro r hr
    have h := x.2 r (Finset.mem_range.2 (by omega))
    have h2 : x.1 + (p - r) ≡ l r - (p - r) + (p - r) [MOD l r] := h.add_right _
    have hlt := (hl r).2
    rw [Nat.sub_add_cancel (by omega)] at h2
    exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (by simp [Nat.ModEq]))
  have hcop : x.1.Coprime (∏ r ∈ Finset.range (B + 1), l r) := by
    refine Nat.Coprime.prod_right fun r hr => ?_
    have hr' : r ≤ B := by simpa [Nat.lt_succ_iff] using hr
    refine ((hl r).1.coprime_iff_not_dvd.2 fun hd => ?_).symm
    have h1 : l r ∣ p - r := (Nat.dvd_add_right hd).1 (hx r hr')
    have h2 := Nat.le_of_dvd (by omega) h1
    have := (hl r).2
    omega
  have hne : (∏ r ∈ Finset.range (B + 1), l r) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => (hl r).1.ne_zero
  obtain ⟨q, hq, hqp, hqm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (N + ∑ r ∈ Finset.range (B + 1), l r) hne hcop
  refine ⟨q, by omega, hqp, fun r hr hpr => ?_⟩
  have hmem : r ∈ Finset.range (B + 1) := Finset.mem_range.2 (by omega)
  have h1 : q ≡ x.1 [MOD l r] := hqm.of_dvd (Finset.dvd_prod_of_mem l hmem)
  have h2 : l r ∣ q + (p - r) :=
    (Nat.modEq_zero_iff_dvd).1 ((h1.add_right _).trans ((Nat.modEq_zero_iff_dvd).2 (hx r hr)))
  have h3 : p + q - r = q + (p - r) := by omega
  have h4 : l r ≤ ∑ r ∈ Finset.range (B + 1), l r :=
    Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) hmem
  rw [h3] at hpr
  have := (Nat.prime_dvd_prime_iff_eq (hl r).1 hpr).1 h2
  omega

end GoldbachRecords

open GoldbachRecords OMA.S_mo_421186_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_421186_c2.main := by
  intro B
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 3)
  obtain ⟨q, hqN, hq, hcomp⟩ := exists_prime_shift B p (N + 2) (by omega)
  have hmem : p + q ∈ {n : ℕ | Even n ∧ ∃ p : ℕ, IsSmallestGoldbachPrime n p ∧ B < p} := by
    refine ⟨(hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega)), ?_⟩
    have hex : ∃ r, r.Prime ∧ r ≤ p + q ∧ (p + q - r).Prime :=
      ⟨p, hp, by omega, by rwa [Nat.add_sub_cancel_left]⟩
    classical
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun r hr => Nat.find_min' hex hr⟩, ?_⟩
    by_contra hle
    exact hcomp _ (not_lt.1 hle) (Nat.find_spec hex).2.2
  have := hN hmem
  omega
