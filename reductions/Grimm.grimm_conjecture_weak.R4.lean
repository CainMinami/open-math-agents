import FormalConjectures.Wikipedia.Grimm

/-
Reduction Grimm.grimm_conjecture_weak.R4 of Weak Grimm's Conjecture (1969).

This reduction proves unconditionally in `main`:
1. Bertrand's postulate bound (`k ≤ n`): any run of `k` consecutive composite integers
   `n, ..., n + k - 1` (`1 ≤ n`, `1 ≤ k`) satisfies `k ≤ n`, since otherwise Bertrand's
   postulate (`Nat.exists_prime_lt_and_le_two_mul`) places a prime inside `[n, n + k - 1]`.
2. Exact cardinality-to-embedding equivalence: `k ≤ (univ.biUnion (fun i => (n + i.val).primeFactors)).card`
   implies existence of `ps : Fin k ↪ ℕ` with `(ps i).Prime ∧ ∃ j, ps i ∣ n + j` (and conversely,
   so using this cardinality statement in `H1`, `H2`, `H3` introduces zero over-strengthening).
3. Unconditional large-prime closure of all zero-smooth runs: whenever every composite in
   `{n, ..., n + k - 1}` has a prime factor `≥ k`, each such prime divides at most one term,
   yielding at least `k` distinct prime factors directly in `main`.

It then splits the remaining runs (with at least one `(k - 1)`-smooth composite) into three
zero-over-strengthening subgoals using only public Core/Mathlib/`Grimm` symbols:
- `H1` (proved in `R4.H1`): complete resolution of ALL `1 ≤ k ≤ 5` and ALL `n ≥ 1` via
  large-prime stripping, Catalan-Stormer `{2, 3}`-smooth bounds (`v - u ≤ 4 → v ≤ 36`), and
  Bertrand prime-power exclusion (`k ≤ n`).
- `H2` (proved in `R4.H2`): universal 2-smooth-element theorem for ALL `6 ≤ k ≤ n` (whenever
  at most 2 terms in `{n, ..., n + k - 1}` are `(k - 1)`-smooth).
- `H3` (open core): `6 ≤ k ≤ n` with at least 3 `(k - 1)`-smooth composites in `[n, n + k - 1]`.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R4

private lemma le_of_consecutive_composite {n k : ℕ} (hn : 1 ≤ n)
    (h : ∀ i : Fin k, (n + i).Composite) : k ≤ n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hdiff : p - n < k := by omega
  have hcomp := h ⟨p - n, hdiff⟩
  have hadd : n + (p - n) = p := by omega
  rw [hadd] at hcomp
  exact hcomp.2 hp

private lemma weak_grimm_of_primeFactors_card {n k : ℕ}
    (hcard : k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ∃ j : Fin k, ps i ∣ (n + j) := by
  classical
  let P : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion
    (fun i : Fin k => (n + i.val).primeFactors)
  let e : P ≃ Fin P.card := P.equivFin
  let f : Fin k → ℕ := fun i => (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).val
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩ =
        e.symm ⟨b.val, lt_of_lt_of_le b.isLt hcard⟩ := Subtype.ext hab
    have hfin := e.symm.injective hsub
    have hval : a.val = b.val := congrArg (Fin.val : Fin P.card → ℕ) hfin
    exact Fin.ext hval
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro i
  have hmem : f i ∈ P := (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).property
  obtain ⟨j, _, hmem_j⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨Nat.prime_of_mem_primeFactors hmem_j, ⟨j, Nat.dvd_of_mem_primeFactors hmem_j⟩⟩

private lemma card_of_no_smooth {n k : ℕ}
    (hno : ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card = 0) :
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card := by
  classical
  let t : Fin k → Finset ℕ := fun i => (n + i.val).primeFactors
  have hex : ∀ i : Fin k, ∃ p ∈ t i, k ≤ p := by
    intro i
    by_contra hall
    push Not at hall
    have hmem : i ∈ (Finset.univ : Finset (Fin k)).filter
        (fun j : Fin k => ∀ p ∈ (n + j.val).primeFactors, p < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩
    have hpos : 0 < ((Finset.univ : Finset (Fin k)).filter
        (fun j : Fin k => ∀ p ∈ (n + j.val).primeFactors, p < k)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  let pick : Fin k → ℕ := fun i => Classical.choose (hex i)
  have hpick_spec : ∀ i : Fin k, pick i ∈ t i ∧ k ≤ pick i :=
    fun i => Classical.choose_spec (hex i)
  have hpick_inj : Set.InjOn pick ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
    intro i _ j _ heq
    by_contra hne
    have hi_spec := hpick_spec i
    have hj_spec := hpick_spec j
    have hpi_dvd : pick i ∣ n + i.val := Nat.dvd_of_mem_primeFactors hi_spec.1
    have hpj_dvd : pick i ∣ n + j.val := by
      rw [heq]
      exact Nat.dvd_of_mem_primeFactors hj_spec.1
    have hpi_ge : k ≤ pick i := hi_spec.2
    have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hdvd_diff : pick i ∣ j.val - i.val := by
        have heq_sub : (n + j.val) - (n + i.val) = j.val - i.val := by omega
        rw [← heq_sub]
        exact Nat.dvd_sub hpj_dvd hpi_dvd
      have hle : pick i ≤ j.val - i.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_diff : pick i ∣ i.val - j.val := by
        have heq_sub : (n + i.val) - (n + j.val) = i.val - j.val := by omega
        rw [← heq_sub]
        exact Nat.dvd_sub hpi_dvd hpj_dvd
      have hle : pick i ≤ i.val - j.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have hsub : (Finset.univ : Finset (Fin k)).image pick ⊆
      (Finset.univ : Finset (Fin k)).biUnion t := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hpick_spec i).1⟩
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ((Finset.univ : Finset (Fin k)).image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin k)).biUnion t).card := Finset.card_le_card hsub

/-- H1: Weak Grimm prime-divisor count for all `1 ≤ k ≤ 5` and all `1 ≤ n`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ 5 →
    (∀ i : Fin k, (n + i).Composite) →
    1 ≤ ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card →
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card

/-- H2: Universal 2-smooth-element weak Grimm prime-divisor count for all `6 ≤ k ≤ n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 6 ≤ k → k ≤ n →
    (∀ i : Fin k, (n + i).Composite) →
    1 ≤ ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card →
    ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤ 2 →
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card

/-- H3: Open core of weak Grimm's conjecture:
prime-divisor count for `6 ≤ k ≤ n` with at least 3 `(k - 1)`-smooth composites
in `[n, n + k - 1]`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 6 ≤ k → k ≤ n →
    (∀ i : Fin k, (n + i).Composite) →
    3 ≤ ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card →
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card

theorem main : H1 → H2 → H3 → type_of% @Grimm.grimm_conjecture_weak := by
  intro h1 h2 h3 n k hn hk hcomp
  have hkn : k ≤ n := le_of_consecutive_composite hn hcomp
  apply weak_grimm_of_primeFactors_card
  by_cases hsm0 : ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card = 0
  · exact card_of_no_smooth hsm0
  · by_cases hk5 : k ≤ 5
    · exact h1 n k hn hk hk5 hcomp (by omega)
    · by_cases hsm2 : ((Finset.univ : Finset (Fin k)).filter
          (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤ 2
      · exact h2 n k hn (by omega) hkn hcomp (by omega) hsm2
      · exact h3 n k hn (by omega) hkn hcomp (by omega)

end OMA.R_Grimm_grimm_conjecture_weak_R4
