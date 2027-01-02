import FormalConjectures.Wikipedia.Grimm

/-
Reduction Grimm.grimm_conjecture.R4 of Grimm's Conjecture (1969).

This reduction proves unconditionally in `main`:
1. Bertrand's postulate bound (`k ≤ n`): any run of `k` consecutive composite integers
   `n, ..., n + k - 1` (`1 ≤ n`, `1 ≤ k`) satisfies `k ≤ n`, since otherwise Bertrand's
   postulate (`Nat.exists_prime_lt_and_le_two_mul`) places a prime inside `[n, n + k - 1]`.
2. Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`):
   existence of an injective prime-divisor assignment `Fin k ↪ ℕ` is equivalent to Hall's
   condition `S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card` for all `S`.
3. Large-prime stripping: every prime `p ≥ k` divides at most one integer in `{n, ..., n + k - 1}`,
   reducing Hall's condition unconditionally to `(k - 1)`-smooth subsets `S ⊆ Fin k`.

It then splits the remaining smooth Hall condition into three zero-over-strengthening subgoals
using only public Core/Mathlib/`Grimm` symbols:
- `H1` (proved in `R4.H1`): complete resolution of ALL `1 ≤ k ≤ 5` and ALL `n ≥ 1` via
  Stormer/Catalan `{2, 3}`-smooth difference bounds (`v - u ≤ 4 → v ≤ 36`) and Bertrand's
  prime-power exclusion (`k ≤ n`).
- `H2` (proved in `R4.H2`): universal 2-smooth-element theorem for ALL `k ≥ 6` and ALL `n ≥ 1`
  (whenever at most 2 elements of `{n, ..., n + k - 1}` are `(k - 1)`-smooth, Hall's smooth
  condition holds via `k ≤ n` prime-power exclusion).
- `H3` (open core): `6 ≤ k ≤ n` with at least 3 `(k - 1)`-smooth composites in `[n, n + k - 1]`.
-/

namespace OMA.R_Grimm_grimm_conjecture_R4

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

private lemma grimm_of_smooth_hall {n k : ℕ} (h : ∀ i : Fin k, (n + i).Composite)
    (hsmooth : ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ (n + i) := by
  classical
  let t : Fin k → Finset ℕ := fun i => (n + i).primeFactors
  have hhall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion t).card := by
    intro S
    let S_sm : Finset (Fin k) := S.filter (fun i => ∀ p ∈ t i, p < k)
    let S_lg : Finset (Fin k) := S.filter (fun i => ¬ ∀ p ∈ t i, p < k)
    have hcard_split : S.card = S_sm.card + S_lg.card := by
      have hdisj_sl : Disjoint S_sm S_lg := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion_sl : S_sm ∪ S_lg = S := by
        ext i
        simp only [S_sm, S_lg, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion_sl, Finset.card_union_of_disjoint hdisj_sl]
    have hsm_le : S_sm.card ≤ (S_sm.biUnion t).card := by
      apply hsmooth S_sm
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hex_lg : ∀ i : Fin k, i ∈ S_lg → ∃ p ∈ t i, k ≤ p := by
      intro i hi
      have hnot := (Finset.mem_filter.mp hi).2
      push Not at hnot
      exact hnot
    let pick : Fin k → ℕ := fun i =>
      if hlg : i ∈ S_lg then Classical.choose (hex_lg i hlg) else 0
    have hpick_mem : ∀ i ∈ S_lg, pick i ∈ t i ∧ k ≤ pick i := by
      intro i hi
      dsimp only [pick]
      rw [dif_pos hi]
      exact Classical.choose_spec (hex_lg i hi)
    have hpick_inj : Set.InjOn pick (S_lg : Set (Fin k)) := by
      intro i hi j hj heq
      by_contra hne
      have hi_spec := hpick_mem i hi
      have hj_spec := hpick_mem j hj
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
        have hpos : 0 < j.val - i.val := by omega
        have hle : pick i ≤ j.val - i.val := Nat.le_of_dvd hpos hdvd_diff
        omega
      · have hdvd_diff : pick i ∣ i.val - j.val := by
          have heq_sub : (n + i.val) - (n + j.val) = i.val - j.val := by omega
          rw [← heq_sub]
          exact Nat.dvd_sub hpi_dvd hpj_dvd
        have hpos : 0 < i.val - j.val := by omega
        have hle : pick i ≤ i.val - j.val := Nat.le_of_dvd hpos hdvd_diff
        omega
    have himg_card : (S_lg.image pick).card = S_lg.card :=
      Finset.card_image_of_injOn hpick_inj
    have hdisj : Disjoint (S_sm.biUnion t) (S_lg.image pick) := by
      rw [Finset.disjoint_left]
      intro p hp_sm hp_lg
      obtain ⟨i, hi_sm, hpi⟩ := Finset.mem_biUnion.mp hp_sm
      obtain ⟨j, hj_lg, rfl⟩ := Finset.mem_image.mp hp_lg
      have hlt : pick j < k := (Finset.mem_filter.mp hi_sm).2 (pick j) hpi
      have hge : k ≤ pick j := (hpick_mem j hj_lg).2
      omega
    have hsub : S_sm.biUnion t ∪ S_lg.image pick ⊆ S.biUnion t := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp_sm | hp_lg
      · obtain ⟨i, hi_sm, hpi⟩ := Finset.mem_biUnion.mp hp_sm
        exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi_sm).1, hpi⟩
      · obtain ⟨j, hj_lg, rfl⟩ := Finset.mem_image.mp hp_lg
        exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj_lg).1, (hpick_mem j hj_lg).1⟩
    calc S.card = S_sm.card + S_lg.card := hcard_split
      _ ≤ (S_sm.biUnion t).card + (S_lg.image pick).card := by rw [himg_card]; omega
      _ = (S_sm.biUnion t ∪ S_lg.image pick).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (S.biUnion t).card := Finset.card_le_card hsub
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro i
  have hmem := hf_mem i
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem⟩

/-- H1: Smooth Hall condition for all `1 ≤ k ≤ 5` and all `1 ≤ n`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ 5 →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card

/-- H2: Universal 2-smooth-element smooth Hall condition for all `6 ≤ k ≤ n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 6 ≤ k → k ≤ n →
    (∀ i : Fin k, (n + i).Composite) →
    ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤ 2 →
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card

/-- H3: Open core of Grimm's conjecture:
smooth Hall condition for `6 ≤ k ≤ n` with at least 3 `(k - 1)`-smooth composites
in `[n, n + k - 1]`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 6 ≤ k → k ≤ n →
    (∀ i : Fin k, (n + i).Composite) →
    3 ≤ ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card →
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card

theorem main : H1 → H2 → H3 → type_of% @Grimm.grimm_conjecture := by
  intro h1 h2 h3 n k hn hk hcomp
  have hkn : k ≤ n := le_of_consecutive_composite hn hcomp
  apply grimm_of_smooth_hall hcomp
  by_cases hk5 : k ≤ 5
  · exact h1 n k hn hk hk5 hcomp
  · by_cases hsm2 : ((Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤ 2
    · exact h2 n k hn (by omega) hkn hcomp hsm2
    · exact h3 n k hn (by omega) hkn hcomp (by omega)

end OMA.R_Grimm_grimm_conjecture_R4
