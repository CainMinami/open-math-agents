import OMAReductions.R_Grimm_grimm_conjecture_weak_R4

/-
Proof of H2 of Grimm.grimm_conjecture_weak.R4:
Universal 2-smooth-element theorem for weak Grimm's conjecture for all `6 ≤ k ≤ n`.
1. Large-prime stripping: every integer in `{n, ..., n + k - 1}` having a prime factor `≥ k`
   contributes its own exclusive prime divisor disjoint from all primes `< k`, reducing the
   weak Grimm cardinality bound to `S_sm.card ≤ (S_sm.biUnion primeFactors).card`.
2. Since `S_sm.card ≤ 2`, either `|S_sm| = 1` (composite `n + i > 1` has at least one prime
   factor) or `|S_sm| = 2` (two terms in `[n, n + k - 1]` cannot both be powers of the same
   prime `p` because `p ^ b - p ^ a ≥ p ^ a ≥ n ≥ k`).
-/

private lemma card_of_smooth_card_h2 {n k : ℕ}
    (hsmooth : ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤
      (((Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).biUnion
        (fun i : Fin k => (n + i.val).primeFactors)).card) :
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card := by
  classical
  let t : Fin k → Finset ℕ := fun i => (n + i.val).primeFactors
  let S_sm : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => ∀ p ∈ t i, p < k)
  let S_lg : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => ¬ ∀ p ∈ t i, p < k)
  have hcard_split : k = S_sm.card + S_lg.card := by
    have hdisj_sl : Disjoint S_sm S_lg := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_sl : S_sm ∪ S_lg = Finset.univ := by
      ext i
      simp only [S_sm, S_lg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (S_sm ∪ S_lg).card := by rw [hunion_sl]
      _ = S_sm.card + S_lg.card := Finset.card_union_of_disjoint hdisj_sl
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
      have hle : pick i ≤ j.val - i.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_diff : pick i ∣ i.val - j.val := by
        have heq_sub : (n + i.val) - (n + j.val) = i.val - j.val := by omega
        rw [← heq_sub]
        exact Nat.dvd_sub hpi_dvd hpj_dvd
      have hle : pick i ≤ i.val - j.val := Nat.le_of_dvd (by omega) hdvd_diff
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
  have hsub : S_sm.biUnion t ∪ S_lg.image pick ⊆ (Finset.univ : Finset (Fin k)).biUnion t := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp_sm | hp_lg
    · obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp_sm
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpi⟩
    · obtain ⟨j, hj_lg, rfl⟩ := Finset.mem_image.mp hp_lg
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hpick_mem j hj_lg).1⟩
  have hsm_le : S_sm.card ≤ (S_sm.biUnion t).card := hsmooth
  calc k = S_sm.card + S_lg.card := hcard_split
    _ ≤ (S_sm.biUnion t).card + (S_lg.image pick).card := by rw [himg_card]; omega
    _ = (S_sm.biUnion t ∪ S_lg.image pick).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin k)).biUnion t).card := Finset.card_le_card hsub

private lemma eq_prime_pow_of_primeFactors_singleton_h2 {m p : ℕ} (hm : 1 ≤ m)
    (hpf : m.primeFactors = {p}) : ∃ a : ℕ, m = p ^ a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
      rw [hpf, Finset.mem_singleton] at hq_mem
      subst hq_mem
      obtain ⟨r, hmr⟩ := hqd
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        simp at hmr
        omega
      by_cases hr1_eq : r = 1
      · exact ⟨1, by simp [hmr, hr1_eq]⟩
      · have hr_lt : r < m := by
          have := hq.one_lt
          nlinarith
        have hr_pf : r.primeFactors = {q} := by
          apply Finset.Subset.antisymm
          · intro l hl
            have hl_m : l ∈ m.primeFactors := by
              rw [Nat.mem_primeFactors] at hl ⊢
              exact ⟨hl.1, dvd_trans hl.2.1 ⟨q, by rw [mul_comm]; exact hmr⟩, by omega⟩
            rwa [hpf] at hl_m
          · rw [Finset.singleton_subset_iff]
            have hr_ne : r.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
            obtain ⟨l, hl⟩ := hr_ne
            have hl_m : l ∈ m.primeFactors := by
              rw [Nat.mem_primeFactors] at hl ⊢
              exact ⟨hl.1, dvd_trans hl.2.1 ⟨q, by rw [mul_comm]; exact hmr⟩, by omega⟩
            rw [hpf, Finset.mem_singleton] at hl_m
            rwa [hl_m] at hl
        obtain ⟨a, ha⟩ := ih r hr_lt hr1 hr_pf
        exact ⟨a + 1, by rw [hmr, ha, pow_succ, mul_comm]⟩

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R4.H2 := by
  intro n k _ _ hkn hcomp _ hsm2
  apply card_of_smooth_card_h2
  set S : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter
    (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)
  by_cases hS0 : S.card = 0
  · omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hS1
      rw [hi_eq, Finset.card_singleton, Finset.singleton_biUnion]
      have hne : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      exact Finset.Nonempty.card_pos hne
    · have hS2' : S.card = 2 := by omega
      obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hS2'
      rw [hij_eq]
      by_contra hlt
      push Not at hlt
      have hne_i : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      have hne_j : (n + j.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp j).1
      have hne_u : (({i, j} : Finset (Fin k)).biUnion
          (fun x : Fin k => (n + x.val).primeFactors)).Nonempty := by
        obtain ⟨p, hp⟩ := hne_i
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, by simp, hp⟩⟩
      have hcard1 : (({i, j} : Finset (Fin k)).biUnion
          (fun x : Fin k => (n + x.val).primeFactors)).card = 1 := by
        have := Finset.Nonempty.card_pos hne_u
        have h2 : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi_pf : (n + i.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_i
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rw [hp_eq, Finset.mem_singleton] at hqu
          rwa [hqu] at hq
      have hj_pf : (n + j.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨j, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_j
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨j, by simp, hq⟩
          rw [hp_eq, Finset.mem_singleton] at hqu
          rwa [hqu] at hq
      have hp_prime : p.Prime := by
        have : p ∈ (n + i.val).primeFactors := by rw [hi_pf]; simp
        exact Nat.prime_of_mem_primeFactors this
      obtain ⟨a, ha⟩ := eq_prime_pow_of_primeFactors_singleton_h2
        (by have := (hcomp i).1; omega) hi_pf
      obtain ⟨b, hb⟩ := eq_prime_pow_of_primeFactors_singleton_h2
        (by have := (hcomp j).1; omega) hj_pf
      have hne_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      have hp2 : 2 ≤ p := hp_prime.two_le
      rcases lt_or_gt_of_ne hne_val with hlt_v | hgt_v
      · have hab : a < b := by
          by_contra hge
          push Not at hge
          have : p ^ b ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos hge
          omega
        have hstep : 2 * p ^ a ≤ p ^ b := by
          calc 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right _ hp2
            _ = p ^ (a + 1) := by rw [pow_succ, mul_comm]
            _ ≤ p ^ b := Nat.pow_le_pow_right hp_prime.pos (by omega)
        omega
      · have hba : b < a := by
          by_contra hge
          push Not at hge
          have : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp_prime.pos hge
          omega
        have hstep : 2 * p ^ b ≤ p ^ a := by
          calc 2 * p ^ b ≤ p * p ^ b := Nat.mul_le_mul_right _ hp2
            _ = p ^ (b + 1) := by rw [pow_succ, mul_comm]
            _ ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos (by omega)
        omega
