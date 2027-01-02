import OMAReductions.R_Grimm_grimm_conjecture_R4

/-
Proof of H2 of Grimm.grimm_conjecture.R4:
Universal 2-smooth-element theorem for all `6 ≤ k ≤ n`.
Whenever at most two integers in the composite run `{n, ..., n + k - 1}` are `(k - 1)`-smooth,
any `(k - 1)`-smooth subset `S ⊆ Fin k` has cardinality `≤ 2`.
- For `|S| = 0`, trivial; for `|S| = 1`, each composite `n + i > 1` has at least one prime factor.
- For `|S| = 2`, if both elements shared a single prime factor `p`, both would be powers of `p`:
  `n + i = p ^ a < p ^ b = n + j`, giving `j - i = p ^ b - p ^ a ≥ p ^ a = n + i ≥ n ≥ k`,
  contradicting `j < k`.
-/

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

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R4.H2 := by
  intro n k _ _ hkn hcomp hsm2 S hS
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩
  have hS2 : S.card ≤ 2 := le_trans (Finset.card_le_card hS_sub) hsm2
  by_cases hS0 : S.card = 0
  · omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
      have hne : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      rw [Finset.card_singleton, Finset.singleton_biUnion]
      exact Finset.Nonempty.card_pos hne
    · have hS2' : S.card = 2 := by omega
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS2'
      by_contra hlt
      push Not at hlt
      have hne_i : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      have hne_j : (n + j.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp j).1
      have hne_u : (({i, j} : Finset (Fin k)).biUnion (fun x => (n + x).primeFactors)).Nonempty := by
        obtain ⟨p, hp⟩ := hne_i
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, by simp, hp⟩⟩
      have hcard1 : (({i, j} : Finset (Fin k)).biUnion
          (fun x => (n + x).primeFactors)).card = 1 := by
        have := Finset.Nonempty.card_pos hne_u
        have h2 : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi_pf : (n + i.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion (fun x => (n + x).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_i
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion (fun x => (n + x).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rw [hp_eq, Finset.mem_singleton] at hqu
          rwa [hqu] at hq
      have hj_pf : (n + j.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion (fun x => (n + x).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨j, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_j
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion (fun x => (n + x).primeFactors) :=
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
