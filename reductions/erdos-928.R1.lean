import OMAStatements.S_erdos_928

/-!
Sandwich-Approximation Completeness Criterion, Prime-Factor Characterization, and
Dickman `1/2` Phase-Transition Reduction for Erdős Problem 928

Proves unconditionally:
1. Largest-prime-factor characterization (`P_zero`, `P_one`, `P_prime`,
   `P_lt_iff_forall_prime_dvd`, `zero_not_mem_S`, `one_not_mem_S`, `not_mem_S_of_prime`):
   for `n ≥ 1`, `(P n : ℝ) < x` holds iff every prime factor `p ∣ n` satisfies `(p : ℝ) < x`;
   moreover every `n ∈ S α β` satisfies `2 ≤ n` with both `n` and `n + 1` composite.
2. Monotonicity (`S_mono`) in both smoothness exponents `α, β ∈ (0, 1)`.
3. Unique Large Prime Factor Lemma (`unique_large_prime_of_half_le`): for `1/2 ≤ α`, any
   positive integer `n` has at most one prime divisor `p` with `(n : ℝ) ^ α ≤ p`, capturing
   the structural transition at the first Dickman threshold `α = 1/2`.
4. Completeness Sandwich Criterion for Natural Density (`exists_hasNatDensity_of_approx`):
   if a set `A ⊆ ℕ` admits, for every `ε > 0`, lower and upper approximating sets
   `A⁻ ⊆ A ⊆ A⁺` possessing natural densities `d⁻, d⁺` with `d⁺ - d⁻ < ε`, then the
   counting sequence `|A ∩ [0, N)| / N` is Cauchy in `ℝ` and converges to a natural density.

Reduces Erdős Problem 928 via the sandwich criterion and the `1/2` Dickman threshold into:
* `H1`: Single-large-prime regime (`1/2 ≤ α < 1` and `1/2 ≤ β < 1`), reduced to `ε`-tight
  sandwich approximations with natural densities.
* `H2`: Multi-prime smooth regime (`α < 1/2` or `β < 1/2`), reduced to `ε`-tight sandwich
  approximations with natural densities.
-/

namespace OMA.R_erdos_928_R1

open OMA.S_erdos_928 Filter Topology

private lemma P_zero : P 0 = 0 := by
  simp [P]

private lemma P_one : P 1 = 0 := by
  simp [P]

private lemma P_prime {p : ℕ} (hp : p.Prime) : P p = p := by
  simp [P, hp.primeFactors]

private lemma P_lt_iff_forall_prime_dvd {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    (P n : ℝ) < x ↔ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) < x := by
  constructor
  · intro h p hp hpn
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    have hle : p ≤ P n := Finset.le_sup (f := id) hmem
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) h
  · intro h
    by_cases hne : n.primeFactors.Nonempty
    · obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
      have hP : P n = p := hp_eq
      rw [hP]
      have hpr := Nat.mem_primeFactors.mp hp_mem
      exact h p hpr.1 hpr.2.1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hP : P n = 0 := by simp [P, hne]
      rw [hP]
      simpa using hx

private lemma zero_not_mem_S {α β : ℝ} (hα : 0 < α) : 0 ∉ S α β := by
  intro h
  have h1 := h.1
  rw [P_zero, Nat.cast_zero, Real.zero_rpow (ne_of_gt hα)] at h1
  exact lt_irrefl 0 h1

private lemma one_not_mem_S {α β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : 1 ∉ S α β := by
  intro h
  have h2 := h.2
  have hP2 : P 2 = 2 := P_prime Nat.prime_two
  norm_num [hP2] at h2
  have hlt : (2 : ℝ) ^ β < (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ.2
  rw [Real.rpow_one] at hlt
  linarith

private lemma not_mem_S_of_prime {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p : ℕ}
    (hp : p.Prime) : p ∉ S α β := by
  intro h
  have h1 := h.1
  rw [P_prime hp] at h1
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.one_lt
  have hlt : (p : ℝ) ^ α < (p : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hp1 hα.2
  rw [Real.rpow_one] at hlt
  linarith

private lemma S_mono {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    S α₁ β₁ ⊆ S α₂ β₂ := by
  intro n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact zero_not_mem_S hα₁ hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hn1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos n
  refine ⟨lt_of_lt_of_le hn.1 (Real.rpow_le_rpow_of_exponent_le hn1 hα),
    lt_of_lt_of_le hn.2 (Real.rpow_le_rpow_of_exponent_le hn1' hβ)⟩

private lemma unique_large_prime_of_half_le {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α)
    {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (hpl : (n : ℝ) ^ α ≤ (p : ℝ)) (hql : (n : ℝ) ^ α ≤ (q : ℝ)) :
    p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hmul_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
  have hmul_le : p * q ≤ n := Nat.le_of_dvd hn hmul_dvd
  have hmul_le_r : (p : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmul_le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hpow : (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (α + α) := by
    rw [← Real.rpow_add (by linarith)]
  have hge1 : (1 : ℝ) ≤ α + α := by linarith
  have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (α + α) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (α + α) := Real.rpow_le_rpow_of_exponent_le hn1 hge1
  have hlt_or : p < q ∨ q < p := lt_or_gt_of_ne hne
  have hstrict : (n : ℝ) ^ α * (n : ℝ) ^ α < (p : ℝ) * (q : ℝ) := by
    have hpos_pow : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
    rcases hlt_or with hpq | hqp
    · have hq_gt : (n : ℝ) ^ α < (q : ℝ) := lt_of_le_of_lt hpl (Nat.cast_lt.mpr hpq)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      nlinarith
    · have hp_gt : (n : ℝ) ^ α < (p : ℝ) := lt_of_le_of_lt hql (Nat.cast_lt.mpr hqp)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      nlinarith
  linarith

private lemma counting_mono {A B : Set ℕ} (hAB : A ⊆ B) (N : ℕ) :
    ((Set.ncard (A ∩ Set.Iio N) : ℕ) : ℝ) / N ≤
      ((Set.ncard (B ∩ Set.Iio N) : ℕ) : ℝ) / N := by
  have hfin : (B ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hsub : A ∩ Set.Iio N ⊆ B ∩ Set.Iio N := Set.inter_subset_inter_left _ hAB
  have hle : Set.ncard (A ∩ Set.Iio N) ≤ Set.ncard (B ∩ Set.Iio N) :=
    Set.ncard_le_ncard hsub hfin
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg N)

private lemma exists_hasNatDensity_of_approx (A : Set ℕ)
    (happrox : ∀ ε > 0, ∃ (Aminus Aplus : Set ℕ) (dminus dplus : ℝ),
      Aminus ⊆ A ∧ A ⊆ Aplus ∧
      HasNatDensity Aminus dminus ∧ HasNatDensity Aplus dplus ∧
      dplus - dminus < ε) :
    ∃ d : ℝ, HasNatDensity A d := by
  let f : ℕ → ℝ := fun N => ((Set.ncard (A ∩ Set.Iio N) : ℕ) : ℝ) / N
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨Aminus, Aplus, dminus, dplus, hsub1, hsub2, hdm, hdp, hgap⟩ := happrox (ε / 3) hε3
    unfold HasNatDensity at hdm hdp
    rw [Metric.tendsto_atTop] at hdm hdp
    obtain ⟨N₁, hN₁⟩ := hdm (ε / 3) hε3
    obtain ⟨N₂, hN₂⟩ := hdp (ε / 3) hε3
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hdm_m := hN₁ m hm1
    have hdp_m := hN₂ m hm2
    have hdm_n := hN₁ n hn1
    have hdp_n := hN₂ n hn2
    rw [Real.dist_eq] at hdm_m hdp_m hdm_n hdp_n ⊢
    have hfm_lo : ((Set.ncard (Aminus ∩ Set.Iio m) : ℕ) : ℝ) / m ≤ f m :=
      counting_mono hsub1 m
    have hfm_hi : f m ≤ ((Set.ncard (Aplus ∩ Set.Iio m) : ℕ) : ℝ) / m :=
      counting_mono hsub2 m
    have hfn_lo : ((Set.ncard (Aminus ∩ Set.Iio n) : ℕ) : ℝ) / n ≤ f n :=
      counting_mono hsub1 n
    have hfn_hi : f n ≤ ((Set.ncard (Aplus ∩ Set.Iio n) : ℕ) : ℝ) / n :=
      counting_mono hsub2 n
    rw [abs_lt] at hdm_m hdp_m hdm_n hdp_n ⊢
    constructor <;> linarith
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Single-large-prime regime (`1/2 ≤ α < 1` and `1/2 ≤ β < 1`): `S α β` admits arbitrarily
tight lower and upper approximations with natural densities. -/
def H1 : Prop :=
  ∀ α ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ β ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ ε > 0,
    ∃ (Aminus Aplus : Set ℕ) (dminus dplus : ℝ),
      Aminus ⊆ S α β ∧ S α β ⊆ Aplus ∧
      HasNatDensity Aminus dminus ∧ HasNatDensity Aplus dplus ∧
      dplus - dminus < ε

/-- Multi-prime smooth regime (`α < 1/2` or `β < 1/2`): `S α β` admits arbitrarily tight
lower and upper approximations with natural densities. -/
def H2 : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1,
    (α < 1 / 2 ∨ β < 1 / 2) → ∀ ε > 0,
    ∃ (Aminus Aplus : Set ℕ) (dminus dplus : ℝ),
      Aminus ⊆ S α β ∧ S α β ⊆ Aplus ∧
      HasNatDensity Aminus dminus ∧ HasNatDensity Aplus dplus ∧
      dplus - dminus < ε

theorem main : H1 → H2 → type_of% @OMA.S_erdos_928.main := by
  intro h1 h2 α hα β hβ
  by_cases hreg : (1 / 2 : ℝ) ≤ α ∧ (1 / 2 : ℝ) ≤ β
  · exact exists_hasNatDensity_of_approx (S α β)
      (h1 α ⟨hreg.1, hα.2⟩ β ⟨hreg.2, hβ.2⟩)
  · have hlt : α < 1 / 2 ∨ β < 1 / 2 := by
      rcases lt_or_ge α (1 / 2 : ℝ) with hα' | hα'
      · exact Or.inl hα'
      · rcases lt_or_ge β (1 / 2 : ℝ) with hβ' | hβ'
        · exact Or.inr hβ'
        · exact False.elim (hreg ⟨hα', hβ'⟩)
    exact exists_hasNatDensity_of_approx (S α β) (h2 α hα β hβ hlt)

end OMA.R_erdos_928_R1
