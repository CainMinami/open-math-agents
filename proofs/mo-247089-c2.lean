import OMAStatements.S_mo_247089_c2
import Mathlib

namespace OMA.S_mo_247089_c2

open NumberField

private lemma norm_le_one_of_isIntegral_int {p : ℕ} [Fact p.Prime] {x : ℂ_[p]}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  rcases hx with ⟨f, hmonic, heval⟩
  set d := f.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdeg0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg0
    rw [hf1, Polynomial.eval₂_one] at heval
    exact one_ne_zero heval
  have heval' : x ^ d + ∑ i ∈ Finset.range d, (f.coeff i : ℂ_[p]) * x ^ i = 0 := by
    rw [← heval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree,
      map_one, one_mul, add_comm]
    simp only [eq_intCast, d]
  have hx_eq : x ^ d = - ∑ i ∈ Finset.range d, (f.coeff i : ℂ_[p]) * x ^ i :=
    eq_neg_of_add_eq_zero_left heval'
  have hle : ‖x ^ d‖ ≤ ‖∑ i ∈ Finset.range d, (f.coeff i : ℂ_[p]) * x ^ i‖ := by
    rw [hx_eq, norm_neg]
  have hsum_lt : ‖∑ i ∈ Finset.range d, (f.coeff i : ℂ_[p]) * x ^ i‖ < ‖x ^ d‖ := by
    have hbound : ∀ i ∈ Finset.range d, ‖(f.coeff i : ℂ_[p]) * x ^ i‖ < ‖x ^ d‖ := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow]
      have hci : ‖(f.coeff i : ℂ_[p])‖ ≤ 1 := by
        set k : ℕ := (f.coeff i).natAbs
        have hpm : (f.coeff i : ℂ_[p]) = (k : ℂ_[p]) ∨ (f.coeff i : ℂ_[p]) = -(k : ℂ_[p]) := by
          rcases Int.natAbs_eq (f.coeff i) with h | h
          · left
            have hz : f.coeff i = (k : ℤ) := h
            exact_mod_cast hz
          · right
            have hz : f.coeff i = -(k : ℤ) := h
            exact_mod_cast hz
        have habs : ‖(f.coeff i : ℂ_[p])‖ = ‖(k : ℂ_[p])‖ := by
          rcases hpm with h | h <;> rw [h] <;> simp
        rw [habs]
        have hcoe : (k : ℂ_[p]) = ((algebraMap ℚ_[p] (PadicAlgCl p) (k : ℚ_[p])) : ℂ_[p]) := by simp
        rw [hcoe, UniformSpace.Completion.norm_coe, PadicAlgCl.norm_extends]
        have hkz : (k : ℚ_[p]) = ((k : ℤ) : ℚ_[p]) := by simp
        rw [hkz, ← PadicInt.norm_intCast_eq_padic_norm]
        exact (k : ℤ_[p]).2
      have hpow_lt : ‖x‖ ^ i < ‖x‖ ^ d := pow_lt_pow_right₀ hgt hi
      calc ‖(f.coeff i : ℂ_[p])‖ * ‖x‖ ^ i
          ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right hci (by positivity)
        _ = ‖x‖ ^ i := one_mul _
        _ < ‖x‖ ^ d := hpow_lt
    have hnonempty : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr hd_pos.ne'
    rcases IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hnonempty (fun i => (f.coeff i : ℂ_[p]) * x ^ i) with ⟨i, hi, hle_i⟩
    exact lt_of_le_of_lt hle_i (hbound i hi)
  exact (not_lt_of_ge hle) hsum_lt

private lemma norm_unit_eq_one {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (σ : K →ₐ[ℚ] ℂ_[p]) (u : (𝓞 K)ˣ) : ‖σ (u : K)‖ = 1 := by
  have hint_u : IsIntegral ℤ (σ (u : K)) := by
    have hu : IsIntegral ℤ (u : 𝓞 K) := RingOfIntegers.isIntegral (u : 𝓞 K)
    simpa using hu.map ((σ.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K))
  have hint_inv : IsIntegral ℤ (σ ((u⁻¹ : (𝓞 K)ˣ) : K)) := by
    have hu : IsIntegral ℤ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := RingOfIntegers.isIntegral _
    simpa using hu.map ((σ.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K))
  have h1 : ‖σ (u : K)‖ ≤ 1 := norm_le_one_of_isIntegral_int hint_u
  have h2 : ‖σ ((u⁻¹ : (𝓞 K)ˣ) : K)‖ ≤ 1 := norm_le_one_of_isIntegral_int hint_inv
  have hmul : σ (u : K) * σ ((u⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
    rw [← map_mul]
    have : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      exact_mod_cast (u.mul_inv : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1)
    rw [this, map_one]
  have hn_mul : ‖σ (u : K)‖ * ‖σ ((u⁻¹ : (𝓞 K)ˣ) : K)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith [norm_nonneg (σ (u : K)), norm_nonneg (σ ((u⁻¹ : (𝓞 K)ˣ) : K))]

private lemma unitExponent_pos (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    0 < unitExponent K p := by
  unfold unitExponent
  have hp : (p : 𝓞 K) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : Finite (𝓞 K ⧸ Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K))) := by
    have hbot : Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K)) ≠ ⊥ := by
      intro h
      exact hp (by simpa using Ideal.span_singleton_eq_bot.mp h)
    exact Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have : Finite (𝓞 K ⧸ Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K)))ˣ :=
    Finite.of_injective (fun u : (𝓞 K ⧸ Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K)))ˣ => u.val) (fun _ _ h => Units.ext h)
  exact Nat.card_pos

private lemma norm_one_sub_pow_le {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (σ : K →ₐ[ℚ] ℂ_[p]) (u : (𝓞 K)ˣ) :
    ‖(1 : ℂ_[p]) - σ (u : K) ^ unitExponent K p‖ ≤ ((p : ℝ)⁻¹) ^ 3 := by
  set I : Ideal (𝓞 K) := Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K))
  have hp : (p : 𝓞 K) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : Finite (𝓞 K ⧸ I) := by
    have hbot : I ≠ ⊥ := by
      intro h
      exact hp (by simpa [I] using Ideal.span_singleton_eq_bot.mp h)
    exact Ideal.finiteQuotientOfFreeOfNeBot I hbot
  have : Fintype (𝓞 K ⧸ I)ˣ := Fintype.ofFinite _
  let q : (𝓞 K ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom u
  have hq : q ^ unitExponent K p = 1 := by
    unfold unitExponent
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hmem : (1 : 𝓞 K) - (u : 𝓞 K) ^ unitExponent K p ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow]
    have : (Ideal.Quotient.mk I (u : 𝓞 K)) ^ unitExponent K p = 1 := by
      simpa [q] using congr_arg Units.val hq
    rw [this, sub_self]
  rcases Ideal.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have hcast : (1 : ℂ_[p]) - σ (u : K) ^ unitExponent K p = (p : ℂ_[p]) ^ 3 * σ (a : K) := by
    have h1 : (1 : K) - ((u : 𝓞 K) : K) ^ unitExponent K p = (p : K) ^ 3 * (a : K) := by
      exact_mod_cast ha
    simpa [map_sub, map_one, map_pow, map_mul] using congr_arg σ h1
  rw [hcast, norm_mul, norm_pow]
  have hint_a : IsIntegral ℤ (σ (a : K)) := by
    have ha' : IsIntegral ℤ a := RingOfIntegers.isIntegral a
    simpa using ha'.map ((σ.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K))
  have ha_le : ‖σ (a : K)‖ ≤ 1 := norm_le_one_of_isIntegral_int hint_a
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have hcoe : (p : ℂ_[p]) = ((algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])) : ℂ_[p]) := by simp
    rw [hcoe, UniformSpace.Completion.norm_coe, PadicAlgCl.norm_extends, Padic.norm_p]
  rw [hp_norm]
  calc ((p : ℝ)⁻¹) ^ 3 * ‖σ (a : K)‖
      ≤ ((p : ℝ)⁻¹) ^ 3 * 1 := mul_le_mul_of_nonneg_left ha_le (by positivity)
    _ = ((p : ℝ)⁻¹) ^ 3 := mul_one _

private lemma norm_natCast_inv_le {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    ‖(k : ℂ_[p])‖⁻¹ ≤ (k : ℝ) := by
  have hcoe : (k : ℂ_[p]) = ((algebraMap ℚ_[p] (PadicAlgCl p) (k : ℚ_[p])) : ℂ_[p]) := by simp
  rw [hcoe, UniformSpace.Completion.norm_coe, PadicAlgCl.norm_extends]
  have hnorm : ‖(k : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hk.ne')]
    simp [Padic.valuation_natCast]
  rw [hnorm, zpow_neg, inv_inv]
  have hdiv : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd hk hdiv
  exact_mod_cast hle

private lemma pow_eight_gt_succ (n : ℕ) (hn : 1 ≤ n) : 4 * (n + 1) ≤ 8 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have := ih (by omega)
      have : 8 ^ (m + 1) = 8 * 8 ^ m := by ring
      omega

private lemma norm_logTerm_tail_le {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
    (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 3) (n : ℕ) (hn : 1 ≤ n) :
    ‖logTerm p z n‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
  unfold logTerm
  rw [norm_div, div_eq_mul_inv, norm_pow]
  have hk_pos : 0 < n + 1 := Nat.succ_pos n
  have hinv := norm_natCast_inv_le (p := p) hk_pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) hp2
  have hz_pow : ‖z‖ ^ (n + 1) = ‖z‖ ^ n * ‖z‖ := by ring
  rw [hz_pow]
  have hzn : ‖z‖ ^ n ≤ ((8 : ℝ)⁻¹) ^ n := by
    have h1 : ‖z‖ ≤ (8 : ℝ)⁻¹ := by
      calc ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 3 := hz
        _ ≤ ((2 : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hpinv 3
        _ = (8 : ℝ)⁻¹ := by norm_num
    exact pow_le_pow_left₀ (norm_nonneg z) h1 n
  have hcoef : ((8 : ℝ)⁻¹) ^ n * ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
    have h8 : (4 * (n + 1) : ℝ) ≤ (8 : ℝ) ^ n := by exact_mod_cast pow_eight_gt_succ n hn
    rw [inv_pow]
    have hpos : (0 : ℝ) < (8 : ℝ) ^ n := by positivity
    rw [inv_mul_le_iff₀ hpos]
    push_cast at h8 ⊢
    linarith
  calc ‖z‖ ^ n * ‖z‖ * ‖((n + 1 : ℕ) : ℂ_[p])‖⁻¹
      = (‖z‖ ^ n * ‖((n + 1 : ℕ) : ℂ_[p])‖⁻¹) * ‖z‖ := by ring
    _ ≤ (((8 : ℝ)⁻¹) ^ n * ((n + 1 : ℕ) : ℝ)) * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
        exact mul_le_mul hzn hinv (by positivity) (by positivity)
    _ ≤ (1 / 4 : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg z)

private lemma summable_logTerm {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
    (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 3) : Summable (logTerm p z) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => ((1 / 4 : ℝ) ^ n) * (1 / 8))
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _)
  · intro n
    unfold logTerm
    rw [norm_div, div_eq_mul_inv, norm_pow]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) hp2
    have hzb : ‖z‖ ≤ 1 / 8 := by
      calc ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 3 := hz
        _ ≤ ((2 : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hpinv 3
        _ = 1 / 8 := by norm_num
    have hgeom : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ m ih =>
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast at ih ⊢
        calc (m : ℝ) + 1 + 1 ≤ (2 : ℝ) ^ m + 1 := by linarith
          _ ≤ (2 : ℝ) ^ m + (2 : ℝ) ^ m := by linarith
          _ = (2 : ℝ) ^ (m + 1) := by ring
    have hinv := norm_natCast_inv_le (p := p) (Nat.succ_pos n)
    calc ‖z‖ ^ (n + 1) * ‖((n + 1 : ℕ) : ℂ_[p])‖⁻¹
        ≤ (1 / 8 : ℝ) ^ (n + 1) * (n + 1 : ℝ) := by
          apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzb _) (by exact_mod_cast hinv) (by positivity) (by positivity)
      _ ≤ (1 / 8 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n := by
          apply mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (1 / 4 : ℝ) ^ n * (1 / 8) := by
          rw [pow_succ, show ((1 / 8 : ℝ) ^ n * (1 / 8)) * (2 : ℝ) ^ n = ((1 / 8 : ℝ) ^ n * (2 : ℝ) ^ n) * (1 / 8) by ring, ← mul_pow]
          norm_num

private lemma tsum_logTerm_eq_zero_iff {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
    (hz : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ 3) : (∑' n : ℕ, logTerm p z n) = 0 ↔ z = 0 := by
  constructor
  · intro hsum
    by_contra hz0
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hs := summable_logTerm hz
    rw [hs.tsum_eq_zero_add] at hsum
    have h0 : logTerm p z 0 = z := by simp [logTerm]
    rw [h0] at hsum
    have htail_eq : ∑' n : ℕ, logTerm p z (n + 1) = -z := eq_neg_of_add_eq_zero_right hsum
    have htail_norm : ‖∑' n : ℕ, logTerm p z (n + 1)‖ = ‖z‖ := by rw [htail_eq, norm_neg]
    have htail_le : ‖∑' n : ℕ, logTerm p z (n + 1)‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
      have hs_tail : Summable (fun n : ℕ => logTerm p z (n + 1)) := hs.comp_injective Nat.succ_injective
      apply IsUltrametricDist.norm_tsum_le_of_forall_le
      intro n
      exact norm_logTerm_tail_le hz (n + 1) (Nat.succ_pos n)
    linarith
  · intro hz0
    subst hz0
    simp [logTerm]

private lemma unitLog_one (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    unitLog K p 1 = 0 := by
  unfold unitLog
  simp [logTerm]

private lemma unitLog_unit_eq_zero_iff {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (σ : K →ₐ[ℚ] ℂ_[p]) (u : (𝓞 K)ˣ) :
    unitLog K p (σ (u : K)) = 0 ↔ u ^ unitExponent K p = 1 := by
  unfold unitLog
  have hm_pos : 0 < unitExponent K p := unitExponent_pos K p
  have hm_ne : (unitExponent K p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [div_eq_zero_iff]
  simp only [hm_ne, or_false, neg_eq_zero]
  have hz : ‖(1 : ℂ_[p]) - σ (u : K) ^ unitExponent K p‖ ≤ ((p : ℝ)⁻¹) ^ 3 :=
    norm_one_sub_pow_le σ u
  rw [tsum_logTerm_eq_zero_iff hz, sub_eq_zero, eq_comm]
  constructor
  · intro h
    have h' : σ (((u ^ unitExponent K p : (𝓞 K)ˣ) : 𝓞 K) : K) = σ 1 := by
      simpa [map_pow, map_one] using h
    have hk : (((u ^ unitExponent K p : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := σ.injective h'
    have ho : ((u ^ unitExponent K p : (𝓞 K)ˣ) : 𝓞 K) = 1 := by exact_mod_cast hk
    exact Units.ext ho
  · intro h
    have ho : (((u ^ unitExponent K p : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [h]; simp
    have hpow : (algebraMap (𝓞 K) K (u : 𝓞 K)) ^ unitExponent K p = 1 := by
      simpa [map_pow] using ho
    rw [← map_pow, hpow, map_one]

private theorem sol_main : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    0 < unitExponent K p ∧
    (∀ (σ : K →ₐ[ℚ] ℂ_[p]) (u : (𝓞 K)ˣ),
      ‖σ (u : K)‖ = 1 ∧
      Summable (logTerm p (1 - σ (u : K) ^ unitExponent K p)) ∧
      (unitLog K p (σ (u : K)) = 0 ↔ u ^ unitExponent K p = 1)) ∧
    ∀ (ι : ℝ → ℂ_[p]), ι 1 = 1 →
      let A := regulatorMatrix K p (unitLog K p)
      let B := regulatorMatrix K p (fun x => unitLog K p (ι ‖x‖))
      B = 0 ∧ B.rank = 0 ∧ (B.rank < A.rank ↔ 0 < NumberField.Units.rank K) := by
  intro K _ _ p _
  have hm_pos : 0 < unitExponent K p := unitExponent_pos K p
  refine ⟨hm_pos, ?_, ?_⟩
  · intro σ u
    refine ⟨norm_unit_eq_one σ u, ?_, unitLog_unit_eq_zero_iff σ u⟩
    exact summable_logTerm (norm_one_sub_pow_le σ u)
  · intro ι hι
    dsimp only
    set A := regulatorMatrix K p (unitLog K p)
    set B := regulatorMatrix K p (fun x => unitLog K p (ι ‖x‖))
    have hB0 : B = 0 := by
      ext σ i
      simp only [B, regulatorMatrix, Matrix.of_apply, Matrix.zero_apply]
      rw [norm_unit_eq_one σ (NumberField.Units.fundSystem K i), hι, unitLog_one]
    have hBrank : B.rank = 0 := by rw [hB0, Matrix.rank_zero]
    refine ⟨hB0, hBrank, ?_⟩
    rw [hBrank]
    constructor
    · intro hpos
      by_contra h0
      have hr0 : NumberField.Units.rank K = 0 := by omega
      have hA0 : A = 0 := by
        ext σ i
        exact absurd i.isLt (by omega)
      rw [hA0, Matrix.rank_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro hrpos
      have : Algebra.IsAlgebraic ℚ K := inferInstance
      have hσ_exists : Nonempty (K →ₐ[ℚ] ℂ_[p]) := by
        exact ⟨IsAlgClosed.lift (M := ℂ_[p])⟩
      rcases hσ_exists with ⟨σ⟩
      let i0 : Fin (NumberField.Units.rank K) := ⟨0, hrpos⟩
      have hne : A σ i0 ≠ 0 := by
        simp only [A, regulatorMatrix, Matrix.of_apply]
        intro hzero
        have hpow1 : (NumberField.Units.fundSystem K i0) ^ unitExponent K p = 1 :=
          (unitLog_unit_eq_zero_iff σ (NumberField.Units.fundSystem K i0)).mp hzero
        have huniq := NumberField.Units.exist_unique_eq_mul_prod K 1
        have h1 : (1 : (𝓞 K)ˣ) = ((⟨1, Subgroup.one_mem _⟩ : NumberField.Units.torsion K) : (𝓞 K)ˣ) *
            ∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^ (0 : ℤ) := by simp
        have h2 : (1 : (𝓞 K)ˣ) = ((⟨1, Subgroup.one_mem _⟩ : NumberField.Units.torsion K) : (𝓞 K)ˣ) *
            ∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^
              (if i = i0 then (unitExponent K p : ℤ) else 0) := by
          have hp : ∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^
              (if i = i0 then (unitExponent K p : ℤ) else 0) =
              ∏ i : Fin (NumberField.Units.rank K), if i = i0 then (NumberField.Units.fundSystem K i) ^ (unitExponent K p : ℤ) else 1 := by
            apply Finset.prod_congr rfl
            intro i _
            split_ifs <;> simp
          rw [hp, Finset.prod_ite_eq' Finset.univ i0]
          simp [zpow_natCast, hpow1]
        have heq_pair := huniq.unique (y₁ := (⟨1, Subgroup.one_mem _⟩, fun i => if i = i0 then (unitExponent K p : ℤ) else 0))
          (y₂ := (⟨1, Subgroup.one_mem _⟩, fun _ => 0)) h2 h1
        have hm0 : (unitExponent K p : ℤ) = 0 := by
          have := congr_fun (congr_arg Prod.snd heq_pair) i0
          simpa using this
        exact hm_pos.ne' (by exact_mod_cast hm0)
      have hne_zero_map : Matrix.toLin' A ≠ 0 := by
        intro h0
        apply hne
        have := congr_arg (fun f => f (Pi.single i0 1) σ) h0
        simpa [Matrix.toLin'_apply] using this
      exact Nat.pos_of_ne_zero fun hr0 => hne_zero_map (by
        have hbot : LinearMap.range (Matrix.toLin' A) = ⊥ :=
          Submodule.finrank_eq_zero.mp hr0
        apply LinearMap.ext
        intro v
        have hm : Matrix.toLin' A v ∈ LinearMap.range (Matrix.toLin' A) := ⟨v, rfl⟩
        rw [hbot] at hm
        exact (Submodule.mem_bot ℂ_[p]).mp hm)

end OMA.S_mo_247089_c2

theorem OMA.solution : type_of% @OMA.S_mo_247089_c2.main :=
  OMA.S_mo_247089_c2.sol_main
