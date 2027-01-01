import OMAStatements.S_arxiv_2203_02477_c2

namespace Arxiv220302477C2

open Polynomial OMA.S_arxiv_2203_02477_c2

private lemma jet_apply {K : Type*} [Field K] (n : ℕ) (x : K) (d : ℕ) (p : Bounded K n) :
    jet n x d p = ((derivative^[d]) p.1).eval x := by
  unfold jet
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, leval_apply]
  have hpow : ∀ (k : ℕ) (q : K[X]), ((derivative ^ k) : K[X] →ₗ[K] K[X]) q = (derivative^[k]) q := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
  rw [hpow]

private lemma mem_degreeLT_iff_natDegree_le {K : Type*} [Field K] {n : ℕ} {f : K[X]} :
    f ∈ degreeLT K (n + 1) ↔ f = 0 ∨ f.natDegree ≤ n := by
  rw [mem_degreeLT]
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      rw [degree_eq_natDegree hf] at h
      exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h)
  · rintro (rfl | h)
    · simp
    · by_cases hf : f = 0
      · simp [hf]
      · rw [degree_eq_natDegree hf]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h)

private lemma natDegree_eq_of_bounded_coeff {K : Type*} [Field K] {n : ℕ}
    (p : Bounded K n) (hc : p.1.coeff n ≠ 0) : p.1.natDegree = n ∧ p.1 ≠ 0 := by
  have hpne : p.1 ≠ 0 := by
    intro h0; simp [h0] at hc
  have hle : p.1.natDegree ≤ n := by
    rcases mem_degreeLT_iff_natDegree_le.mp p.2 with h0 | hle
    · exact absurd h0 hpne
    · exact hle
  have hge : n ≤ p.1.natDegree := le_natDegree_of_ne_zero hc
  exact ⟨le_antisymm hle hge, hpne⟩

private lemma coeff_iterate_deriv {K : Type*} [Field K] (d : ℕ) (f : K[X]) (k : ℕ) :
    ((derivative^[d]) f).coeff k = ((k + d).descFactorial d : K) * f.coeff (k + d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih (k + 1)]
    have hidx : k + 1 + d = k + (d + 1) := by omega
    rw [hidx]
    have hdesc : (k + (d + 1)).descFactorial (d + 1) = (k + 1) * (k + (d + 1)).descFactorial d := by
      have h := Nat.descFactorial_succ (k + (d + 1)) d
      have hsub : k + (d + 1) - d = k + 1 := by omega
      rwa [hsub] at h
    rw [hdesc, Nat.cast_mul]
    push_cast
    ring

private lemma iterate_deriv_ne_zero {K : Type*} [Field K] [CharZero K] {n j : ℕ}
    {f : K[X]} (hd : f.natDegree = n) (hf : f ≠ 0) (hj : j ≤ n) :
    (derivative^[j]) f ≠ 0 := by
  intro h0
  have hc : ((derivative^[j]) f).coeff (n - j) = 0 := by simp [h0]
  rw [coeff_iterate_deriv, Nat.sub_add_cancel hj] at hc
  have hdesc_pos : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr hj
  have hdesc_ne : (n.descFactorial j : K) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_pos.ne'
  have hlc : f.coeff n ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr hf
  exact (mul_ne_zero hdesc_ne hlc) hc

private lemma iterate_deriv_comp_affine {K : Type*} [Field K] (r s : K) (d : ℕ) (f : K[X]) :
    (derivative^[d]) (f.comp (C r * X + C s)) =
      C (r ^ d) * ((derivative^[d]) f).comp (C r * X + C s) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, derivative_C, add_zero,
      ← Function.iterate_succ_apply' derivative d f, pow_succ]
    simp only [map_mul]
    ring

private lemma eval_iterate_deriv_eq_coeff {K : Type*} [Field K] (a : K) (t : ℕ) (g : K[X]) :
    ((derivative^[t]) g).eval a = (t.factorial : K) * (g.comp (X + C a)).coeff t := by
  have h1 := iterate_deriv_comp_affine (1 : K) a t g
  simp only [map_one, one_mul, one_pow] at h1
  have h2 := congrArg (eval 0) h1
  simp only [eval_comp, eval_add, eval_X, eval_C, zero_add] at h2
  rw [← h2, ← coeff_zero_eq_eval_zero, coeff_iterate_deriv, zero_add, Nat.descFactorial_self]

private lemma rootMultiplicity_eq_iff' {K : Type*} [Field K] {h : K[X]} (hh : h ≠ 0)
    (a : K) (k : ℕ) :
    h.rootMultiplicity a = k ↔ (X - C a) ^ k ∣ h ∧ ¬ (X - C a) ^ (k + 1) ∣ h := by
  rw [Nat.eq_iff_le_and_ge, and_comm, le_rootMultiplicity_iff hh, ← not_lt,
    Nat.lt_iff_add_one_le, le_rootMultiplicity_iff hh]

private lemma dvd_X_pow_iff_coeff {K : Type*} [Field K] (h : K[X]) (k : ℕ) :
    X ^ k ∣ h ↔ ∀ t < k, h.coeff t = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ t ht
    rw [coeff_X_pow_mul']
    simp [Nat.not_le.mpr ht]
  · intro hzero
    induction k generalizing h with
    | zero => simp
    | succ k ih =>
      have h0 : h.coeff 0 = 0 := hzero 0 (Nat.zero_lt_succ k)
      have hXh : X ∣ h := by
        rw [X_dvd_iff]; exact h0
      rcases hXh with ⟨q, rfl⟩
      have hq : X ^ k ∣ q := ih q (fun t ht => by
        have := hzero (t + 1) (Nat.succ_lt_succ ht)
        simpa [coeff_X_mul] using this)
      rcases hq with ⟨w, rfl⟩
      exact ⟨w, by ring⟩

private lemma rootMultiplicity_zero_eq_iff {K : Type*} [Field K] {h : K[X]} (hh : h ≠ 0) (k : ℕ) :
    h.rootMultiplicity 0 = k ↔ (∀ t < k, h.coeff t = 0) ∧ h.coeff k ≠ 0 := by
  rw [rootMultiplicity_eq_iff' hh, map_zero, sub_zero]
  simp only [dvd_X_pow_iff_coeff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro hk
    apply h2
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact h1 t hlt
    · exact hk
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 (h3 k (Nat.lt_succ_self k))⟩

private lemma affine_comp_inv {K : Type*} [Field K] {r s : K} (hr : r ≠ 0) :
    (C r * X + C s).comp (C r⁻¹ * (X - C s)) = X := by
  simp only [add_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hr, C_1, one_mul]
  ring

private lemma rootMultiplicity_comp_affine {K : Type*} [Field K] {r s : K} (hr : r ≠ 0)
    (g : K[X]) (y : K) :
    (g.comp (C r * X + C s)).rootMultiplicity y = g.rootMultiplicity (r * y + s) := by
  have hdvd : ∀ (k : ℕ), (X - C y) ^ k ∣ g.comp (C r * X + C s) ↔
      (X - C (r * y + s)) ^ k ∣ g := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      have hcomp := congrArg (fun p : K[X] => p.comp (C r⁻¹ * (X - C s))) hq
      have hlin : (X - C y).comp (C r⁻¹ * (X - C s)) = C r⁻¹ * (X - C (r * y + s)) := by
        simp only [sub_comp, X_comp, C_comp, map_add, map_mul]
        have hrr : C r⁻¹ * C r = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hr, C_1]
        have hterm : C r⁻¹ * (C r * C y) = C y := by rw [← mul_assoc, hrr, one_mul]
        calc C r⁻¹ * (X - C s) - C y
            = C r⁻¹ * X - C r⁻¹ * C s - C r⁻¹ * (C r * C y) := by rw [hterm]; ring
          _ = C r⁻¹ * (X - (C r * C y + C s)) := by ring
      rw [comp_assoc, affine_comp_inv hr, comp_X, mul_comp, pow_comp, hlin, mul_pow] at hcomp
      exact ⟨C (r⁻¹ ^ k) * q.comp (C r⁻¹ * (X - C s)), by
        rw [hcomp, ← C_pow]; ring⟩
    · rintro ⟨q, hq⟩
      have hcomp := congrArg (fun p : K[X] => p.comp (C r * X + C s)) hq
      have hlin : (X - C (r * y + s)).comp (C r * X + C s) = C r * (X - C y) := by
        rw [show C (r * y + s) = C r * C y + C s by simp only [map_add, map_mul]]
        simp only [sub_comp, add_comp, mul_comp, X_comp, C_comp]
        ring
      rw [mul_comp, pow_comp, hlin, mul_pow] at hcomp
      exact ⟨C (r ^ k) * q.comp (C r * X + C s), by
        rw [hcomp, ← C_pow]; ring⟩
  by_cases hg : g = 0
  · simp [hg]
  · have hg' : g.comp (C r * X + C s) ≠ 0 := by
      intro h0
      have hcomp := congrArg (fun p : K[X] => p.comp (C r⁻¹ * (X - C s))) h0
      rw [comp_assoc, affine_comp_inv hr, comp_X, zero_comp] at hcomp
      exact hg hcomp
    set k := g.rootMultiplicity (r * y + s)
    have hk := (rootMultiplicity_eq_iff' hg (r * y + s) k).mp rfl
    exact (rootMultiplicity_eq_iff' hg' y k).mpr
      ⟨(hdvd k).mpr hk.1, fun h => hk.2 ((hdvd (k + 1)).mp h)⟩

private lemma rootMultiplicity_eq_of_iter_deriv {K : Type*} [Field K] [CharZero K]
    {g : K[X]} (hg : g ≠ 0) (a : K) (k : ℕ) :
    g.rootMultiplicity a = k ↔
      (∀ t < k, ((derivative^[t]) g).eval a = 0) ∧ ((derivative^[k]) g).eval a ≠ 0 := by
  have hshift : g.rootMultiplicity a = (g.comp (X + C a)).rootMultiplicity 0 := by
    have h := rootMultiplicity_comp_affine (r := (1 : K)) (s := a) one_ne_zero g 0
    simpa only [map_one, one_mul, mul_zero, zero_add] using h.symm
  have hne : g.comp (X + C a) ≠ 0 := by
    intro h0
    have := congrArg (fun p : K[X] => p.comp (X - C a)) h0
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at this
    exact hg this
  rw [hshift, rootMultiplicity_zero_eq_iff hne k]
  have hfac : ∀ t : ℕ, (t.factorial : K) ≠ 0 :=
    fun t => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [eval_iterate_deriv_eq_coeff, h1 t ht, mul_zero]
    · rw [eval_iterate_deriv_eq_coeff]
      exact mul_ne_zero (hfac k) h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · have := h1 t ht
      rw [eval_iterate_deriv_eq_coeff] at this
      exact (mul_eq_zero.mp this).resolve_left (hfac t)
    · intro hk
      apply h2
      rw [eval_iterate_deriv_eq_coeff, hk, mul_zero]

private lemma rootMultiplicity_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (g : K[X]) (a : K) :
    (C c * g).rootMultiplicity a = g.rootMultiplicity a := by
  by_cases hg : g = 0
  · simp [hg]
  · have hcg : C c * g ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hg
    have hdvd : ∀ k : ℕ, (X - C a) ^ k ∣ C c * g ↔ (X - C a) ^ k ∣ g := by
      intro k
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨C c⁻¹ * q, by
          calc g = C c⁻¹ * (C c * g) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
            _ = C c⁻¹ * ((X - C a) ^ k * q) := by rw [hq]
            _ = (X - C a) ^ k * (C c⁻¹ * q) := by ring⟩
      · rintro ⟨q, hq⟩
        exact ⟨C c * q, by rw [hq]; ring⟩
    set k := g.rootMultiplicity a
    have hk := (rootMultiplicity_eq_iff' hg a k).mp rfl
    exact (rootMultiplicity_eq_iff' hcg a k).mpr
      ⟨(hdvd k).mpr hk.1, fun h => hk.2 ((hdvd (k + 1)).mp h)⟩

private lemma exists_mem_notMem_biUnion {K : Type*} [Field K] [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} (s : Finset ι)
    (W : ι → Submodule K V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases ih (fun i hi => hW i (Finset.mem_insert_of_mem hi)) with ⟨v, hv⟩
    by_cases hva : v ∈ W a
    · have hWa : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s)
      have hex : ∃ u : V, u ∉ W a := by
        by_contra h
        push Not at h
        exact hWa (eq_top_iff.mpr (fun x _ => h x))
      rcases hex with ⟨u, hu⟩
      have hbad : ∀ i ∈ insert a s, (Set.Finite {t : K | v + t • u ∈ W i}) := by
        intro i hi
        by_cases hia : i = a
        · subst hia
          refine Set.Subsingleton.finite (fun t₁ ht₁ t₂ ht₂ => ?_)
          by_contra hne
          have hdiff : (t₁ - t₂) • u ∈ W i := by
            have := (W i).sub_mem ht₁ ht₂
            simpa [sub_smul] using this
          have hu' : u ∈ W i := by
            have := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hu hu'
        · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
          refine Set.Subsingleton.finite (fun t₁ ht₁ t₂ ht₂ => ?_)
          by_contra hne
          have hdiff : (t₁ - t₂) • u ∈ W i := by
            have := (W i).sub_mem ht₁ ht₂
            simpa [sub_smul] using this
          have hu' : u ∈ W i := by
            have := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          have hv' : v ∈ W i := by
            have := (W i).sub_mem ht₁ ((W i).smul_mem t₁ hu')
            simpa using this
          exact hv i his hv'
      have hfin : (⋃ i ∈ insert a s, {t : K | v + t • u ∈ W i}).Finite :=
        (insert a s).finite_toSet.biUnion hbad
      rcases Set.Infinite.exists_notMem_finite Set.infinite_univ hfin with ⟨t, _, ht⟩
      refine ⟨v + t • u, fun i hi hmem => ht ?_⟩
      exact Set.mem_biUnion hi hmem
    · exact ⟨v, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hva
        · exact hv i his⟩

private lemma realizable_iff_rankTest {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (x : Fin m → K) (M : Fin m → Fin (n + 1) → ℕ) :
    Realizable x M ↔ RankTest x M := by
  have hmem_zero : ∀ p : Bounded K n, p ∈ zeroSpace x M ↔
      ∀ i j (t : ℕ), t < M i j → ((derivative^[j.val + t]) p.1).eval (x i) = 0 := by
    intro p
    unfold zeroSpace
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, jet_apply]
    constructor
    · intro h i j t ht
      exact h i j ⟨t, ht⟩
    · intro h i j k
      exact h i j k.val k.isLt
  have hchar : ∀ p : Bounded K n,
      (p.1.coeff n ≠ 0 ∧ ∀ i j, ((derivative^[j.val]) p.1).rootMultiplicity (x i) = M i j) ↔
      p ∈ zeroSpace x M ∧ ∀ r, required x M r p ≠ 0 := by
    intro p
    constructor
    · rintro ⟨hc, hmult⟩
      obtain ⟨hdeg, hne⟩ := natDegree_eq_of_bounded_coeff p hc
      refine ⟨(hmem_zero p).mpr (fun i j t ht => ?_), fun r => ?_⟩
      · have hdj : (derivative^[j.val]) p.1 ≠ 0 :=
          iterate_deriv_ne_zero hdeg hne (Nat.lt_succ_iff.mp j.isLt)
        have := ((rootMultiplicity_eq_of_iter_deriv hdj (x i) (M i j)).mp (hmult i j)).1 t ht
        rwa [← Function.iterate_add_apply, add_comm] at this
      · cases r with
        | none =>
          simpa [required] using hc
        | some ij =>
          rcases ij with ⟨i, j⟩
          have hdj : (derivative^[j.val]) p.1 ≠ 0 :=
            iterate_deriv_ne_zero hdeg hne (Nat.lt_succ_iff.mp j.isLt)
          have := ((rootMultiplicity_eq_of_iter_deriv hdj (x i) (M i j)).mp (hmult i j)).2
          rw [← Function.iterate_add_apply, add_comm] at this
          simpa [required, jet_apply] using this
    · rintro ⟨hz, hreq⟩
      have hc : p.1.coeff n ≠ 0 := by
        simpa [required] using hreq none
      obtain ⟨hdeg, hne⟩ := natDegree_eq_of_bounded_coeff p hc
      refine ⟨hc, fun i j => ?_⟩
      have hdj : (derivative^[j.val]) p.1 ≠ 0 :=
        iterate_deriv_ne_zero hdeg hne (Nat.lt_succ_iff.mp j.isLt)
      refine (rootMultiplicity_eq_of_iter_deriv hdj (x i) (M i j)).mpr ⟨fun t ht => ?_, ?_⟩
      · rw [← Function.iterate_add_apply, add_comm]
        exact (hmem_zero p).mp hz i j t ht
      · rw [← Function.iterate_add_apply, add_comm]
        have := hreq (some (i, j))
        simpa [required, jet_apply] using this
  constructor
  · rintro ⟨p, hp⟩ r
    obtain ⟨hz, hreq⟩ := (hchar p).mp hp
    have hlt : zeroSpace x M ⊓ LinearMap.ker (required x M r) < zeroSpace x M := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hmem : p ∈ zeroSpace x M ⊓ LinearMap.ker (required x M r) := by
        rwa [heq]
      exact hreq r (LinearMap.mem_ker.mp hmem.2)
    exact Submodule.finrank_lt_finrank_of_lt hlt
  · intro hrt
    let Z := zeroSpace x M
    let W : Option (Fin m × Fin (n + 1)) → Submodule K ↥Z :=
      fun r => (LinearMap.ker (required x M r)).comap Z.subtype
    let s : Finset (Option (Fin m × Fin (n + 1))) := Finset.univ
    have hW : ∀ r ∈ s, W r ≠ ⊤ := by
      intro r _ htop
      have hle : Z ≤ LinearMap.ker (required x M r) := by
        intro v hv
        have : (⟨v, hv⟩ : ↥Z) ∈ W r := by simp [htop]
        exact this
      have heq : Z ⊓ LinearMap.ker (required x M r) = Z := inf_of_le_left hle
      have := hrt r
      change Module.finrank K ↥(Z ⊓ LinearMap.ker (required x M r)) < Module.finrank K ↥Z at this
      rw [heq] at this
      exact lt_irrefl _ this
    have hpick : ∃ v : ↥Z, ∀ r ∈ s, v ∉ W r :=
      @exists_mem_notMem_biUnion K _ _ (↥Z) _ _ (Option (Fin m × Fin (n + 1))) s W hW
    rcases hpick with ⟨⟨p, hpZ⟩, hp⟩
    refine ⟨p, (hchar p).mpr ⟨hpZ, fun r hr => ?_⟩⟩
    exact hp r (Finset.mem_univ r) hr

private lemma affine_comp_bounded {K : Type*} [Field K] {n : ℕ} (r s : K) (p : Bounded K n) :
    p.1.comp (C r * X + C s) ∈ degreeLT K (n + 1) ∧
    (p.1.comp (C r * X + C s)).coeff n = r ^ n * p.1.coeff n := by
  have hlin_deg : (C r * X + C s).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) ?_
    refine max_le ?_ (by simp)
    refine le_trans natDegree_mul_le ?_
    simp
  have hpow_coeff : ∀ k : ℕ, ((C r * X + C s) ^ k).coeff k = r ^ k := by
    intro k
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_pow,
        ← C_pow, coeff_C_mul, coeff_X_pow_self]
    · intro j hj hne
      have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      have hdeg : ((C r * X) ^ j * C s ^ (k - j) * (k.choose j : K[X])).natDegree < k := by
        refine lt_of_le_of_lt ?_ hlt
        rw [← C_pow, mul_pow, ← C_pow]
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_natCast, add_zero]
        refine le_trans natDegree_mul_le ?_
        simp only [natDegree_C, add_zero]
        exact le_trans natDegree_mul_le (by simp)
      exact coeff_eq_zero_of_natDegree_lt hdeg
    · intro h; simp at h
  have hle_n : (p.1.comp (C r * X + C s)).natDegree ≤ n := by
    have hp : p.1 = 0 ∨ p.1.natDegree ≤ n := mem_degreeLT_iff_natDegree_le.mp p.2
    rcases hp with h0 | hdeg
    · simp [h0]
    · refine le_trans natDegree_comp_le ?_
      nlinarith
  refine ⟨mem_degreeLT_iff_natDegree_le.mpr (Or.inr hle_n), ?_⟩
  have hexp : p.1 = ∑ k ∈ Finset.range (n + 1), C (p.1.coeff k) * X ^ k := by
    ext j
    rw [finsetSum_coeff]
    by_cases hj : j < n + 1
    · rw [Finset.sum_eq_single j]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro k _ hk; simp [coeff_C_mul, coeff_X_pow, hk.symm]
      · intro h; simp [hj] at h
    · have hp_lt : p.1.natDegree < j := by
        rcases mem_degreeLT_iff_natDegree_le.mp p.2 with h0 | hdeg
        · simp [h0] at hj ⊢; omega
        · omega
      have h0 : p.1.coeff j = 0 := coeff_eq_zero_of_natDegree_lt hp_lt
      rw [h0, eq_comm]
      apply Finset.sum_eq_zero
      intro k hk
      have : k ≠ j := by have := Finset.mem_range.mp hk; omega
      simp [coeff_C_mul, coeff_X_pow, this.symm]
  conv_lhs => rw [hexp]
  rw [sum_comp, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, hpow_coeff n, mul_comm]
  · intro k hk hne
    have hlt : k < n := by have := Finset.mem_range.mp hk; omega
    have hd : ((C r * X + C s) ^ k).natDegree < n :=
      lt_of_le_of_lt (le_trans natDegree_pow_le (by nlinarith)) hlt
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  · intro h; simp at h

private lemma realizable_affine_iff {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (r s : K) (hr : r ≠ 0) (x y : Fin m → K) (M : Fin m → Fin (n + 1) → ℕ)
    (hxy : ∀ i, x i = r * y i + s) :
    Realizable x M ↔ Realizable y M := by
  have fwd : ∀ (r s : K) (_ : r ≠ 0) (x y : Fin m → K),
      (∀ i, x i = r * y i + s) → Realizable x M → Realizable y M := by
    rintro r s hr x y hxy ⟨p, hc, hmult⟩
    obtain ⟨hmem, hcoeff⟩ := affine_comp_bounded r s p
    refine ⟨⟨p.1.comp (C r * X + C s), hmem⟩, ?_, fun i j => ?_⟩
    · rw [hcoeff]; exact mul_ne_zero (pow_ne_zero n hr) hc
    · rw [iterate_deriv_comp_affine, rootMultiplicity_C_mul (pow_ne_zero j.val hr),
        rootMultiplicity_comp_affine hr, ← hxy i, hmult i j]
  refine ⟨fwd r s hr x y hxy, fwd r⁻¹ (-r⁻¹ * s) (inv_ne_zero hr) y x (fun i => ?_)⟩
  rw [hxy i]
  field_simp [hr]
  ring

private lemma realizable_normalize_two {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (hm : 2 ≤ m) (M : Fin m → Fin (n + 1) → ℕ) :
    (∃ x : Fin m → K, Function.Injective x ∧ Realizable x M) ↔
      ∃ x : Fin m → K, Function.Injective x ∧
        x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 1 ∧ Realizable x M := by
  constructor
  · rintro ⟨x, hxin, hreal⟩
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let r := x i1 - x i0
    have hr : r ≠ 0 := sub_ne_zero.mpr (fun h => h01 (hxin h.symm))
    let y : Fin m → K := fun i => r⁻¹ * (x i - x i0)
    have hxy : ∀ i, x i = r * y i + x i0 := fun i => by
      dsimp [y]; field_simp [hr]; ring
    have hyin : Function.Injective y := fun a b hab => by
      apply hxin
      rw [hxy a, hxy b, hab]
    have hy0 : y i0 = 0 := by dsimp [y]; simp
    have hy1 : y i1 = 1 := by dsimp [y, r]; exact inv_mul_cancel₀ hr
    exact ⟨y, hyin, hy0, hy1, (realizable_affine_iff r (x i0) hr x y M hxy).mp hreal⟩
  · rintro ⟨x, hxin, _, _, hreal⟩
    exact ⟨x, hxin, hreal⟩

private lemma realizable_two_iff_01 {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Fin 2 → Fin (n + 1) → ℕ) :
    (∃ x : Fin 2 → K, Function.Injective x ∧ Realizable x M) ↔
      Realizable (![0, 1] : Fin 2 → K) M := by
  rw [realizable_normalize_two (by omega : 2 ≤ 2) M]
  constructor
  · rintro ⟨x, _, h0, h1, hreal⟩
    have hx : x = (![0, 1] : Fin 2 → K) := by
      ext i; fin_cases i
      · exact h0
      · exact h1
    rwa [← hx]
  · intro hreal
    refine ⟨![0, 1], fun a b hab => ?_, rfl, rfl, hreal⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma realizable_truncate {K : Type*} [Field K] [CharZero K] {m n ℓ : ℕ}
    (x : Fin m → K) (M : Fin m → Fin (n + ℓ + 1) → ℕ) :
    Realizable x M → Realizable x (truncate ℓ M) := by
  rintro ⟨p, hc, hmult⟩
  obtain ⟨hdeg, _⟩ := natDegree_eq_of_bounded_coeff p hc
  have hqdeg : ((derivative^[ℓ]) p.1).natDegree ≤ n := by
    have h := natDegree_iterate_derivative p.1 ℓ
    omega
  have hqmem : (derivative^[ℓ]) p.1 ∈ degreeLT K (n + 1) :=
    mem_degreeLT_iff_natDegree_le.mpr (Or.inr hqdeg)
  have hqcoeff : ((derivative^[ℓ]) p.1).coeff n ≠ 0 := by
    rw [coeff_iterate_deriv]
    have hpos : 0 < (n + ℓ).descFactorial ℓ := Nat.descFactorial_pos.mpr (by omega)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hc
  refine ⟨⟨(derivative^[ℓ]) p.1, hqmem⟩, hqcoeff, fun i j => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hmult i ⟨j.val + ℓ, by omega⟩

private lemma monic_of_realizable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    {x : Fin m → K} {M : Fin m → Fin (n + 1) → ℕ} (h : Realizable x M) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = n ∧
      ∀ i j, ((derivative^[j.val]) f).rootMultiplicity (x i) = M i j := by
  rcases h with ⟨p, hc, hmult⟩
  obtain ⟨hdeg, _⟩ := natDegree_eq_of_bounded_coeff p hc
  let f : K[X] := C (p.1.coeff n)⁻¹ * p.1
  have hfc : f.coeff n = 1 := by
    simp [f, coeff_C_mul, inv_mul_cancel₀ hc]
  have hfdeg : f.natDegree = n := by
    have hle : f.natDegree ≤ n := le_trans (natDegree_C_mul_le _ _) hdeg.le
    exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hfc]; exact one_ne_zero))
  have hfmon : f.Monic := by
    rw [Monic, leadingCoeff, hfdeg, hfc]
  refine ⟨f, hfmon, hfdeg, fun i j => ?_⟩
  have hiter : ∀ k : ℕ, (derivative^[k]) f = C (p.1.coeff n)⁻¹ * (derivative^[k]) p.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add,
        ← Function.iterate_succ_apply' derivative k p.1]
  rw [hiter j.val, rootMultiplicity_C_mul (inv_ne_zero hc), hmult i j]

private lemma realizable_of_monic {K : Type*} [Field K] {m n : ℕ}
    {x : Fin m → K} {M : Fin m → Fin (n + 1) → ℕ} {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = n)
    (hmult : ∀ i j, ((derivative^[j.val]) f).rootMultiplicity (x i) = M i j) :
    Realizable x M := by
  refine ⟨⟨f, mem_degreeLT_iff_natDegree_le.mpr (Or.inr hfdeg.le)⟩, ?_, hmult⟩
  change f.coeff n ≠ 0
  have : f.coeff n = 1 := by rw [← hfdeg]; exact hfmon.leadingCoeff
  rw [this]
  exact one_ne_zero

private lemma eval_iter_deriv_deg3 {K : Type*} [Field K] (a2 a1 a0 t : K) :
    ((derivative^[0]) (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      t ^ 3 + a2 * t ^ 2 + a1 * t + a0 ∧
    ((derivative^[1]) (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      3 * t ^ 2 + 2 * a2 * t + a1 ∧
    ((derivative^[2]) (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      6 * t + 2 * a2 ∧
    ((derivative^[3]) (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t = 6 := by
  have h1 : derivative (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0) =
      3 * X ^ 2 + C (2 * a2) * X + C a1 := by
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, derivative_mul,
      zero_mul, zero_add, mul_one, add_zero, map_mul, Nat.cast_ofNat, C_ofNat]
    ring
  have h2 : derivative (derivative (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)) =
      6 * X + C (2 * a2) := by
    rw [h1]
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, C_ofNat]
    ring
  have h3 : derivative (derivative (derivative (X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0))) =
      6 := by
    rw [h2]
    simp only [derivative_add, derivative_X, derivative_C, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, mul_one, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [Function.iterate_one, h1]; simp
  · change (derivative (derivative _)).eval t = _; rw [h2]; simp
  · change (derivative (derivative (derivative _))).eval t = _; rw [h3]; simp

private lemma not_realizable_forbidden {K : Type*} [Field K] [CharZero K]
    (x : Fin 2 → K) (hx : Function.Injective x) : ¬ Realizable x forbidden := by
  intro h
  have h01 : Realizable (![0, 1] : Fin 2 → K) forbidden :=
    (realizable_two_iff_01 forbidden).mp ⟨x, hx, h⟩
  obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable h01
  have hfeq : f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    ext j
    have hcoeff3 : f.coeff 3 = 1 := by rw [← hfdeg]; exact hfmon.leadingCoeff
    match j with
    | 0 => simp [coeff_X_pow]
    | 1 => simp [coeff_X_pow, coeff_C_mul]
    | 2 => simp [coeff_X_pow, coeff_C_mul]
    | 3 => simp [coeff_X_pow, coeff_C_mul, hcoeff3]
    | j + 4 =>
      have : f.coeff (j + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow]
  set a2 := f.coeff 2; set a1 := f.coeff 1; set a0 := f.coeff 0
  have hd := fun t => eval_iter_deriv_deg3 a2 a1 a0 t
  have hne : ∀ j ≤ 3, (derivative^[j]) f ≠ 0 :=
    fun j hj => iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
  have hm00 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) 0 2).mp (hmult 0 0)
  have hm10 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) 1 1).mp (hmult 1 0)
  have hm12 := (rootMultiplicity_eq_of_iter_deriv (hne 2 (by omega)) 1 1).mp (hmult 1 2)
  have e0 : a0 = 0 := by
    have := hm00.1 0 (by omega)
    rw [hfeq] at this; simp only [Function.iterate_zero, id_eq] at this
    have h0 := (hd 0).1; simp only [Function.iterate_zero, id_eq] at h0
    linear_combination this - h0
  have e1 : a1 = 0 := by
    have := hm00.1 1 (by omega)
    rw [hfeq] at this; simp only [Function.iterate_zero, id_eq] at this
    linear_combination this - (hd 0).2.1
  have e2 : 1 + a2 + a1 + a0 = 0 := by
    have := hm10.1 0 (by omega)
    rw [hfeq] at this; simp only [Function.iterate_zero, id_eq] at this
    have h0 := (hd 1).1; simp only [Function.iterate_zero, id_eq] at h0
    linear_combination this - h0
  have e3 : 6 + 2 * a2 = 0 := by
    have := hm12.1 0 (by omega)
    rw [hfeq] at this; simp only [Function.iterate_zero, id_eq] at this
    linear_combination this - (hd 1).2.2.1
  have h4 : (4 : K) = 0 := by linear_combination e3 - 2 * e2 + 2 * e1 + 2 * e0
  norm_num at h4

private lemma admissible_forbiddenExt (ℓ : ℕ) : Admissible (forbiddenExt ℓ) := by
  constructor
  · intro i j hpos
    fin_cases i
    · change 0 < ℓ + 2 - j.val at hpos
      change (ℓ + 2 - (j.val + 1)) + 1 = ℓ + 2 - j.val
      omega
    · change 0 < (if j.val = ℓ then 1 else if j.val = ℓ + 2 then 1 else 0) at hpos
      change (if j.val + 1 = ℓ then 1 else if j.val + 1 = ℓ + 2 then 1 else 0) + 1 =
        (if j.val = ℓ then 1 else if j.val = ℓ + 2 then 1 else 0)
      split_ifs at hpos ⊢ <;> omega
  · intro j
    simp only [Fin.sum_univ_two]
    change (ℓ + 2 - j.val) + (if j.val = ℓ then 1 else if j.val = ℓ + 2 then 1 else 0) ≤
      (3 + ℓ) - j.val
    split_ifs <;> omega

private lemma truncate_forbiddenExt (ℓ : ℕ) : truncate ℓ (forbiddenExt ℓ) = forbidden := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [truncate, forbiddenExt, forbidden] <;> omega

private lemma coeff_X_pow_mul_X_sub_one_pow {K : Type*} [Field K] (p q k : ℕ) :
    (X ^ p * (X - 1 : K[X]) ^ q).coeff k =
      if p ≤ k ∧ k ≤ p + q then (q.choose (k - p) : K) * (-1 : K) ^ (p + q - k) else 0 := by
  have hexp : (X - 1 : K[X]) ^ q =
      ∑ t ∈ Finset.range (q + 1), C ((q.choose t : K) * (-1 : K) ^ (q - t)) * X ^ t := by
    rw [sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro t _
    have hneg : (-1 : K[X]) ^ (q - t) = C ((-1 : K) ^ (q - t)) := by
      rw [← C_1, ← C_neg, ← C_pow]
    rw [hneg, ← C_eq_natCast]
    simp only [map_mul]
    ring
  rw [hexp, Finset.mul_sum, finsetSum_coeff]
  by_cases h : p ≤ k ∧ k ≤ p + q
  · simp only [h, and_self, ite_true]
    rw [Finset.sum_eq_single (k - p)]
    · have : X ^ p * (C ((q.choose (k - p) : K) * (-1 : K) ^ (q - (k - p))) * X ^ (k - p)) =
          C ((q.choose (k - p) : K) * (-1 : K) ^ (q - (k - p))) * X ^ k := by
        rw [← mul_assoc, mul_comm (X ^ p), mul_assoc, ← pow_add, Nat.add_sub_cancel' h.1]
      rw [this, coeff_C_mul, coeff_X_pow_self, mul_one]
      have hsub : q - (k - p) = p + q - k := by omega
      rw [hsub]
    · intro t _ hne
      have : X ^ p * (C ((q.choose t : K) * (-1 : K) ^ (q - t)) * X ^ t) =
          C ((q.choose t : K) * (-1 : K) ^ (q - t)) * X ^ (p + t) := by ring
      rw [this, coeff_C_mul, coeff_X_pow]
      have : k ≠ p + t := by omega
      simp [this]
    · intro hnot
      simp only [Finset.mem_range] at hnot
      omega
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero
    intro t ht
    simp only [Finset.mem_range] at ht
    have : X ^ p * (C ((q.choose t : K) * (-1 : K) ^ (q - t)) * X ^ t) =
        C ((q.choose t : K) * (-1 : K) ^ (q - t)) * X ^ (p + t) := by ring
    rw [this, coeff_C_mul, coeff_X_pow]
    have : k ≠ p + t := by omega
    simp [this]

private lemma monic_deg_X_pow_X_sub_one_pow {K : Type*} [Field K] {n p q : ℕ} (hpq : p + q = n) :
    (X ^ p * (X - 1 : K[X]) ^ q).Monic ∧ (X ^ p * (X - 1 : K[X]) ^ q).natDegree = n := by
  have hx1 : (X - 1 : K[X]) = X - C 1 := by simp
  refine ⟨by rw [hx1]; exact (monic_X_pow p).mul ((monic_X_sub_C 1).pow q), ?_⟩
  rw [hx1, natDegree_mul (pow_ne_zero p X_ne_zero) (pow_ne_zero q (X_sub_C_ne_zero 1)),
    natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one, hpq]

private lemma rootMult_X_pow_X_sub_one_zero {K : Type*} [Field K] [CharZero K]
    {n p q : ℕ} (hpq : p + q = n) (j : Fin (n + 1)) :
    ((derivative^[j.val]) (X ^ p * (X - 1 : K[X]) ^ q)).rootMultiplicity 0 = p - j.val := by
  set f : K[X] := X ^ p * (X - 1 : K[X]) ^ q
  obtain ⟨hmon, hdeg⟩ := monic_deg_X_pow_X_sub_one_pow (K := K) hpq
  have hdj : (derivative^[j.val]) f ≠ 0 :=
    iterate_deriv_ne_zero hdeg hmon.ne_zero (Nat.lt_succ_iff.mp j.isLt)
  refine (rootMultiplicity_eq_of_iter_deriv hdj 0 (p - j.val)).mpr ⟨fun t ht => ?_, ?_⟩
  · rw [← Function.iterate_add_apply, eval_iterate_deriv_eq_coeff]
    simp only [C_0, add_zero, comp_X]
    rw [coeff_X_pow_mul_X_sub_one_pow]
    have : ¬ (p ≤ t + j.val ∧ t + j.val ≤ p + q) := by omega
    simp [this]
  · rw [← Function.iterate_add_apply, eval_iterate_deriv_eq_coeff]
    simp only [C_0, add_zero, comp_X]
    rw [coeff_X_pow_mul_X_sub_one_pow]
    have hrng : p ≤ (p - j.val) + j.val ∧ (p - j.val) + j.val ≤ p + q := by omega
    simp only [hrng, and_self, ite_true]
    have hfac : (((p - j.val) + j.val).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_pos : 0 < q.choose (((p - j.val) + j.val) - p) :=
      Nat.choose_pos (by omega)
    have hch : (q.choose (((p - j.val) + j.val) - p) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr hch_pos.ne'
    exact mul_ne_zero hfac (mul_ne_zero hch (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

private lemma rootMult_X_pow_X_sub_one_one {K : Type*} [Field K] [CharZero K]
    {n p q : ℕ} (hpq : p + q = n) (j : Fin (n + 1)) :
    ((derivative^[j.val]) (X ^ p * (X - 1 : K[X]) ^ q)).rootMultiplicity 1 = q - j.val := by
  have hcomp : (X ^ p * (X - 1 : K[X]) ^ q).comp (C (-1 : K) * X + C 1) =
      C ((-1 : K) ^ n) * (X ^ q * (X - 1 : K[X]) ^ p) := by
    have h1 : (X : K[X]).comp (C (-1 : K) * X + C 1) = C (-1 : K) * (X - 1) := by
      simp only [X_comp, map_neg, map_one]; ring
    have h2 : (X - 1 : K[X]).comp (C (-1 : K) * X + C 1) = C (-1 : K) * X := by
      simp only [sub_comp, X_comp, one_comp, map_neg, map_one]; ring
    rw [mul_comp, pow_comp, pow_comp, h1, h2, mul_pow, mul_pow, ← C_pow, ← C_pow, ← hpq, pow_add]
    simp only [map_mul]
    ring
  have hrm := rootMultiplicity_comp_affine (r := (-1 : K)) (s := 1)
    (neg_ne_zero.mpr one_ne_zero) ((derivative^[j.val]) (X ^ p * (X - 1 : K[X]) ^ q)) 0
  have h0 : (-1 : K) * 0 + 1 = 1 := by ring
  rw [h0] at hrm
  rw [← hrm, ← rootMultiplicity_C_mul (pow_ne_zero j.val (neg_ne_zero.mpr one_ne_zero)),
    ← iterate_deriv_comp_affine (-1 : K) 1 j.val, hcomp]
  have hiter : ∀ k : ℕ, (derivative^[k]) (C ((-1 : K) ^ n) * (X ^ q * (X - 1 : K[X]) ^ p)) =
      C ((-1 : K) ^ n) * (derivative^[k]) (X ^ q * (X - 1 : K[X]) ^ p) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add,
        ← Function.iterate_succ_apply' derivative k (X ^ q * (X - 1 : K[X]) ^ p)]
  rw [hiter j.val, rootMultiplicity_C_mul (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))]
  exact rootMult_X_pow_X_sub_one_zero (by omega) j

private lemma obstruction3 {K : Type*} [Field K] [CharZero K] {n p q : ℕ}
    (M : Fin 2 → Fin (n + 1) → ℕ) (hpq : p + q = n) (hM0 : M 0 0 = p) (hM1 : M 1 0 = q) :
    (∀ f : K[X], f.Monic → f.natDegree = n →
      ((∀ i j, ((derivative^[j.val]) f).rootMultiplicity ((![0, 1] : Fin 2 → K) i) = M i j) ↔
        f = X ^ p * (X - 1) ^ q ∧ ∀ j : Fin (n + 1), M 0 j = p - j.val ∧ M 1 j = q - j.val)) ∧
    ((∃ x : Fin 2 → K, Function.Injective x ∧ Realizable x M) ↔
      ∀ j : Fin (n + 1), M 0 j = p - j.val ∧ M 1 j = q - j.val) := by
  have hpart1 : ∀ f : K[X], f.Monic → f.natDegree = n →
      ((∀ i j, ((derivative^[j.val]) f).rootMultiplicity ((![0, 1] : Fin 2 → K) i) = M i j) ↔
        f = X ^ p * (X - 1) ^ q ∧ ∀ j : Fin (n + 1), M 0 j = p - j.val ∧ M 1 j = q - j.val) := by
    intro f hfmon hfdeg
    constructor
    · intro hmult
      have h0 : X ^ p ∣ f := by
        have := hmult 0 0
        simp only [Matrix.cons_val_zero, hM0] at this
        have h := ((rootMultiplicity_eq_iff' hfmon.ne_zero 0 p).mp this).1
        simpa using h
      have h1 : (X - 1 : K[X]) ^ q ∣ f := by
        have := hmult 1 0
        simp only [Matrix.cons_val_one, hM1] at this
        have h := ((rootMultiplicity_eq_iff' hfmon.ne_zero 1 q).mp this).1
        simpa [C_1] using h
      have hcop1 : IsCoprime (X : K[X]) (X - 1) := ⟨1, -1, by ring⟩
      have hcop : IsCoprime (X ^ p) ((X - 1 : K[X]) ^ q) := hcop1.pow
      have hdvd : X ^ p * (X - 1 : K[X]) ^ q ∣ f := hcop.mul_dvd h0 h1
      obtain ⟨hmon_g, hdeg_g⟩ := monic_deg_X_pow_X_sub_one_pow (K := K) hpq
      have hfeq : f = X ^ p * (X - 1 : K[X]) ^ q := by
        rcases hdvd with ⟨h, hh⟩
        have hhne : h ≠ 0 := by
          intro h0'; rw [h0', mul_zero] at hh; exact hfmon.ne_zero hh
        have hdegh : h.natDegree = 0 := by
          have := congrArg natDegree hh
          rw [hfdeg, natDegree_mul hmon_g.ne_zero hhne, hdeg_g] at this
          omega
        have hlch : h.leadingCoeff = 1 := by
          have := congrArg leadingCoeff hh
          rw [hfmon.leadingCoeff, leadingCoeff_mul, hmon_g.leadingCoeff, one_mul] at this
          exact this.symm
        have hh1 : h = 1 := by
          rw [eq_C_of_natDegree_eq_zero hdegh]
          have : h.coeff 0 = 1 := by rwa [← hdegh]
          simp [this]
        rw [hh, hh1, mul_one]
      refine ⟨hfeq, fun j => ⟨?_, ?_⟩⟩
      · have := hmult 0 j
        simp only [Matrix.cons_val_zero, hfeq] at this
        rw [← this]; exact rootMult_X_pow_X_sub_one_zero hpq j
      · have := hmult 1 j
        simp only [Matrix.cons_val_one, hfeq] at this
        rw [← this]; exact rootMult_X_pow_X_sub_one_one hpq j
    · rintro ⟨rfl, hMeq⟩ i j
      fin_cases i
      · change ((derivative^[j.val]) (X ^ p * (X - 1 : K[X]) ^ q)).rootMultiplicity 0 = M 0 j
        rw [(hMeq j).1]
        exact rootMult_X_pow_X_sub_one_zero hpq j
      · change ((derivative^[j.val]) (X ^ p * (X - 1 : K[X]) ^ q)).rootMultiplicity 1 = M 1 j
        rw [(hMeq j).2]
        exact rootMult_X_pow_X_sub_one_one hpq j
  refine ⟨hpart1, ?_⟩
  rw [realizable_two_iff_01]
  constructor
  · intro h
    obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable h
    exact ((hpart1 f hfmon hfdeg).mp hmult).2
  · intro hMeq
    obtain ⟨hmon_g, hdeg_g⟩ := monic_deg_X_pow_X_sub_one_pow (K := K) hpq
    exact realizable_of_monic hmon_g hdeg_g ((hpart1 _ hmon_g hdeg_g).mpr ⟨rfl, hMeq⟩)

private lemma eval_iter_deriv_deg4 {K : Type*} [Field K] (a3 a2 a1 a0 t : K) :
    ((derivative^[0]) (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0 ∧
    ((derivative^[1]) (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      4 * t ^ 3 + 3 * a3 * t ^ 2 + 2 * a2 * t + a1 ∧
    ((derivative^[2]) (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      12 * t ^ 2 + 6 * a3 * t + 2 * a2 ∧
    ((derivative^[3]) (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t =
      24 * t + 6 * a3 ∧
    ((derivative^[4]) (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)).eval t = 24 := by
  have h1 : derivative (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0) =
      4 * X ^ 3 + C (3 * a3) * X ^ 2 + C (2 * a2) * X + C a1 := by
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, derivative_mul,
      zero_mul, zero_add, mul_one, add_zero, map_mul, Nat.cast_ofNat, C_ofNat]
    ring
  have h2 : derivative (derivative (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)) =
      12 * X ^ 2 + C (6 * a3) * X + C (2 * a2) := by
    rw [h1]
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, mul_one, add_zero, map_mul, Nat.cast_ofNat, C_ofNat]
    ring
  have h3 : derivative (derivative (derivative (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0))) =
      24 * X + C (6 * a3) := by
    rw [h2]
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, C_ofNat]
    ring
  have h4 : derivative (derivative (derivative (derivative
      (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)))) = 24 := by
    rw [h3]
    simp only [derivative_add, derivative_X, derivative_C, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, mul_one, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Function.iterate_one, h1]; simp
  · change (derivative (derivative _)).eval t = _; rw [h2]; simp
  · change (derivative (derivative (derivative _))).eval t = _; rw [h3]; simp
  · change (derivative (derivative (derivative (derivative _)))).eval t = _; rw [h4]; simp

private lemma expand_monic_deg4 {K : Type*} [Field K] {f : K[X]} (hfmon : f.Monic)
    (hfdeg : f.natDegree = 4) :
    f = X ^ 4 + C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext j
  have hc4 : f.coeff 4 = 1 := by rw [← hfdeg]; exact hfmon.leadingCoeff
  match j with
  | 0 => simp [coeff_X_pow]
  | 1 => simp [coeff_X_pow, coeff_C_mul]
  | 2 => simp [coeff_X_pow, coeff_C_mul]
  | 3 => simp [coeff_X_pow, coeff_C_mul]
  | 4 => simp [coeff_X_pow, hc4]
  | j + 5 =>
    have : f.coeff (j + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this, coeff_X_pow]

private lemma rm_deg4_eq_0 {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = 4) (j : ℕ) (hj : j ≤ 4) (t : K)
    (hne : ((derivative^[j]) f).eval t ≠ 0) :
    ((derivative^[j]) f).rootMultiplicity t = 0 := by
  have hdj : (derivative^[j]) f ≠ 0 := iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
  exact (rootMultiplicity_eq_of_iter_deriv hdj t 0).mpr
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), hne⟩

private lemma rm_deg4_eq_1 {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = 4) (j : ℕ) (hj : j ≤ 4) (t : K)
    (h0 : ((derivative^[j]) f).eval t = 0)
    (h1 : ((derivative^[j + 1]) f).eval t ≠ 0) :
    ((derivative^[j]) f).rootMultiplicity t = 1 := by
  have hdj : (derivative^[j]) f ≠ 0 := iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
  refine (rootMultiplicity_eq_of_iter_deriv hdj t 1).mpr ⟨fun s hs => ?_, ?_⟩
  · have hs0 : s = 0 := by omega
    simpa [hs0] using h0
  · rwa [← Function.iterate_add_apply, add_comm]

private lemma rm_deg4_eq_2 {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = 4) (j : ℕ) (hj : j ≤ 4) (t : K)
    (h0 : ((derivative^[j]) f).eval t = 0)
    (h1 : ((derivative^[j + 1]) f).eval t = 0)
    (h2 : ((derivative^[j + 2]) f).eval t ≠ 0) :
    ((derivative^[j]) f).rootMultiplicity t = 2 := by
  have hdj : (derivative^[j]) f ≠ 0 := iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
  refine (rootMultiplicity_eq_of_iter_deriv hdj t 2).mpr ⟨fun s hs => ?_, ?_⟩
  · match s with
    | 0 => simpa using h0
    | 1 => rwa [← Function.iterate_add_apply, add_comm]
  · rwa [← Function.iterate_add_apply, add_comm]

private lemma matP4_iff {K : Type*} [Field K] [CharZero K] :
    Admissible matP4 ∧
    ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP4) ↔
      ∃ ρ : K, ρ ^ 2 + ρ + 1 = 0) := by
  constructor
  · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matP4] at h ⊢,
      fun j => by fin_cases j <;> simp [Fin.sum_univ_four, matP4]⟩
  · constructor
    · intro h
      obtain ⟨x, hxin, hx0, hx1, hreal⟩ := (realizable_normalize_two (by omega : 2 ≤ 4) matP4).mp h
      obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable hreal
      have hfeq := expand_monic_deg4 hfmon hfdeg
      set a3 := f.coeff 3; set a2 := f.coeff 2; set a1 := f.coeff 1; set a0 := f.coeff 0
      have hd := fun t => eval_iter_deriv_deg4 a3 a2 a1 a0 t
      have hne : ∀ j ≤ 4, (derivative^[j]) f ≠ 0 :=
        fun j hj => iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
      have hm00 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 0) 1).mp (hmult 0 0)
      have hm02 := (rootMultiplicity_eq_of_iter_deriv (hne 2 (by omega)) (x 0) 2).mp (hmult 0 2)
      have hm10 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 1) 1).mp (hmult 1 0)
      have hm20 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 2) 1).mp (hmult 2 0)
      have hx0' : x 0 = 0 := hx0
      have hx1' : x 1 = 1 := hx1
      rw [hx0', hfeq] at hm00 hm02
      rw [hx1', hfeq] at hm10
      rw [hfeq] at hm20
      simp only [Function.iterate_zero, id_eq] at hm00 hm02 hm10 hm20
      have e0 : a0 = 0 := by
        have := hm00.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd 0).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h'
      have e2 : 2 * a2 = 0 := by
        have := hm02.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        linear_combination this - (hd 0).2.2.1
      have e3 : 6 * a3 = 0 := by
        have := hm02.1 1 (by omega)
        rw [← Function.iterate_add_apply] at this
        linear_combination this - (hd 0).2.2.2.1
      have ha2 : a2 = 0 := (mul_eq_zero.mp e2).resolve_left (by norm_num)
      have ha3 : a3 = 0 := (mul_eq_zero.mp e3).resolve_left (by norm_num)
      have e1 : 1 + a3 + a2 + a1 + a0 = 0 := by
        have := hm10.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd 1).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h'
      have ha1 : a1 = -1 := by linear_combination e1 - e0 - ha2 - ha3
      have hroot : (x 2) ^ 4 - x 2 = 0 := by
        have := hm20.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd (x 2)).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h' - (x 2) ^ 3 * ha3 - (x 2) ^ 2 * ha2 - (x 2) * ha1 - e0
      have hfac : x 2 * (x 2 - 1) * ((x 2) ^ 2 + x 2 + 1) = 0 := by linear_combination hroot
      have hne0 : x 2 ≠ 0 := fun he => (by decide : (2 : Fin 4) ≠ 0) (hxin (he.trans hx0.symm))
      have hne1 : x 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun he => (by decide : (2 : Fin 4) ≠ 1) (hxin (he.trans hx1.symm)))
      exact ⟨x 2, (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hne0 hne1)⟩
    · rintro ⟨ρ, hρ⟩
      let x : Fin 4 → K := ![0, 1, ρ, -1 - ρ]
      have hρ2 : (-1 - ρ) ^ 2 + (-1 - ρ) + 1 = 0 := by linear_combination hρ
      have hnot0 : ∀ r : K, r ^ 2 + r + 1 = 0 → r ≠ 0 := by
        intro r hr r0; rw [r0] at hr; norm_num at hr
      have hnot1 : ∀ r : K, r ^ 2 + r + 1 = 0 → r ≠ 1 := by
        intro r hr r1; rw [r1] at hr; norm_num at hr
      have hneq : ρ ≠ -1 - ρ := by
        intro heq
        have hlin : 2 * ρ + 1 = 0 := by linear_combination heq
        have : (3 : K) = 0 := by linear_combination 4 * hρ - (2 * ρ + 1) * hlin
        norm_num at this
      have hxin : Function.Injective x := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · simp [x] at hab
        · exact absurd (by simpa [x] using hab.symm : ρ = 0) (hnot0 ρ hρ)
        · exact absurd (by simpa [x] using hab.symm : -1 - ρ = 0) (hnot0 _ hρ2)
        · exact absurd (by simpa [x] using hab.symm : (0 : K) = 1) (by norm_num)
        · rfl
        · exact absurd (by simpa [x] using hab.symm : ρ = 1) (hnot1 ρ hρ)
        · exact absurd (by simpa [x] using hab.symm : -1 - ρ = 1) (hnot1 _ hρ2)
        · exact absurd (by simpa [x] using hab : ρ = 0) (hnot0 ρ hρ)
        · exact absurd (by simpa [x] using hab : ρ = 1) (hnot1 ρ hρ)
        · rfl
        · exact absurd (by simpa [x] using hab : ρ = -1 - ρ) hneq
        · exact absurd (by simpa [x] using hab : -1 - ρ = 0) (hnot0 _ hρ2)
        · exact absurd (by simpa [x] using hab : -1 - ρ = 1) (hnot1 _ hρ2)
        · exact absurd (by simpa [x] using hab.symm : ρ = -1 - ρ) hneq
        · rfl
      let f : K[X] := X ^ 4 + C (0 : K) * X ^ 3 + C (0 : K) * X ^ 2 + C (-1 : K) * X + C (0 : K)
      have hfeq : f = X ^ 4 - X := by simp [f]; ring
      have hfdeg : f.natDegree = 4 := by rw [hfeq]; compute_degree!
      have hfmon : f.Monic := by
        rw [Monic, leadingCoeff, hfdeg, hfeq]; simp [coeff_X_pow, coeff_X]
      have hd : ∀ t : K,
          ((derivative^[0]) f).eval t = t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + (-1) * t + 0 ∧
          ((derivative^[1]) f).eval t = 4 * t ^ 3 + 3 * 0 * t ^ 2 + 2 * 0 * t + (-1) ∧
          ((derivative^[2]) f).eval t = 12 * t ^ 2 + 6 * 0 * t + 2 * 0 ∧
          ((derivative^[3]) f).eval t = 24 * t + 6 * 0 ∧
          ((derivative^[4]) f).eval t = 24 := fun t => eval_iter_deriv_deg4 (0 : K) 0 (-1) 0 t
      have hsimple : ∀ r : K, r ^ 2 + r + 1 = 0 ∨ r = 1 →
          ∀ j : Fin 5, ((derivative^[j.val]) f).rootMultiplicity r = if j.val = 0 then 1 else 0 := by
        intro r hr j
        have hr3 : r ^ 3 = 1 := by
          rcases hr with h | rfl
          · linear_combination (r - 1) * h
          · norm_num
        have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr3; norm_num at hr3
        fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) r
            (by have h' := (hd r).1; simp only [Function.iterate_zero, id_eq] at h' ⊢; linear_combination h' + r * hr3)
            (by have : 4 * r ^ 3 + 3 * 0 * r ^ 2 + 2 * 0 * r + (-1) = (3 : K) := by linear_combination 4 * hr3
                intro hz; have : (3 : K) = 0 := by linear_combination hz - (hd r).2.1 - this
                norm_num at this)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) r
            (by have : 4 * r ^ 3 + 3 * 0 * r ^ 2 + 2 * 0 * r + (-1) = (3 : K) := by linear_combination 4 * hr3
                intro hz; have : (3 : K) = 0 := by linear_combination hz - (hd r).2.1 - this
                norm_num at this)
        · exact rm_deg4_eq_0 hfmon hfdeg 2 (by omega) r
            (by intro hz; have : 12 * r ^ 2 = 0 := by linear_combination hz - (hd r).2.2.1
                exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0)) this)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) r
            (by intro hz; have : 24 * r = 0 := by linear_combination hz - (hd r).2.2.2.1
                exact (mul_ne_zero (by norm_num) hr0) this)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) r
            (by intro hz; have : (24 : K) = 0 := by linear_combination hz - (hd r).2.2.2.2
                norm_num at this)
      refine ⟨x, hxin, realizable_of_monic hfmon hfdeg (fun i j => ?_)⟩
      fin_cases i
      · fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) 0 (by rw [(hd 0).1]; norm_num) (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) 0 (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_2 hfmon hfdeg 2 (by omega) 0 (by rw [(hd 0).2.2.1]; norm_num)
            (by rw [(hd 0).2.2.2.1]; norm_num) (by rw [(hd 0).2.2.2.2]; norm_num)
        · exact rm_deg4_eq_1 hfmon hfdeg 3 (by omega) 0 (by rw [(hd 0).2.2.2.1]; norm_num)
            (by rw [(hd 0).2.2.2.2]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) 0 (by rw [(hd 0).2.2.2.2]; norm_num)
      · change ((derivative^[j.val]) f).rootMultiplicity 1 = _
        rw [hsimple 1 (Or.inr rfl) j]; fin_cases j <;> rfl
      · change ((derivative^[j.val]) f).rootMultiplicity ρ = _
        rw [hsimple ρ (Or.inl hρ) j]; fin_cases j <;> rfl
      · change ((derivative^[j.val]) f).rootMultiplicity (-1 - ρ) = _
        rw [hsimple (-1 - ρ) (Or.inl hρ2) j]; fin_cases j <;> rfl

private lemma matP5_iff {K : Type*} [Field K] [CharZero K] :
    Admissible matP5 ∧
    ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP5) ↔
      ∃ α : K, α ^ 2 - 3 * α - 3 = 0) := by
  constructor
  · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matP5] at h ⊢,
      fun j => by fin_cases j <;> simp [Fin.sum_univ_four, matP5]⟩
  · constructor
    · intro h
      obtain ⟨x, hxin, hx0, hx1, hreal⟩ := (realizable_normalize_two (by omega : 2 ≤ 4) matP5).mp h
      obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable hreal
      have hfeq := expand_monic_deg4 hfmon hfdeg
      set a3 := f.coeff 3; set a2 := f.coeff 2; set a1 := f.coeff 1; set a0 := f.coeff 0
      have hd := fun t => eval_iter_deriv_deg4 a3 a2 a1 a0 t
      have hne : ∀ j ≤ 4, (derivative^[j]) f ≠ 0 :=
        fun j hj => iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
      have hm00 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 0) 1).mp (hmult 0 0)
      have hm02 := (rootMultiplicity_eq_of_iter_deriv (hne 2 (by omega)) (x 0) 1).mp (hmult 0 2)
      have hm10 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 1) 1).mp (hmult 1 0)
      have hm13 := (rootMultiplicity_eq_of_iter_deriv (hne 3 (by omega)) (x 1) 1).mp (hmult 1 3)
      have hm20 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 2) 1).mp (hmult 2 0)
      have hx0' : x 0 = 0 := hx0
      have hx1' : x 1 = 1 := hx1
      rw [hx0', hfeq] at hm00 hm02
      rw [hx1', hfeq] at hm10 hm13
      rw [hfeq] at hm20
      simp only [Function.iterate_zero, id_eq] at hm00 hm02 hm10 hm13 hm20
      have e0 : a0 = 0 := by
        have := hm00.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd 0).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h'
      have e2 : 2 * a2 = 0 := by
        have := hm02.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        linear_combination this - (hd 0).2.2.1
      have e3 : 24 + 6 * a3 = 0 := by
        have := hm13.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        linear_combination this - (hd 1).2.2.2.1
      have ha2 : a2 = 0 := (mul_eq_zero.mp e2).resolve_left (by norm_num)
      have ha3 : a3 = -4 := by linear_combination e3 / 6
      have e1 : 1 + a3 + a2 + a1 + a0 = 0 := by
        have := hm10.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd 1).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h'
      have ha1 : a1 = 3 := by linear_combination e1 - e0 - ha2 - ha3
      have hroot : (x 2) ^ 4 - 4 * (x 2) ^ 3 + 3 * x 2 = 0 := by
        have := hm20.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
        have h' := (hd (x 2)).1; simp only [Function.iterate_zero, id_eq] at h'
        linear_combination this - h' - (x 2) ^ 3 * ha3 - (x 2) ^ 2 * ha2 - (x 2) * ha1 - e0
      have hfac : x 2 * (x 2 - 1) * ((x 2) ^ 2 - 3 * x 2 - 3) = 0 := by linear_combination hroot
      have hne0 : x 2 ≠ 0 := fun he => (by decide : (2 : Fin 4) ≠ 0) (hxin (he.trans hx0.symm))
      have hne1 : x 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun he => (by decide : (2 : Fin 4) ≠ 1) (hxin (he.trans hx1.symm)))
      exact ⟨x 2, (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hne0 hne1)⟩
    · rintro ⟨α, hα⟩
      let x : Fin 4 → K := ![0, 1, α, 3 - α]
      have hα2 : (3 - α) ^ 2 - 3 * (3 - α) - 3 = 0 := by linear_combination hα
      have hnot0 : ∀ r : K, r ^ 2 - 3 * r - 3 = 0 → r ≠ 0 := by
        intro r hr r0; rw [r0] at hr; norm_num at hr
      have hnot1 : ∀ r : K, r ^ 2 - 3 * r - 3 = 0 → r ≠ 1 := by
        intro r hr r1; rw [r1] at hr; norm_num at hr
      have hneq : α ≠ 3 - α := by
        intro heq
        have hlin : 2 * α - 3 = 0 := by linear_combination heq
        have : (-21 : K) = 0 := by linear_combination 4 * hα - (2 * α - 3) * hlin
        norm_num at this
      have hxin : Function.Injective x := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · simp [x] at hab
        · exact absurd (by simpa [x] using hab.symm : α = 0) (hnot0 α hα)
        · exact absurd (by simpa [x] using hab.symm : 3 - α = 0) (hnot0 _ hα2)
        · exact absurd (by simpa [x] using hab.symm : (0 : K) = 1) (by norm_num)
        · rfl
        · exact absurd (by simpa [x] using hab.symm : α = 1) (hnot1 α hα)
        · exact absurd (by simpa [x] using hab.symm : 3 - α = 1) (hnot1 _ hα2)
        · exact absurd (by simpa [x] using hab : α = 0) (hnot0 α hα)
        · exact absurd (by simpa [x] using hab : α = 1) (hnot1 α hα)
        · rfl
        · exact absurd (by simpa [x] using hab : α = 3 - α) hneq
        · exact absurd (by simpa [x] using hab : 3 - α = 0) (hnot0 _ hα2)
        · exact absurd (by simpa [x] using hab : 3 - α = 1) (hnot1 _ hα2)
        · exact absurd (by simpa [x] using hab.symm : α = 3 - α) hneq
        · rfl
      let f : K[X] := X ^ 4 + C (-4 : K) * X ^ 3 + C (0 : K) * X ^ 2 + C (3 : K) * X + C (0 : K)
      have hfeq : f = X ^ 4 - C 4 * X ^ 3 + C 3 * X := by simp [f]; ring
      have hfdeg : f.natDegree = 4 := by rw [hfeq]; compute_degree!
      have hfmon : f.Monic := by
        rw [Monic, leadingCoeff, hfdeg, hfeq]; simp [coeff_X_pow]
      have hd : ∀ t : K,
          ((derivative^[0]) f).eval t = t ^ 4 + (-4) * t ^ 3 + 0 * t ^ 2 + 3 * t + 0 ∧
          ((derivative^[1]) f).eval t = 4 * t ^ 3 + 3 * (-4) * t ^ 2 + 2 * 0 * t + 3 ∧
          ((derivative^[2]) f).eval t = 12 * t ^ 2 + 6 * (-4) * t + 2 * 0 ∧
          ((derivative^[3]) f).eval t = 24 * t + 6 * (-4) ∧
          ((derivative^[4]) f).eval t = 24 := fun t => eval_iter_deriv_deg4 (-4 : K) 0 3 0 t
      have hrow : ∀ r : K, r ^ 2 - 3 * r - 3 = 0 →
          ∀ j : Fin 5, ((derivative^[j.val]) f).rootMultiplicity r = if j.val = 0 then 1 else 0 := by
        intro r hr j
        have hd1_ne : ((derivative^[1]) f).eval r ≠ 0 := by
          intro hz
          have h12 : 12 * r + 3 = 0 := by linear_combination hz - (hd r).2.1 - (4 * r) * hr
          have h315 : (315 : K) = 0 := by linear_combination (12 * r - 39) * h12 - 144 * hr
          norm_num at h315
        fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) r
            (by have h' := (hd r).1; simp only [Function.iterate_zero, id_eq] at h' ⊢; linear_combination h' + r * (r - 1) * hr) hd1_ne
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) r hd1_ne
        · exact rm_deg4_eq_0 hfmon hfdeg 2 (by omega) r
            (by intro hz
                have h12 : r + 3 = 0 := by linear_combination (hz - (hd r).2.2.1) / 12 - hr
                have h15 : (15 : K) = 0 := by linear_combination hr - (r - 6) * h12
                norm_num at h15)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) r
            (by intro hz
                exact hnot1 r hr (by linear_combination (hz - (hd r).2.2.2.1) / 24))
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) r
            (by intro hz; have : (24 : K) = 0 := by linear_combination hz - (hd r).2.2.2.2
                norm_num at this)
      refine ⟨x, hxin, realizable_of_monic hfmon hfdeg (fun i j => ?_)⟩
      fin_cases i
      · fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) 0 (by rw [(hd 0).1]; norm_num) (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) 0 (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_1 hfmon hfdeg 2 (by omega) 0 (by rw [(hd 0).2.2.1]; norm_num)
            (by rw [(hd 0).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) 0 (by rw [(hd 0).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) 0 (by rw [(hd 0).2.2.2.2]; norm_num)
      · fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) 1 (by rw [(hd 1).1]; norm_num) (by rw [(hd 1).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) 1 (by rw [(hd 1).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 2 (by omega) 1 (by rw [(hd 1).2.2.1]; norm_num)
        · exact rm_deg4_eq_1 hfmon hfdeg 3 (by omega) 1 (by rw [(hd 1).2.2.2.1]; norm_num)
            (by rw [(hd 1).2.2.2.2]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) 1 (by rw [(hd 1).2.2.2.2]; norm_num)
      · change ((derivative^[j.val]) f).rootMultiplicity α = _
        rw [hrow α hα j]; fin_cases j <;> rfl
      · change ((derivative^[j.val]) f).rootMultiplicity (3 - α) = _
        rw [hrow (3 - α) hα2 j]; fin_cases j <;> rfl

private lemma matP6_force {K : Type*} [Field K] [CharZero K]
    {x : Fin 4 → K} (hx0 : x 0 = 0) (hx1 : x 1 = 1) {f : K[X]} (hfmon : f.Monic)
    (hfdeg : f.natDegree = 4)
    (h00 : f.rootMultiplicity (x 0) = 1)
    (h02 : ((derivative^[2]) f).rootMultiplicity (x 0) = 1)
    (h10 : f.rootMultiplicity (x 1) = 1)
    (h12 : ((derivative^[2]) f).rootMultiplicity (x 1) = 1) :
    f = X ^ 4 + C (-2 : K) * X ^ 3 + C (0 : K) * X ^ 2 + C (1 : K) * X + C (0 : K) := by
  have hfeq := expand_monic_deg4 hfmon hfdeg
  set a3 := f.coeff 3; set a2 := f.coeff 2; set a1 := f.coeff 1; set a0 := f.coeff 0
  have hd := fun t => eval_iter_deriv_deg4 a3 a2 a1 a0 t
  have hne : ∀ j ≤ 4, (derivative^[j]) f ≠ 0 :=
    fun j hj => iterate_deriv_ne_zero hfdeg hfmon.ne_zero hj
  have hm00 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 0) 1).mp h00
  have hm02 := (rootMultiplicity_eq_of_iter_deriv (hne 2 (by omega)) (x 0) 1).mp h02
  have hm10 := (rootMultiplicity_eq_of_iter_deriv (hne 0 (by omega)) (x 1) 1).mp h10
  have hm12 := (rootMultiplicity_eq_of_iter_deriv (hne 2 (by omega)) (x 1) 1).mp h12
  rw [hx0, hfeq] at hm00 hm02
  rw [hx1, hfeq] at hm10 hm12
  simp only [Function.iterate_zero, id_eq] at hm00 hm02 hm10 hm12
  have e0 : a0 = 0 := by
    have := hm00.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
    have h' := (hd 0).1; simp only [Function.iterate_zero, id_eq] at h'
    linear_combination this - h'
  have e2 : 2 * a2 = 0 := by
    have := hm02.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
    linear_combination this - (hd 0).2.2.1
  have ha2 : a2 = 0 := (mul_eq_zero.mp e2).resolve_left (by norm_num)
  have e3 : 12 + 6 * a3 + 2 * a2 = 0 := by
    have := hm12.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
    linear_combination this - (hd 1).2.2.1
  have ha3 : a3 = -2 := by linear_combination (e3 - 2 * ha2) / 6
  have e1 : 1 + a3 + a2 + a1 + a0 = 0 := by
    have := hm10.1 0 (by omega); simp only [Function.iterate_zero, id_eq] at this
    have h' := (hd 1).1; simp only [Function.iterate_zero, id_eq] at h'
    linear_combination this - h'
  have ha1 : a1 = 1 := by linear_combination e1 - e0 - ha2 - ha3
  rw [hfeq, ha3, ha2, ha1, e0]

private lemma matP6_iff {K : Type*} [Field K] [CharZero K] :
    Admissible matP6 ∧
    ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP6) ↔
      ∃ β : K, β ^ 2 - β - 1 = 0) := by
  constructor
  · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matP6] at h ⊢,
      fun j => by fin_cases j <;> simp [Fin.sum_univ_four, matP6]⟩
  · constructor
    · intro h
      obtain ⟨x, hxin, hx0, hx1, hreal⟩ := (realizable_normalize_two (by omega : 2 ≤ 4) matP6).mp h
      obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable hreal
      have hfeq := matP6_force hx0 hx1 hfmon hfdeg (hmult 0 0) (hmult 0 2) (hmult 1 0) (hmult 1 2)
      have hd := fun t => eval_iter_deriv_deg4 (-2 : K) 0 1 0 t
      have hm20 := (rootMultiplicity_eq_of_iter_deriv hfmon.ne_zero (x 2) 1).mp (hmult 2 0)
      have hroot : (x 2) ^ 4 - 2 * (x 2) ^ 3 + x 2 = 0 := by
        have := hm20.1 0 (by omega); rw [hfeq] at this
        linear_combination this - (hd (x 2)).1
      have hfac : x 2 * (x 2 - 1) * ((x 2) ^ 2 - x 2 - 1) = 0 := by linear_combination hroot
      have hne0 : x 2 ≠ 0 := fun he => (by decide : (2 : Fin 4) ≠ 0) (hxin (he.trans hx0.symm))
      have hne1 : x 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun he => (by decide : (2 : Fin 4) ≠ 1) (hxin (he.trans hx1.symm)))
      exact ⟨x 2, (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hne0 hne1)⟩
    · rintro ⟨β, hβ⟩
      let x : Fin 4 → K := ![0, 1, β, 1 - β]
      have hβ2 : (1 - β) ^ 2 - (1 - β) - 1 = 0 := by linear_combination hβ
      have hnot0 : ∀ r : K, r ^ 2 - r - 1 = 0 → r ≠ 0 := by
        intro r hr r0; rw [r0] at hr; norm_num at hr
      have hnot1 : ∀ r : K, r ^ 2 - r - 1 = 0 → r ≠ 1 := by
        intro r hr r1; rw [r1] at hr; norm_num at hr
      have hneq : β ≠ 1 - β := by
        intro heq
        have hlin : 2 * β - 1 = 0 := by linear_combination heq
        have : (-5 : K) = 0 := by linear_combination 4 * hβ - (2 * β - 1) * hlin
        norm_num at this
      have hxin : Function.Injective x := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · simp [x] at hab
        · exact absurd (by simpa [x] using hab.symm : β = 0) (hnot0 β hβ)
        · exact absurd (by simpa [x] using hab.symm : 1 - β = 0) (hnot0 _ hβ2)
        · exact absurd (by simpa [x] using hab.symm : (0 : K) = 1) (by norm_num)
        · rfl
        · exact absurd (by simpa [x] using hab.symm : β = 1) (hnot1 β hβ)
        · exact absurd (by simpa [x] using hab.symm : 1 - β = 1) (hnot1 _ hβ2)
        · exact absurd (by simpa [x] using hab : β = 0) (hnot0 β hβ)
        · exact absurd (by simpa [x] using hab : β = 1) (hnot1 β hβ)
        · rfl
        · exact absurd (by simpa [x] using hab : β = 1 - β) hneq
        · exact absurd (by simpa [x] using hab : 1 - β = 0) (hnot0 _ hβ2)
        · exact absurd (by simpa [x] using hab : 1 - β = 1) (hnot1 _ hβ2)
        · exact absurd (by simpa [x] using hab.symm : β = 1 - β) hneq
        · rfl
      let f : K[X] := X ^ 4 + C (-2 : K) * X ^ 3 + C (0 : K) * X ^ 2 + C (1 : K) * X + C (0 : K)
      have hfeq : f = X ^ 4 - C 2 * X ^ 3 + X := by simp [f]; ring
      have hfdeg : f.natDegree = 4 := by rw [hfeq]; compute_degree!
      have hfmon : f.Monic := by
        rw [Monic, leadingCoeff, hfdeg, hfeq]; simp [coeff_X_pow, coeff_X]
      have hd : ∀ t : K,
          ((derivative^[0]) f).eval t = t ^ 4 + (-2) * t ^ 3 + 0 * t ^ 2 + 1 * t + 0 ∧
          ((derivative^[1]) f).eval t = 4 * t ^ 3 + 3 * (-2) * t ^ 2 + 2 * 0 * t + 1 ∧
          ((derivative^[2]) f).eval t = 12 * t ^ 2 + 6 * (-2) * t + 2 * 0 ∧
          ((derivative^[3]) f).eval t = 24 * t + 6 * (-2) ∧
          ((derivative^[4]) f).eval t = 24 := fun t => eval_iter_deriv_deg4 (-2 : K) 0 1 0 t
      have hrow : ∀ r : K, r ^ 2 - r - 1 = 0 →
          ∀ j : Fin 5, ((derivative^[j.val]) f).rootMultiplicity r = if j.val = 0 then 1 else 0 := by
        intro r hr j
        have h2r : 2 * r - 1 ≠ 0 := by
          intro hz
          have : (-5 : K) = 0 := by linear_combination 4 * hr - (2 * r - 1) * hz
          norm_num at this
        have hd1_ne : ((derivative^[1]) f).eval r ≠ 0 := by
          intro hz
          exact h2r (by linear_combination hz - (hd r).2.1 - (4 * r - 2) * hr)
        fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) r
            (by have h' := (hd r).1; simp only [Function.iterate_zero, id_eq] at h' ⊢; linear_combination h' + r * (r - 1) * hr) hd1_ne
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) r hd1_ne
        · exact rm_deg4_eq_0 hfmon hfdeg 2 (by omega) r
            (by intro hz; have : (12 : K) = 0 := by linear_combination hz - (hd r).2.2.1 - 12 * hr
                norm_num at this)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) r
            (by intro hz; exact h2r (by linear_combination (hz - (hd r).2.2.2.1) / 12))
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) r
            (by intro hz; have : (24 : K) = 0 := by linear_combination hz - (hd r).2.2.2.2
                norm_num at this)
      refine ⟨x, hxin, realizable_of_monic hfmon hfdeg (fun i j => ?_)⟩
      fin_cases i
      · fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) 0 (by rw [(hd 0).1]; norm_num) (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) 0 (by rw [(hd 0).2.1]; norm_num)
        · exact rm_deg4_eq_1 hfmon hfdeg 2 (by omega) 0 (by rw [(hd 0).2.2.1]; norm_num)
            (by rw [(hd 0).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) 0 (by rw [(hd 0).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) 0 (by rw [(hd 0).2.2.2.2]; norm_num)
      · fin_cases j
        · exact rm_deg4_eq_1 hfmon hfdeg 0 (by omega) 1 (by rw [(hd 1).1]; norm_num) (by rw [(hd 1).2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 1 (by omega) 1 (by rw [(hd 1).2.1]; norm_num)
        · exact rm_deg4_eq_1 hfmon hfdeg 2 (by omega) 1 (by rw [(hd 1).2.2.1]; norm_num)
            (by rw [(hd 1).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 3 (by omega) 1 (by rw [(hd 1).2.2.2.1]; norm_num)
        · exact rm_deg4_eq_0 hfmon hfdeg 4 (by omega) 1 (by rw [(hd 1).2.2.2.2]; norm_num)
      · change ((derivative^[j.val]) f).rootMultiplicity β = _
        rw [hrow β hβ j]; fin_cases j <;> rfl
      · change ((derivative^[j.val]) f).rootMultiplicity (1 - β) = _
        rw [hrow (1 - β) hβ2 j]; fin_cases j <;> rfl

private lemma matP7_impossible {K : Type*} [Field K] [CharZero K] :
    Admissible matP7 ∧
    ∀ x : Fin 4 → K, Function.Injective x → ¬ Realizable x matP7 := by
  constructor
  · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matP7] at h ⊢,
      fun j => by fin_cases j <;> simp [Fin.sum_univ_four, matP7]⟩
  · intro x hxin hreal
    obtain ⟨y, _, hy0, hy1, hyreal⟩ :=
      (realizable_normalize_two (by omega : 2 ≤ 4) matP7).mp ⟨x, hxin, hreal⟩
    obtain ⟨f, hfmon, hfdeg, hmult⟩ := monic_of_realizable hyreal
    have hfeq := matP6_force hy0 hy1 hfmon hfdeg (hmult 0 0) (hmult 0 2) (hmult 1 0) (hmult 1 2)
    have hd := fun t => eval_iter_deriv_deg4 (-2 : K) 0 1 0 t
    have hm20 := (rootMultiplicity_eq_of_iter_deriv hfmon.ne_zero (y 2) 1).mp (hmult 2 0)
    have hm23 := (rootMultiplicity_eq_of_iter_deriv
      (iterate_deriv_ne_zero hfdeg hfmon.ne_zero (by omega : 3 ≤ 4)) (y 2) 1).mp (hmult 2 3)
    have e0 : (y 2) ^ 4 - 2 * (y 2) ^ 3 + y 2 = 0 := by
      have := hm20.1 0 (by omega); rw [hfeq] at this
      linear_combination this - (hd (y 2)).1
    have e3 : 24 * y 2 - 12 = 0 := by
      have := hm23.1 0 (by omega); rw [hfeq] at this
      simp only [Function.iterate_zero, id_eq] at this
      linear_combination this - (hd (y 2)).2.2.2.1
    have h2y : 2 * y 2 = 1 := by linear_combination e3 / 12
    have h5 : (5 : K) = 0 := by
      linear_combination 16 * e0 - (8 * (y 2) ^ 3 - 12 * (y 2) ^ 2 - 6 * y 2 + 5) * h2y
    norm_num at h5

end Arxiv220302477C2

open Arxiv220302477C2 OMA.S_arxiv_2203_02477_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02477_c2.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n x M _
    exact realizable_iff_rankTest x M
  · intro m n M
    exact exists_congr (fun x => and_congr_right (fun _ => realizable_iff_rankTest x M))
  · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [forbidden] at h ⊢,
      fun j => by fin_cases j <;> simp [Fin.sum_univ_two, forbidden]⟩
  · exact not_realizable_forbidden
  · intro m n r s hr x y M hxy
    exact realizable_affine_iff r s hr x y M hxy
  · intro m n hm M
    exact realizable_normalize_two hm M
  · intro n M
    exact realizable_two_iff_01 M
  · intro m n ℓ x M h
    exact realizable_truncate x M h
  · intro ℓ
    refine ⟨admissible_forbiddenExt ℓ, truncate_forbiddenExt ℓ, fun M hM x hx hreal => ?_⟩
    have htr := realizable_truncate x M hreal
    rw [hM] at htr
    exact not_realizable_forbidden x hx htr
  · intro n p q M hpq hM0 hM1
    exact obstruction3 M hpq hM0 hM1
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matM1] at h ⊢,
        fun j => by fin_cases j <;> simp [Fin.sum_univ_two, matM1]⟩
    · exact (realizable_two_iff_01 matM1).mp
        ((obstruction3 matM1 (p := 3) (q := 2) (by omega) rfl rfl).2.mpr
          (fun j => by fin_cases j <;> simp [matM1]))
    · intro M hM
      have hne : ¬ ∀ j : Fin 6, M 0 j = 3 - j.val ∧ M 1 j = 2 - j.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl
        · intro hall; have := (hall 4).2; simp [matM2] at this
        · intro hall; have := (hall 3).2; simp [matM3] at this
        · intro hall; have := (hall 3).2; simp [matM4] at this
        · intro hall; have := (hall 4).1; simp [matM5] at this
        · intro hall; have := (hall 4).1; simp [matM6] at this
      have h0 : M 0 0 = 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl <;> rfl
      have h1 : M 1 0 = 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hadm : Admissible M := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl
        all_goals exact ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp [matM2, matM3, matM4, matM5, matM6] at h ⊢,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two, matM2, matM3, matM4, matM5, matM6]⟩
      refine ⟨hadm, fun x hx hreal => hne ?_⟩
      exact (obstruction3 M (p := 3) (q := 2) (by omega) h0 h1).2.mp ⟨x, hx, hreal⟩
  · exact matP4_iff
  · exact matP5_iff
  · exact matP6_iff
  · exact matP7_impossible
