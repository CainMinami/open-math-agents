import OMAReductions.R_Erdos44_erdos_44_R2
import Mathlib

/-!
# Dense Sidon sets above N

Constructs dense Sidon sets above `N` using the Bose (1942) finite-field construction over
`GF(p ^ 2)` for a sufficiently large prime `p`.
-/

private lemma exists_large_prime_bound (N : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p : ℕ, p.Prime ∧ (1 - ε) * Real.sqrt ((N + p ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + ⌈1 / ε⌉₊ + 2)
  refine ⟨p, hp, ?_⟩
  have hp_ge_N : (N : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show N ≤ p by omega)
  have hp_ge_inv : 1 / ε ≤ (p : ℝ) := by
    have h1 : (⌈1 / ε⌉₊ : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show ⌈1 / ε⌉₊ ≤ p by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hεp : 1 ≤ ε * (p : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp_ge_inv (le_of_lt hε0)
    rwa [mul_one_div_cancel (ne_of_gt hε0)] at h
  have hN_le : (N : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hsq_le : ((1 - ε) * Real.sqrt ((N + p ^ 2 : ℕ) : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hcast : ((N + p ^ 2 : ℕ) : ℝ) = (N : ℝ) + (p : ℝ) ^ 2 := by push_cast; ring
    have hM_nonneg : (0 : ℝ) ≤ ((N + p ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, Real.sq_sqrt hM_nonneg, hcast]
    have hp2_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 := sq_nonneg _
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hcoeff : ε ≤ 1 - (1 - ε) ^ 2 := by nlinarith
    have h1mε_sq_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ (1 - ε) * Real.sqrt ((N + p ^ 2 : ℕ) : ℝ) :=
    mul_nonneg (le_of_lt h1mε_pos) (Real.sqrt_nonneg _)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  nlinarith

private lemma bose_sidon_prime (p : ℕ) (hp : p.Prime) :
    ∃ a : ZMod p → ℕ,
      (∀ b, a b < p ^ 2 - 1) ∧
      Function.Injective a ∧
      ∀ b₁ b₂ b₃ b₄ : ZMod p,
        a b₁ + a b₂ = a b₃ + a b₄ → (b₁ = b₃ ∧ b₂ = b₄) ∨ (b₁ = b₄ ∧ b₂ = b₃) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  classical
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have hcardU : Nat.card Kˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hp2 : 2 ≤ p := hp.two_le
  have hord_pos : 0 < orderOf g := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have hφ_inj : Function.Injective φ := φ.injective
  have hg_not_range : ∀ c : ZMod p, (g : K) ≠ φ c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      exact Units.ne_zero g hc
    have hpow : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
    have hgpow_val : ((g ^ (p - 1) : Kˣ) : K) = 1 := by
      rw [Units.val_pow_eq_pow_val, hc, ← map_pow, hpow, map_one]
    have hgpow : g ^ (p - 1) = 1 := Units.ext hgpow_val
    have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one hgpow
    have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have : p < p ^ 2 := by nlinarith
    omega
  have hlin : ∀ c₁ c₂ : ZMod p, φ c₁ + φ c₂ * (g : K) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h
    have hc₂ : c₂ = 0 := by
      by_contra hne
      have hφne : φ c₂ ≠ 0 := by
        intro h0
        exact hne (hφ_inj (h0.trans (map_zero φ).symm))
      have heq : (g : K) = φ (-(c₂⁻¹ * c₁)) := by
        apply mul_left_cancel₀ hφne
        rw [← map_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, map_neg]
        exact eq_neg_of_add_eq_zero_right h
      exact hg_not_range _ heq
    subst hc₂
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨hφ_inj (h.trans (map_zero φ).symm), rfl⟩
  have hu_ne : ∀ b : ZMod p, (g : K) + φ b ≠ 0 := by
    intro b hb
    have : (g : K) = φ (-b) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hb
    exact hg_not_range (-b) this
  let u : ZMod p → Kˣ := fun b => Units.mk0 ((g : K) + φ b) (hu_ne b)
  have hex : ∀ b : ZMod p, ∃ r : ℕ, r < p ^ 2 - 1 ∧ g ^ r = u b := by
    intro b
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (u b))
    let m : ℕ := orderOf g
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hord_pos
    let r : ℕ := (k % (m : ℤ)).toNat
    have hr_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_pos)
    have hr_cast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hr_lt_int : (r : ℤ) < (m : ℤ) := by
      rw [hr_cast]
      exact Int.emod_lt_of_pos k hm_pos
    have hr_lt : r < p ^ 2 - 1 := by
      rw [← hord]
      exact_mod_cast hr_lt_int
    refine ⟨r, hr_lt, ?_⟩
    have hdiv : k = (r : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
      rw [hr_cast]
      linarith [Int.emod_add_mul_ediv k (m : ℤ)]
    have hgm : g ^ (m : ℤ) = 1 := by
      rw [zpow_natCast]
      exact pow_orderOf_eq_one g
    calc
      g ^ r = g ^ (r : ℤ) := (zpow_natCast g r).symm
      _ = g ^ (r : ℤ) * (g ^ (m : ℤ)) ^ (k / (m : ℤ)) := by rw [hgm, one_zpow, mul_one]
      _ = g ^ ((r : ℤ) + (m : ℤ) * (k / (m : ℤ))) := by rw [zpow_add, zpow_mul]
      _ = g ^ k := by rw [← hdiv]
      _ = u b := hk
  choose a ha_lt ha_pow using hex
  refine ⟨a, ha_lt, ?_, ?_⟩
  · intro b₁ b₂ h
    have hu_eq : u b₁ = u b₂ := by
      rw [← ha_pow b₁, ← ha_pow b₂, h]
    have hval : (g : K) + φ b₁ = (g : K) + φ b₂ := congrArg Units.val hu_eq
    exact hφ_inj (add_left_cancel hval)
  · intro b₁ b₂ b₃ b₄ hsum
    have hu_mul : u b₁ * u b₂ = u b₃ * u b₄ := by
      rw [← ha_pow b₁, ← ha_pow b₂, ← ha_pow b₃, ← ha_pow b₄, ← pow_add, ← pow_add, hsum]
    have hval : ((g : K) + φ b₁) * ((g : K) + φ b₂) = ((g : K) + φ b₃) * ((g : K) + φ b₄) :=
      congrArg Units.val hu_mul
    have hcomb : φ (b₁ * b₂ - b₃ * b₄) + φ (b₁ + b₂ - b₃ - b₄) * (g : K) = 0 := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hval
    obtain ⟨hprod, hlin_sum⟩ := hlin _ _ hcomb
    have hfac : (b₁ - b₃) * (b₁ - b₄) = 0 := by
      linear_combination b₁ * hlin_sum - hprod
    rcases mul_eq_zero.mp hfac with h13 | h14
    · left
      have hb13 : b₁ = b₃ := sub_eq_zero.mp h13
      have hb24 : b₂ = b₄ := by linear_combination hlin_sum - h13
      exact ⟨hb13, hb24⟩
    · right
      have hb14 : b₁ = b₄ := sub_eq_zero.mp h14
      have hb23 : b₂ = b₃ := by linear_combination hlin_sum - h14
      exact ⟨hb14, hb23⟩

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R2.H1 := by
  intro N _ ε hε0 hε1
  obtain ⟨p, hp, hbound⟩ := exists_large_prime_bound N hε0 hε1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_lt, ha_inj, ha_sidon⟩ := bose_sidon_prime p hp
  let M : ℕ := N + p ^ 2
  let f : ZMod p → ℕ := fun b => N + 1 + a b
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    exact ha_inj (Nat.add_left_cancel h)
  let B : Finset ℕ := Finset.univ.image f
  have hp2 : 2 ≤ p := hp.two_le
  have hM_gt : M > N := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  refine ⟨M, hM_gt, B, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    rw [Finset.mem_Icc]
    have hlt := ha_lt b
    have : 4 ≤ p ^ 2 := by nlinarith
    dsimp only [M, f]
    omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with ⟨b₁, _, rfl⟩
    rcases hj₁ with ⟨c₁, _, rfl⟩
    rcases hi₂ with ⟨b₂, _, rfl⟩
    rcases hj₂ with ⟨c₂, _, rfl⟩
    have ha_sum : a b₁ + a b₂ = a c₁ + a c₂ := by
      dsimp only [f] at hsum
      omega
    rcases ha_sidon b₁ b₂ c₁ c₂ ha_sum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · have hcard : B.card = p := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card p]
    rw [hcard]
    exact hbound
