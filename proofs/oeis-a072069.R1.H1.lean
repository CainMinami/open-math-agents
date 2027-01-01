import OMAReductions.R_oeis_a072069_R1

-- Step oeis-a072069.R1.H1: hypothesis H1 of reduction oeis-a072069.R1
-- Credit: @PythonProgrammer77

namespace OMA.P_oeis_a072069_R1_H1

open scoped ComplexConjugate

/-! Part 1: Primary Gaussian integers and Gauss-Deuring point count on y^2 = x^3 - m^2 x over ZMod p -/

/-- The Gaussian integer i = ⟨0, 1⟩. -/
private def gi : GaussianInt := ⟨0, 1⟩

private lemma gi_sq : gi * gi = -1 := by
  ext <;> simp [gi]

private lemma gi_pow_four : gi ^ 4 = 1 := by
  have : gi ^ 4 = (gi * gi) * (gi * gi) := by ring
  rw [this, gi_sq]; ring

private lemma star_gi : star gi = -gi := by
  ext <;> simp [gi]

/-- A Gaussian integer is primary if α ≡ 1 mod (2 + 2i). -/
private def IsPrimary (α : GaussianInt) : Prop :=
  (⟨2, 2⟩ : GaussianInt) ∣ (α - 1)

private lemma isPrimary_iff_mod (α : GaussianInt) :
    IsPrimary α ↔ α.re % 2 = 1 ∧ α.im % 2 = 0 ∧ (α.re + α.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    have hre : α.re - 1 = 2 * u - 2 * v := by
      have := congrArg Zsqrtd.re h; simp at this; omega
    have him : α.im = 2 * u + 2 * v := by
      have := congrArg Zsqrtd.im h; simp at this; omega
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨hre, him, hsum⟩
    refine ⟨⟨(α.re - 1 + α.im) / 4, (α.im - (α.re - 1)) / 4⟩, ?_⟩
    ext <;> simp <;> omega

private lemma isPrimary_one : IsPrimary 1 := ⟨0, by simp⟩

private lemma isPrimary_mul {α β : GaussianInt} (hα : IsPrimary α) (hβ : IsPrimary β) :
    IsPrimary (α * β) := by
  rcases hα with ⟨u, hu⟩
  rcases hβ with ⟨v, hv⟩
  refine ⟨u * β + v, ?_⟩
  calc α * β - 1 = (α - 1) * β + (β - 1) := by ring
    _ = ⟨2, 2⟩ * u * β + ⟨2, 2⟩ * v := by rw [hu, hv]
    _ = ⟨2, 2⟩ * (u * β + v) := by ring

private lemma isPrimary_star {α : GaussianInt} (hα : IsPrimary α) : IsPrimary (star α) := by
  rw [isPrimary_iff_mod] at hα ⊢
  rcases hα with ⟨hre, him, hsum⟩
  cases α with
  | mk a b =>
    change a % 2 = 1 ∧ (-b) % 2 = 0 ∧ (a + -b) % 4 = 1
    simp only at hre him hsum
    refine ⟨hre, by omega, by omega⟩

private lemma isPrimary_natCast_of_mod4_eq_one {n : ℕ} (hn : n % 4 = 1) :
    IsPrimary (n : GaussianInt) := by
  rw [isPrimary_iff_mod]
  change (n : ℤ) % 2 = 1 ∧ (0 : ℤ) % 2 = 0 ∧ ((n : ℤ) + 0) % 4 = 1
  omega

private lemma isPrimary_neg_natCast_of_mod4_eq_three {n : ℕ} (hn : n % 4 = 3) :
    IsPrimary (-(n : GaussianInt)) := by
  rw [isPrimary_iff_mod]
  change (-(n : ℤ)) % 2 = 1 ∧ (-(0 : ℤ)) % 2 = 0 ∧ (-(n : ℤ) + -(0 : ℤ)) % 4 = 1
  omega

private lemma isPrimary_pow {α : GaussianInt} (hα : IsPrimary α) (k : ℕ) :
    IsPrimary (α ^ k) := by
  induction k with
  | zero => simpa using isPrimary_one
  | succ k ih => rw [pow_succ]; exact isPrimary_mul ih hα

/-- Affine point count on y^2 = x^3 - m^2 x over ZMod p. -/
private noncomputable def affCount (m p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - ((m : ZMod p) ^ 2) * xy.1)).card

/-- Trace of Frobenius a_p(E_m) = p - affCount m p. -/
private noncomputable def apEm (m p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - (affCount m p : ℤ)

private lemma affCount_eq_sum_quadraticChar (m p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (affCount m p : ℤ) = (p : ℤ) +
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((m : ZMod p) ^ 2) * x) := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold affCount
  have hpart : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 - ((m : ZMod p) ^ 2) * xy.1)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p =>
        y ^ 2 = x ^ 3 - ((m : ZMod p) ^ 2) * x)).card := by
    rw [Finset.card_filter]
    have h1 : (Finset.univ : Finset (ZMod p × ZMod p)) = Finset.univ ×ˢ Finset.univ := rfl
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [hpart, Nat.cast_sum]
  have hterm : ∀ x : ZMod p,
      ((Finset.univ.filter (fun y : ZMod p =>
        y ^ 2 = x ^ 3 - ((m : ZMod p) ^ 2) * x)).card : ℤ) =
      1 + quadraticChar (ZMod p) (x ^ 3 - ((m : ZMod p) ^ 2) * x) := fun x => by
    have hq := quadraticChar_card_sqrts hrc (x ^ 3 - ((m : ZMod p) ^ 2) * x)
    have hZ : ((Finset.univ.filter (fun y : ZMod p =>
          y ^ 2 = x ^ 3 - ((m : ZMod p) ^ 2) * x)).card : ℤ) =
        quadraticChar (ZMod p) (x ^ 3 - ((m : ZMod p) ^ 2) * x) + 1 := by
      simpa [quadraticChar] using hq
    linarith
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]

private lemma apEm_eq_neg_sum (m p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    apEm m p = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((m : ZMod p) ^ 2) * x) := by
  unfold apEm
  rw [affCount_eq_sum_quadraticChar m p hp2]
  ring

private lemma apEm_eq_twist (m p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) :
    apEm m p = jacobiSym m p * apEm 1 p := by
  rw [apEm_eq_neg_sum m p hp2, apEm_eq_neg_sum 1 p hp2]
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h; exact hpm ((ZMod.natCast_eq_zero_iff m p).mp h)
  have hbij : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((m : ZMod p) ^ 2) * x) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (((m : ZMod p) * u) ^ 3 - ((m : ZMod p) ^ 2) * ((m : ZMod p) * u)) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (m : ZMod p) hm0) _ _ (fun _ => rfl)).symm
  rw [hbij]
  have hterm : ∀ u : ZMod p,
      quadraticChar (ZMod p) (((m : ZMod p) * u) ^ 3 - ((m : ZMod p) ^ 2) * ((m : ZMod p) * u)) =
      quadraticChar (ZMod p) (m : ZMod p) * quadraticChar (ZMod p) (u ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * u) := fun u => by
    have heq : ((m : ZMod p) * u) ^ 3 - ((m : ZMod p) ^ 2) * ((m : ZMod p) * u) =
        ((m : ZMod p) ^ 2) * ((m : ZMod p) * (u ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * u)) := by
      push_cast; ring
    rw [heq, map_mul, map_mul, quadraticChar_sq_one' hm0, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hjac : jacobiSym (m : ℤ) p = quadraticChar (ZMod p) (m : ZMod p) := by
    rw [jacobiSym]
    simp [Nat.primeFactorsList_prime hp.out, legendreSym]
  rw [hjac]; ring

private lemma apE1_mod4_eq_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    apEm 1 p = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [apEm_eq_neg_sum 1 p hp2]
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hrc, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) =
      -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x)) := by
    calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x)
        = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * (-x)) :=
          (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)).symm
      _ = ∑ x : ZMod p, quadraticChar (ZMod p) (-1) *
            quadraticChar (ZMod p) (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show (-x) ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * (-x) = (-1) * (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) by ring,
            map_mul]
      _ = -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x)) := by
          rw [← Finset.mul_sum, hneg1, neg_one_mul]
  linarith

/-- Existence of a quartic character χ : ZMod p → ℤ[i] of exact order 4 when p ≡ 1 mod 4. -/
private lemma exists_quartic_char (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ χ : ZMod p → GaussianInt,
      χ 0 = 0 ∧
      χ 1 = 1 ∧
      (∀ x y, χ (x * y) = χ x * χ y) ∧
      (∀ x, x ≠ 0 → χ x * star (χ x) = 1) ∧
      (∀ x, χ x ^ 2 = (quadraticChar (ZMod p) x : GaussianInt)) ∧
      (∀ x, x ≠ 0 → (⟨1, 1⟩ : GaussianInt) ∣ (χ x - 1)) ∧
      (∑ x : ZMod p, χ x = 0) ∧
      (∑ x : ZMod p, χ x ^ 3 = 0) := by
  have hp2 : p ≠ 2 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h4dvd : 4 ∣ orderOf g := by rw [hord]; omega
  -- Define discrete log k(u) ∈ [0, p-1) with g ^ k(u) = u
  have hmem : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := fun u => by
    have hz := hg u
    rw [Subgroup.mem_zpowers_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have hpos : 0 < orderOf g := by rw [hord]; have := hp.out.two_le; omega
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by exact_mod_cast hpos.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf g m, hm]
  classical
  let dlog : (ZMod p)ˣ → ℕ := fun u => (hmem u).choose
  have hdlog : ∀ u : (ZMod p)ˣ, g ^ dlog u = u := fun u => (hmem u).choose_spec
  have hpow_eq : ∀ a b : ℕ, g ^ a = g ^ b → gi ^ a = gi ^ b := fun a b hab => by
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have h4mod : a % 4 = b % 4 := hmod.of_dvd h4dvd
    rw [← Nat.div_add_mod a 4, ← Nat.div_add_mod b 4, h4mod, pow_add, pow_add,
      pow_mul, pow_mul, gi_pow_four, one_pow, one_pow]
  let χ : ZMod p → GaussianInt := fun x =>
    if hx : x = 0 then 0 else gi ^ dlog (Units.mk0 x hx)
  have hχ_unit : ∀ u : (ZMod p)ˣ, χ u = gi ^ dlog u := fun u => by
    simp only [χ, Units.ne_zero, ↓reduceDIte, Units.mk0_val]
  have hχ_mul : ∀ x y : ZMod p, χ (x * y) = χ x * χ y := fun x y => by
    by_cases hx : x = 0
    · simp [χ, hx]
    · by_cases hy : y = 0
      · simp [χ, hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [χ, hx, hy, hxy, ↓reduceDIte]
        rw [← pow_add]
        apply hpow_eq
        rw [hdlog, pow_add, hdlog, hdlog]
        ext; simp
  have hχ_zero : χ 0 = 0 := by simp [χ]
  have hχ_one : χ 1 = 1 := by
    have := hχ_unit 1
    simp only [Units.val_one] at this
    rw [this]
    have h0 : g ^ dlog 1 = g ^ 0 := by rw [hdlog, pow_zero]
    rw [hpow_eq _ 0 h0, pow_zero]
  have hχ_norm : ∀ x : ZMod p, x ≠ 0 → χ x * star (χ x) = 1 := fun x hx => by
    simp only [χ, hx, ↓reduceDIte]
    have : ∀ k : ℕ, gi ^ k * star (gi ^ k) = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, star_mul, star_gi]
        calc gi ^ k * gi * (-gi * star (gi ^ k)) = (gi ^ k * star (gi ^ k)) * (-(gi * gi)) := by ring
          _ = 1 * (-(-1)) := by rw [ih, gi_sq]
          _ = 1 := by ring
    exact this _
  have hχ_g : χ g = gi := by
    rw [hχ_unit g]
    have h1 : g ^ dlog g = g ^ 1 := by rw [hdlog, pow_one]
    rw [hpow_eq _ 1 h1, pow_one]
  have hχ_sq : ∀ x : ZMod p, χ x ^ 2 = (quadraticChar (ZMod p) x : GaussianInt) := fun x => by
    by_cases hx : x = 0
    · simp [hx, hχ_zero]
    · set u : (ZMod p)ˣ := Units.mk0 x hx
      have hgu : (g : ZMod p) ^ dlog u = x := by
        have := congrArg Units.val (hdlog u); simpa [u] using this
      have hχu : χ x = gi ^ dlog u := by simp [χ, hx, u]
      have hqg : quadraticChar (ZMod p) (g : ZMod p) = -1 := by
        rw [quadraticChar_eq_neg_one_iff_not_one g.ne_zero, quadraticChar_one_iff_isSquare g.ne_zero]
        rintro ⟨y, hy⟩
        have hy0 : y ≠ 0 := by intro h; rw [h, mul_zero] at hy; exact g.ne_zero hy
        set v : (ZMod p)ˣ := Units.mk0 y hy0
        have hgv : g ^ (2 * dlog v) = g ^ 1 := by
          rw [mul_comm 2, pow_mul, hdlog v, pow_one]; ext; simpa [v, sq] using hy.symm
        have hmod : 2 * dlog v ≡ 1 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hgv
        have h2mod : (2 * dlog v) % 2 = 1 % 2 := hmod.of_dvd (dvd_trans (by decide : 2 ∣ 4) h4dvd)
        omega
      rw [hχu, ← hgu, map_pow, hqg, ← pow_mul, mul_comm (dlog u) 2, pow_mul, sq, gi_sq]
      norm_cast
  have hχ_mod : ∀ x : ZMod p, x ≠ 0 → (⟨1, 1⟩ : GaussianInt) ∣ (χ x - 1) := fun x hx => by
    simp only [χ, hx, ↓reduceDIte]
    have h4 : ∀ k : ℕ, (⟨1, 1⟩ : GaussianInt) ∣ (gi ^ k - 1) := fun k => by
      have hm : gi ^ k = gi ^ (k % 4) := by
        conv_lhs => rw [← Nat.div_add_mod k 4]
        rw [pow_add, pow_mul, gi_pow_four, one_pow, one_mul]
      rw [hm]
      have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      interval_cases (k % 4)
      · exact ⟨0, by simp⟩
      · exact ⟨⟨0, 1⟩, by ext <;> simp [gi]⟩
      · exact ⟨⟨-1, 1⟩, by ext <;> simp [gi, sq]⟩
      · exact ⟨⟨-1, 0⟩, by ext <;> simp [gi, pow_succ]⟩
    exact h4 _
  have hsum_chi : ∑ x : ZMod p, χ x = 0 := by
    have hmul_sum : χ g * ∑ x : ZMod p, χ x = ∑ x : ZMod p, χ x := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, χ g * χ x = ∑ x : ZMod p, χ ((g : ZMod p) * x) :=
            Finset.sum_congr rfl fun x _ => (hχ_mul _ _).symm
        _ = ∑ x : ZMod p, χ x := Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ (fun _ => rfl)
    have hsub : (gi - 1) * ∑ x : ZMod p, χ x = 0 := by
      rw [sub_mul, one_mul, ← hχ_g, hmul_sum, sub_self]
    have hne : gi - 1 ≠ 0 := by intro h; have := congrArg Zsqrtd.re h; simp [gi] at this
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hsum_chi3 : ∑ x : ZMod p, χ x ^ 3 = 0 := by
    have hmul_sum : χ g ^ 3 * ∑ x : ZMod p, χ x ^ 3 = ∑ x : ZMod p, χ x ^ 3 := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, χ g ^ 3 * χ x ^ 3 = ∑ x : ZMod p, χ ((g : ZMod p) * x) ^ 3 :=
            Finset.sum_congr rfl fun x _ => by rw [hχ_mul, mul_pow]
        _ = ∑ x : ZMod p, χ x ^ 3 := Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ (fun _ => rfl)
    have hsub : (gi ^ 3 - 1) * ∑ x : ZMod p, χ x ^ 3 = 0 := by
      rw [sub_mul, one_mul, ← hχ_g, hmul_sum, sub_self]
    have hne : gi ^ 3 - 1 ≠ 0 := by
      intro h; have := congrArg Zsqrtd.re h; simp [gi, pow_succ] at this
    exact (mul_eq_zero.mp hsub).resolve_left hne
  exact ⟨χ, hχ_zero, hχ_one, hχ_mul, hχ_norm, hχ_sq, hχ_mod, hsum_chi, hsum_chi3⟩

/-- Gauss-Deuring theorem for E_1 : y^2 = x^3 - x at primes p ≡ 1 mod 4:
there exists a primary Gaussian integer J with N(J) = p and a_p(E_1) = 2 * J.re. -/
private lemma exists_primary_jacobi_sum (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ J : GaussianInt, J.norm = (p : ℤ) ∧ IsPrimary J ∧ apEm 1 p = 2 * J.re := by
  have hp2 : p ≠ 2 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨χ, hχ0, hχ1, hχmul, hχnorm, hχsq, hχmod, hsumχ, hsumχ3⟩ := exists_quartic_char p hp4
  let χ₂ : ZMod p → ℤ := fun x => quadraticChar (ZMod p) x
  have hχ₂_neg1 : χ₂ (-1) = 1 := by
    dsimp only [χ₂]; rw [quadraticChar_neg_one hrc, ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]
  have hχ₂_neg : ∀ x : ZMod p, χ₂ (-x) = χ₂ x := fun x => by
    dsimp only [χ₂]; rw [neg_eq_neg_one_mul, map_mul]; change χ₂ (-1) * χ₂ x = χ₂ x
    rw [hχ₂_neg1, one_mul]
  have hχ₂_sum : ∑ x : ZMod p, χ₂ x = 0 := quadraticChar_sum_zero hrc
  -- Define J = - ∑ t : ZMod p, χ t * χ₂ (1 - t)
  let J : GaussianInt := -∑ t : ZMod p, χ t * (χ₂ (1 - t) : GaussianInt)
  -- Step 1: Prove apEm 1 p = 2 * J.re
  have hstar_int : ∀ z : ℤ, star (z : GaussianInt) = (z : GaussianInt) := fun z => by
    ext <;> simp
  have hap : apEm 1 p = 2 * J.re := by
    have hstar : star J = -∑ t : ZMod p, star (χ t) * (χ₂ (1 - t) : GaussianInt) := by
      simp only [J, star_neg, star_sum, star_mul, hstar_int]
      congr 1; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hstar_chi : ∀ t : ZMod p, star (χ t) = (χ₂ t : GaussianInt) * χ t := fun t => by
      by_cases ht : t = 0
      · simp [ht, hχ0]
      · have h1 := hχnorm t ht
        have h2 := hχsq t
        have h4 : (χ₂ t : GaussianInt) * (χ₂ t : GaussianInt) = 1 := by
          norm_cast; rw [← sq]; exact quadraticChar_sq_one ht
        calc star (χ t) = ((χ₂ t : GaussianInt) * (χ₂ t : GaussianInt)) * star (χ t) := by rw [h4, one_mul]
          _ = (χ₂ t : GaussianInt) * (χ t ^ 2 * star (χ t)) := by rw [← h2]; ring
          _ = (χ₂ t : GaussianInt) * (χ t * (χ t * star (χ t))) := by ring
          _ = (χ₂ t : GaussianInt) * χ t := by rw [h1, mul_one]
    have hJ_add : J + star J = -∑ t : ZMod p, (1 + (χ₂ t : GaussianInt)) * χ t * (χ₂ (t - 1) : GaussianInt) := by
      rw [hstar]; simp only [J]
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hstar_chi t, show t - 1 = -(1 - t) by ring, hχ₂_neg (1 - t)]
      ring
    have hsum_sq : (∑ x : ZMod p, (χ₂ (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) : GaussianInt)) =
        ∑ t : ZMod p, (1 + (χ₂ t : GaussianInt)) * χ t * (χ₂ (t - 1) : GaussianInt) := by
      have hfib : ∀ t : ZMod p,
          ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card : GaussianInt) =
          1 + (χ₂ t : GaussianInt) := fun t => by
        have hq := quadraticChar_card_sqrts hrc t
        have hZ : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card : ℤ) = χ₂ t + 1 := by
          simpa [χ₂, quadraticChar] using hq
        have hcast : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card : GaussianInt) =
            ((χ₂ t + 1 : ℤ) : GaussianInt) := by exact_mod_cast hZ
        rw [hcast]; push_cast; ring
      calc ∑ x : ZMod p, (χ₂ (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) : GaussianInt)
          = ∑ x : ZMod p, χ (x ^ 2) * (χ₂ (x ^ 2 - 1) : GaussianInt) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [show x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x = x * (x ^ 2 - 1) by push_cast; ring,
              show χ₂ (x * (x ^ 2 - 1)) = χ₂ x * χ₂ (x ^ 2 - 1) by exact map_mul _ _ _,
              Int.cast_mul, ← hχsq x, show χ x ^ 2 = χ (x ^ 2) by rw [sq, sq, hχmul]]
        _ = ∑ t : ZMod p, ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = t),
              χ t * (χ₂ (t - 1) : GaussianInt) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
        _ = ∑ t : ZMod p, (1 + (χ₂ t : GaussianInt)) * χ t * (χ₂ (t - 1) : GaussianInt) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, hfib t, mul_assoc]
    have hre : (J + star J).re = 2 * J.re := by cases J; simp [two_mul]
    rw [apEm_eq_neg_sum 1 p hp2]
    have hcast : (-∑ x : ZMod p, χ₂ (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) : ℤ) = (J + star J).re := by
      rw [hJ_add, ← hsum_sq, ← Int.cast_sum, ← Int.cast_neg]
      rfl
    change -∑ x : ZMod p, χ₂ (x ^ 3 - ((1 : ℕ) : ZMod p) ^ 2 * x) = 2 * J.re
    linarith
  -- Step 2: Prove J.norm = p via ∑_s J_s * star J_s
  have hnorm : J.norm = (p : ℤ) := by
    let Js : ZMod p → GaussianInt := fun s => ∑ x : ZMod p, χ x * (χ₂ (s - x) : GaussianInt)
    have hJ0 : Js 0 = 0 := by
      dsimp only [Js]
      have : ∀ x : ZMod p, χ x * (χ₂ (0 - x) : GaussianInt) = χ x ^ 3 := fun x => by
        rw [zero_sub, hχ₂_neg x, ← hχsq x]; ring
      simp_rw [this]; exact hsumχ3
    have hJ1 : Js 1 = -J := by simp [Js, J]
    have hJs_scale : ∀ s : ZMod p, s ≠ 0 → Js s * star (Js s) = J * star J := fun s hs => by
      have hJs : Js s = χ s * (χ₂ s : GaussianInt) * Js 1 := by
        dsimp only [Js]
        rw [Finset.mul_sum]
        calc ∑ x : ZMod p, χ x * (χ₂ (s - x) : GaussianInt)
            = ∑ y : ZMod p, χ (s * y) * (χ₂ (s - s * y) : GaussianInt) :=
              (Fintype.sum_equiv (Equiv.mulLeft₀ s hs) _ _ (fun _ => rfl)).symm
          _ = ∑ y : ZMod p, χ s * (χ₂ s : GaussianInt) * (χ y * (χ₂ (1 - y) : GaussianInt)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hχmul, show s - s * y = s * (1 - y) by ring,
                show χ₂ (s * (1 - y)) = χ₂ s * χ₂ (1 - y) by exact map_mul _ _ _, Int.cast_mul]
              ring
      rw [hJs, hJ1, star_mul, star_mul, star_neg, hstar_int]
      have hχ₂_sq : (χ₂ s : GaussianInt) * (χ₂ s : GaussianInt) = 1 := by
        norm_cast; rw [← sq]; exact quadraticChar_sq_one hs
      calc χ s * (χ₂ s : GaussianInt) * -J * (-star J * ((χ₂ s : GaussianInt) * star (χ s)))
          = (χ s * star (χ s)) * ((χ₂ s : GaussianInt) * (χ₂ s : GaussianInt)) * (J * star J) := by ring
        _ = J * star J := by rw [hχnorm s hs, hχ₂_sq, one_mul, one_mul]
    have hLHS : ∑ s : ZMod p, Js s * star (Js s) = ((p - 1 : ℕ) : GaussianInt) * (J * star J) := by
      have h1 : ∀ s : ZMod p, Js s * star (Js s) = if s = 0 then 0 else J * star J := fun s => by
        by_cases hs : s = 0
        · simp [hs, hJ0]
        · simp [hs, hJs_scale s hs]
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun s : ZMod p => ¬ s = 0)).card = p - 1 := by
        have hcompl : Finset.univ.filter (fun s : ZMod p => s ≠ 0) = Finset.univ.erase 0 := by
          ext s; simp
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [hcard]
    have hinner : ∀ x y : ZMod p, ∑ s : ZMod p, χ₂ (s - x) * χ₂ (s - y) = if x = y then (p : ℤ) - 1 else -1 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        have h1 : ∀ s : ZMod p, χ₂ (s - x) * χ₂ (s - x) = if s = x then 0 else 1 := fun s => by
          by_cases hs : s = x
          · simp [hs, χ₂]
          · have hne : s - x ≠ 0 := sub_ne_zero.mpr hs
            simp only [hs, ↓reduceIte, ← sq]
            exact quadraticChar_sq_one hne
        simp_rw [h1]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun s : ZMod p => ¬ s = x)).card = p - 1 := by
          have : Finset.univ.filter (fun s : ZMod p => s ≠ x) = Finset.univ.erase x := by ext s; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        rw [hcard]; have := hp.out.one_lt; exact Int.ofNat_sub this.le
      · simp only [hxy, ↓reduceIte]
        have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
        -- Reindex u = s - x
        calc ∑ s : ZMod p, χ₂ (s - x) * χ₂ (s - y)
            = ∑ u : ZMod p, χ₂ u * χ₂ (u + (x - y)) :=
              Fintype.sum_equiv (Equiv.subRight x) _ _ (fun s => by
                change χ₂ (s - x) * χ₂ (s - y) = χ₂ (s - x) * χ₂ (s - x + (x - y))
                congr 2; ring)
          _ = ∑ u ∈ Finset.univ.erase (0 : ZMod p), χ₂ (1 + (x - y) * u⁻¹) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
              have h0 : χ₂ 0 * χ₂ (0 + (x - y)) = 0 := by simp [χ₂]
              rw [h0, zero_add]
              refine Finset.sum_congr rfl fun u hu => ?_
              have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
              have hsq : χ₂ u * χ₂ u = 1 := by rw [← sq]; exact quadraticChar_sq_one hu0
              have hmul : χ₂ u * χ₂ (u + (x - y)) = χ₂ (u⁻¹) * χ₂ (u + (x - y)) := by
                have hinv : χ₂ (u⁻¹) = χ₂ u := by
                  have h1 : χ₂ u * χ₂ (u⁻¹) = 1 := by
                    rw [show χ₂ u * χ₂ (u⁻¹) = χ₂ (u * u⁻¹) from (map_mul _ _ _).symm, mul_inv_cancel₀ hu0]; simp [χ₂]
                  calc χ₂ (u⁻¹) = (χ₂ u * χ₂ u) * χ₂ (u⁻¹) := by rw [hsq, one_mul]
                    _ = χ₂ u * (χ₂ u * χ₂ (u⁻¹)) := by ring
                    _ = χ₂ u := by rw [h1, mul_one]
                rw [hinv]
              rw [hmul, show χ₂ (u⁻¹) * χ₂ (u + (x - y)) = χ₂ (u⁻¹ * (u + (x - y))) from (map_mul _ _ _).symm]
              congr 1; rw [mul_add, inv_mul_cancel₀ hu0, mul_comm]
          _ = ∑ v ∈ Finset.univ.erase (1 : ZMod p), χ₂ v := by
              refine Finset.sum_bij (fun u _ => 1 + (x - y) * u⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro u hu
                have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
                rw [Finset.mem_erase]
                refine ⟨?_, Finset.mem_univ _⟩
                intro h1
                have : (x - y) * u⁻¹ = 0 := by linear_combination h1
                exact mul_ne_zero hd (inv_ne_zero hu0) this
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 : (x - y) * u₁⁻¹ = (x - y) * u₂⁻¹ := by linear_combination heq
                have h2 : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hd h1
                exact inv_injective h2
              · intro v hv
                have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
                have hv0 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
                refine ⟨(x - y) * (v - 1)⁻¹, ?_, ?_⟩
                · rw [Finset.mem_erase]; exact ⟨mul_ne_zero hd (inv_ne_zero hv0), Finset.mem_univ _⟩
                · rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]; ring
          _ = -1 := by
              have h1 := Finset.add_sum_erase Finset.univ (fun v : ZMod p => χ₂ v) (Finset.mem_univ (1 : ZMod p))
              rw [hχ₂_sum] at h1
              have hchi1 : χ₂ 1 = 1 := by simp [χ₂]
              linarith
    have hRHS : ∑ s : ZMod p, Js s * star (Js s) = ((p : ℕ) : GaussianInt) * ((p - 1 : ℕ) : GaussianInt) := by
      have hexp : ∑ s : ZMod p, Js s * star (Js s) =
          ∑ x : ZMod p, ∑ y : ZMod p, χ x * star (χ y) *
            ((∑ s : ZMod p, χ₂ (s - x) * χ₂ (s - y) : ℤ) : GaussianInt) := by
        have hterm : ∀ s : ZMod p, Js s * star (Js s) =
            ∑ x : ZMod p, ∑ y : ZMod p,
              χ x * star (χ y) * ((χ₂ (s - x) * χ₂ (s - y) : ℤ) : GaussianInt) := fun s => by
          dsimp only [Js]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul, hstar_int, Int.cast_mul]; ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Int.cast_sum, Finset.mul_sum]
      rw [hexp]
      simp_rw [hinner]
      have hsplit : ∀ x y : ZMod p,
          χ x * star (χ y) * (((if x = y then (p : ℤ) - 1 else -1) : ℤ) : GaussianInt) =
          (if x = y then ((p : ℤ) : GaussianInt) * (χ x * star (χ x)) else 0) - χ x * star (χ y) := fun x y => by
        split_ifs with h
        · subst h; push_cast; ring
        · push_cast; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have hzero : ∑ x : ZMod p, ∑ y : ZMod p, χ x * star (χ y) = 0 := by
        have : ∀ x : ZMod p, ∑ y : ZMod p, χ x * star (χ y) = χ x * star (∑ y : ZMod p, χ y) := fun x => by
          rw [star_sum, Finset.mul_sum]
        simp_rw [this, hsumχ, star_zero, mul_zero, Finset.sum_const_zero]
      rw [hzero, sub_zero, ← Finset.mul_sum]
      have hsum_norm : ∑ x : ZMod p, χ x * star (χ x) = ((p - 1 : ℕ) : GaussianInt) := by
        have h1 : ∀ x : ZMod p, χ x * star (χ x) = if x = 0 then 0 else 1 := fun x => by
          by_cases hx : x = 0
          · simp [hx, hχ0]
          · simp [hx, hχnorm x hx]
        simp_rw [h1]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
          have : Finset.univ.filter (fun x : ZMod p => x ≠ 0) = Finset.univ.erase 0 := by ext s; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        rw [this]
      rw [hsum_norm]; simp
    have heq : ((p - 1 : ℕ) : GaussianInt) * (J * star J) = ((p - 1 : ℕ) : GaussianInt) * ((p : ℕ) : GaussianInt) := by
      rw [← hLHS, hRHS, mul_comm]
    have hp1ne : ((p - 1 : ℕ) : GaussianInt) ≠ 0 := by
      intro h; have := congrArg Zsqrtd.re h
      have h2 := hp.out.two_le; simp at this; omega
    have hmul_eq : J * star J = ((p : ℕ) : GaussianInt) := mul_left_cancel₀ hp1ne heq
    have hre := congrArg Zsqrtd.re hmul_eq
    simpa [Zsqrtd.norm] using hre
  -- Step 3: Prove IsPrimary J via ∑_{t ≠ 0, 1} (χ t - 1)(χ₂ (1 - t) - 1) ≡ 0 mod (2 + 2i)
  have hprim : IsPrimary J := by
    let S : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase 1
    have hdvd_term : ∀ t ∈ S, (⟨2, 2⟩ : GaussianInt) ∣ (χ t - 1) * ((χ₂ (1 - t) : GaussianInt) - 1) := fun t ht => by
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have h1 : (⟨1, 1⟩ : GaussianInt) ∣ (χ t - 1) := hχmod t ht0
      have h2 : (2 : GaussianInt) ∣ ((χ₂ (1 - t) : GaussianInt) - 1) := by
        have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
        rcases quadraticChar_dichotomy hne with h | h
        · exact ⟨0, by dsimp only [χ₂]; rw [h]; simp⟩
        · exact ⟨-1, by dsimp only [χ₂]; rw [h]; push_cast; ring⟩
      rcases h1 with ⟨u, hu⟩
      rcases h2 with ⟨v, hv⟩
      refine ⟨u * v, ?_⟩
      rw [hu, hv]
      have : (⟨2, 2⟩ : GaussianInt) = ⟨1, 1⟩ * 2 := by ext <;> simp
      rw [this]; ring
    have hdvd_sum : (⟨2, 2⟩ : GaussianInt) ∣ ∑ t ∈ S, (χ t - 1) * ((χ₂ (1 - t) : GaussianInt) - 1) :=
      Finset.dvd_sum hdvd_term
    have hcardS : (S.card : GaussianInt) = ((p : ℤ) - 2 : GaussianInt) := by
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by
        rw [Finset.mem_erase]; exact ⟨one_ne_zero, Finset.mem_univ _⟩
      have hcard : S.card = p - 2 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
        omega
      rw [hcard]; have := hp.out.two_le
      have hZ : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      exact_mod_cast hZ
    have hsum1 : ∑ t ∈ S, χ t * (χ₂ (1 - t) : GaussianInt) = -J := by
      dsimp only [J]; rw [neg_neg]
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by
        rw [Finset.mem_erase]; exact ⟨one_ne_zero, Finset.mem_univ _⟩
      have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
        (fun t : ZMod p => χ t * (χ₂ (1 - t) : GaussianInt)) h1mem
      have h0 := Finset.add_sum_erase Finset.univ
        (fun t : ZMod p => χ t * (χ₂ (1 - t) : GaussianInt)) (Finset.mem_univ (0 : ZMod p))
      have hz0 : χ 0 * (χ₂ (1 - 0) : GaussianInt) = 0 := by simp [hχ0]
      have hz1 : χ 1 * (χ₂ (1 - 1) : GaussianInt) = 0 := by simp [χ₂]
      rw [hz1, zero_add] at h1
      rw [hz0, zero_add] at h0
      exact h1.trans h0
    have hsum2 : ∑ t ∈ S, χ t = -1 := by
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by
        rw [Finset.mem_erase]; exact ⟨one_ne_zero, Finset.mem_univ _⟩
      have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) χ h1mem
      have h0 := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod p))
      rw [hχ0, zero_add, hsumχ] at h0
      rw [h0, hχ1] at h1
      calc ∑ t ∈ S, χ t = (1 + ∑ t ∈ S, χ t) - 1 := by ring
        _ = 0 - 1 := by rw [h1]
        _ = -1 := by ring
    have hsum3 : ∑ t ∈ S, (χ₂ (1 - t) : GaussianInt) = -1 := by
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by
        rw [Finset.mem_erase]; exact ⟨one_ne_zero, Finset.mem_univ _⟩
      have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) (fun t => (χ₂ (1 - t) : GaussianInt)) h1mem
      have h0 := Finset.add_sum_erase Finset.univ (fun t => (χ₂ (1 - t) : GaussianInt)) (Finset.mem_univ (0 : ZMod p))
      have hall : ∑ t : ZMod p, (χ₂ (1 - t) : GaussianInt) = 0 := by
        have hbij : ∑ t : ZMod p, χ₂ (1 - t) = ∑ u : ZMod p, χ₂ u :=
          Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ (fun _ => rfl)
        rw [← Int.cast_sum, hbij, hχ₂_sum, Int.cast_zero]
      have hz0 : (χ₂ (1 - 0) : GaussianInt) = 1 := by simp [χ₂]
      have hz1 : (χ₂ (1 - 1) : GaussianInt) = 0 := by simp [χ₂]
      rw [hz0, hall] at h0
      rw [hz1, zero_add] at h1
      calc ∑ t ∈ S, (χ₂ (1 - t) : GaussianInt) = (1 + ∑ t ∈ S, (χ₂ (1 - t) : GaussianInt)) - 1 := by ring
        _ = 0 - 1 := by rw [h1, h0]
        _ = -1 := by ring
    have hexpand : ∑ t ∈ S, (χ t - 1) * ((χ₂ (1 - t) : GaussianInt) - 1) = ((p : ℤ) : GaussianInt) - J := by
      have hterm : ∀ t ∈ S, (χ t - 1) * ((χ₂ (1 - t) : GaussianInt) - 1) =
          χ t * (χ₂ (1 - t) : GaussianInt) - χ t - (χ₂ (1 - t) : GaussianInt) + 1 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hsum1, hsum2, hsum3, Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
      ring
    rw [hexpand] at hdvd_sum
    have hp1 : IsPrimary ((p : ℕ) : GaussianInt) := isPrimary_natCast_of_mod4_eq_one hp4
    rcases hp1 with ⟨u, hu⟩
    rcases hdvd_sum with ⟨v, hv⟩
    refine ⟨u - v, ?_⟩
    have hcast : ((p : ℤ) : GaussianInt) = ((p : ℕ) : GaussianInt) := by simp
    rw [hcast] at hv
    calc J - 1 = (((p : ℕ) : GaussianInt) - 1) - (((p : ℕ) : GaussianInt) - J) := by ring
      _ = ⟨2, 2⟩ * u - ⟨2, 2⟩ * v := by rw [hu, hv]
      _ = ⟨2, 2⟩ * (u - v) := by ring
  exact ⟨J, hnorm, hprim, hap⟩

/-! Part 2: Grossencharacter psi_m, Hecke coefficients, multiplicativity, and prime-power formulas -/

/-- The unique unit u ∈ {1, -1, i, -i} making u * α primary when α has odd norm, else 0. -/
private def primUnit (α : GaussianInt) : GaussianInt :=
  if α.re % 2 = 1 ∧ α.im % 2 = 0 then
    if (α.re + α.im) % 4 = 1 then 1 else -1
  else if α.re % 2 = 0 ∧ α.im % 2 = 1 then
    if (α.im - α.re) % 4 = 1 then -gi else gi
  else 0

private lemma norm_gaussianInt_eq (α : GaussianInt) :
    α.norm = α.re ^ 2 + α.im ^ 2 := by
  simp [Zsqrtd.norm, sq]

private lemma norm_pow_eq (α : GaussianInt) (k : ℕ) : (α ^ k).norm = α.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma odd_norm_iff (α : GaussianInt) :
    Odd α.norm ↔ (α.re % 2 = 1 ∧ α.im % 2 = 0) ∨ (α.re % 2 = 0 ∧ α.im % 2 = 1) := by
  rw [norm_gaussianInt_eq, Int.odd_iff]
  have h1 : α.re ^ 2 % 2 = α.re % 2 := by
    rw [sq, Int.mul_emod]
    have : α.re % 2 = 0 ∨ α.re % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have h2 : α.im ^ 2 % 2 = α.im % 2 := by
    rw [sq, Int.mul_emod]
    have : α.im % 2 = 0 ∨ α.im % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  omega

private lemma isUnit_of_norm_eq_one {u : GaussianInt} (hnorm : u.norm = 1) :
    u = 1 ∨ u = -1 ∨ u = gi ∨ u = -gi := by
  rw [norm_gaussianInt_eq] at hnorm
  have h1 : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  rcases hre with h | h | h
  · have him : u.im = 0 := by nlinarith
    right; left; ext <;> simp [h, him]
  · have him : u.im = 1 ∨ u.im = -1 := by
      have : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
      rcases this with hi | hi | hi
      · exact Or.inr hi
      · exfalso; nlinarith
      · exact Or.inl hi
    rcases him with him | him
    · right; right; left; ext <;> simp [gi, h, him]
    · right; right; right; ext <;> simp [gi, h, him]
  · have him : u.im = 0 := by nlinarith
    left; ext <;> simp [h, him]

private lemma isUnit_gaussianInt_iff (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = gi ∨ u = -gi := by
  constructor
  · intro hu
    have hnorm : u.norm = 1 := by
      rcases hu with ⟨⟨a, b, hab, _⟩, rfl⟩
      have h1 : a.norm * b.norm = 1 := by
        have := congrArg Zsqrtd.norm hab; simpa [Zsqrtd.norm_mul] using this
      have ha : 0 ≤ a.norm := GaussianInt.norm_nonneg a
      have hb : 0 ≤ b.norm := GaussianInt.norm_nonneg b
      have hb1 : 1 ≤ b.norm := by nlinarith
      nlinarith
    exact isUnit_of_norm_eq_one hnorm
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact ⟨⟨gi, -gi, by rw [mul_neg, gi_sq]; ring, by rw [neg_mul, gi_sq]; ring⟩, rfl⟩
    · exact ⟨⟨-gi, gi, by rw [neg_mul, gi_sq]; ring, by rw [mul_neg, gi_sq]; ring⟩, rfl⟩

private lemma isPrimary_odd_norm {α : GaussianInt} (hα : IsPrimary α) : Odd α.norm := by
  rw [odd_norm_iff]; left; exact ⟨(isPrimary_iff_mod α).mp hα |>.1, (isPrimary_iff_mod α).mp hα |>.2.1⟩

private lemma isPrimary_unit_unique {α u : GaussianInt} (hα : IsPrimary α) (hu : IsUnit u)
    (huα : IsPrimary (u * α)) : u = 1 := by
  rw [isPrimary_iff_mod] at hα huα
  rcases hα with ⟨hre, him, hsum⟩
  rcases (isUnit_gaussianInt_iff u).mp hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; rcases huα with ⟨_, _, h⟩
    have h1 : (-1 * α).re = -α.re := by simp
    have h2 : (-1 * α).im = -α.im := by simp
    rw [h1, h2] at h; omega
  · exfalso; rcases huα with ⟨h1, _, _⟩
    have : (gi * α).re = -α.im := by simp [gi]
    rw [this] at h1; omega
  · exfalso; rcases huα with ⟨h1, _, _⟩
    have : (-gi * α).re = α.im := by simp [gi]
    rw [this] at h1; omega

private lemma primUnit_isUnit {α : GaussianInt} (hα : Odd α.norm) : IsUnit (primUnit α) := by
  rw [odd_norm_iff] at hα
  unfold primUnit
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos ⟨h1, h2⟩]
    split_ifs <;> rw [isUnit_gaussianInt_iff] <;> simp
  · have hnot : ¬ (α.re % 2 = 1 ∧ α.im % 2 = 0) := by omega
    rw [if_neg hnot, if_pos ⟨h1, h2⟩]
    split_ifs <;> rw [isUnit_gaussianInt_iff] <;> simp

private lemma isPrimary_primUnit_mul {α : GaussianInt} (hα : Odd α.norm) :
    IsPrimary (primUnit α * α) := by
  rw [odd_norm_iff] at hα
  rw [isPrimary_iff_mod]
  unfold primUnit
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos ⟨h1, h2⟩]
    split_ifs with h3
    · simp only [one_mul]; exact ⟨h1, h2, h3⟩
    · have : (-1 * α).re = -α.re ∧ (-1 * α).im = -α.im := by simp
      rw [this.1, this.2]; omega
  · have hnot : ¬ (α.re % 2 = 1 ∧ α.im % 2 = 0) := by omega
    rw [if_neg hnot, if_pos ⟨h1, h2⟩]
    split_ifs with h3
    · have : (-gi * α).re = α.im ∧ (-gi * α).im = -α.re := by simp [gi]
      rw [this.1, this.2]; omega
    · have : (gi * α).re = -α.im ∧ (gi * α).im = α.re := by simp [gi]
      rw [this.1, this.2]; omega

private lemma primUnit_eq_one_of_isPrimary {α : GaussianInt} (hα : IsPrimary α) :
    primUnit α = 1 :=
  isPrimary_unit_unique hα (primUnit_isUnit (isPrimary_odd_norm hα))
    (isPrimary_primUnit_mul (isPrimary_odd_norm hα))

private lemma primUnit_unit_mul {u α : GaussianInt} (hu : IsUnit u) (hα : Odd α.norm) :
    primUnit (u * α) * (u * α) = primUnit α * α := by
  have hunorm : u.norm = 1 := by
    rcases (isUnit_gaussianInt_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp [Zsqrtd.norm, gi]
  have huα : Odd (u * α).norm := by rw [Zsqrtd.norm_mul, hunorm, one_mul]; exact hα
  have hp1 := isPrimary_primUnit_mul hα
  have hp2 := isPrimary_primUnit_mul huα
  rcases primUnit_isUnit hα with ⟨v, hv⟩
  have hv_inv : IsUnit (primUnit (u * α) * u * (v⁻¹ : GaussianIntˣ)) :=
    ((primUnit_isUnit huα).mul hu).mul v⁻¹.isUnit
  have hrew : (primUnit (u * α) * u * (v⁻¹ : GaussianIntˣ)) * (primUnit α * α) =
      primUnit (u * α) * (u * α) := by
    rw [← hv]
    have hmul : ((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt) = 1 := by
      exact_mod_cast v.inv_mul
    calc primUnit (u * α) * u * (v⁻¹ : GaussianIntˣ) * ((v : GaussianInt) * α)
        = primUnit (u * α) * u * (((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt)) * α := by ring
      _ = primUnit (u * α) * (u * α) := by rw [hmul]; ring
  have heq1 : primUnit (u * α) * u * (v⁻¹ : GaussianIntˣ) = 1 :=
    isPrimary_unit_unique hp1 hv_inv (by rw [hrew]; exact hp2)
  rw [← hrew, heq1, one_mul]

private lemma primUnit_mul_mul {α β : GaussianInt} (hα : Odd α.norm) (hβ : Odd β.norm) :
    primUnit (α * β) * (α * β) = (primUnit α * α) * (primUnit β * β) := by
  have hαβ : Odd (α * β).norm := by rw [Zsqrtd.norm_mul]; exact hα.mul hβ
  have hp1 := isPrimary_mul (isPrimary_primUnit_mul hα) (isPrimary_primUnit_mul hβ)
  have hp2 := isPrimary_primUnit_mul hαβ
  rcases primUnit_isUnit hα with ⟨v₁, hv₁⟩
  rcases primUnit_isUnit hβ with ⟨v₂, hv₂⟩
  have hunit : IsUnit (primUnit (α * β) * (v₁⁻¹ : GaussianIntˣ) * (v₂⁻¹ : GaussianIntˣ)) :=
    ((primUnit_isUnit hαβ).mul v₁⁻¹.isUnit).mul v₂⁻¹.isUnit
  have hrew : (primUnit (α * β) * (v₁⁻¹ : GaussianIntˣ) * (v₂⁻¹ : GaussianIntˣ)) *
      ((primUnit α * α) * (primUnit β * β)) = primUnit (α * β) * (α * β) := by
    rw [← hv₁, ← hv₂]
    have h1 : ((v₁⁻¹ : GaussianIntˣ) : GaussianInt) * (v₁ : GaussianInt) = 1 := by exact_mod_cast v₁.inv_mul
    have h2 : ((v₂⁻¹ : GaussianIntˣ) : GaussianInt) * (v₂ : GaussianInt) = 1 := by exact_mod_cast v₂.inv_mul
    calc primUnit (α * β) * (v₁⁻¹ : GaussianIntˣ) * (v₂⁻¹ : GaussianIntˣ) * ((v₁ : GaussianInt) * α * ((v₂ : GaussianInt) * β))
        = primUnit (α * β) * (((v₁⁻¹ : GaussianIntˣ) : GaussianInt) * (v₁ : GaussianInt)) *
          (((v₂⁻¹ : GaussianIntˣ) : GaussianInt) * (v₂ : GaussianInt)) * (α * β) := by ring
      _ = primUnit (α * β) * (α * β) := by rw [h1, h2]; ring
  have heq1 : primUnit (α * β) * (v₁⁻¹ : GaussianIntˣ) * (v₂⁻¹ : GaussianIntˣ) = 1 :=
    isPrimary_unit_unique hp1 hunit (by rw [hrew]; exact hp2)
  rw [← hrew, heq1, one_mul]

private lemma primUnit_star_mul {α : GaussianInt} (hα : Odd α.norm) :
    primUnit (star α) * star α = star (primUnit α * α) := by
  have hsα : Odd (star α).norm := by
    have : (star α).norm = α.norm := by cases α; simp [Zsqrtd.norm]
    rwa [this]
  have hp1 := isPrimary_star (isPrimary_primUnit_mul hα)
  have hp2 := isPrimary_primUnit_mul hsα
  have hsu : IsUnit (star (primUnit α)) := by
    rcases (isUnit_gaussianInt_iff (primUnit α)).mp (primUnit_isUnit hα) with h | h | h | h
    · rw [h, star_one]; exact isUnit_one
    · rw [h, star_neg, star_one]; exact isUnit_one.neg
    · rw [h, star_gi]; rw [isUnit_gaussianInt_iff]; simp
    · rw [h, star_neg, star_gi, neg_neg]; rw [isUnit_gaussianInt_iff]; simp
  rcases hsu with ⟨v, hv⟩
  have hunit : IsUnit (primUnit (star α) * (v⁻¹ : GaussianIntˣ)) :=
    (primUnit_isUnit hsα).mul v⁻¹.isUnit
  have hrew : (primUnit (star α) * (v⁻¹ : GaussianIntˣ)) * star (primUnit α * α) =
      primUnit (star α) * star α := by
    rw [star_mul, mul_comm (star α), ← hv]
    have h1 : ((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt) = 1 := by exact_mod_cast v.inv_mul
    calc primUnit (star α) * (v⁻¹ : GaussianIntˣ) * ((v : GaussianInt) * star α)
        = primUnit (star α) * (((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt)) * star α := by ring
      _ = primUnit (star α) * star α := by rw [h1]; ring
  have heq1 := isPrimary_unit_unique hp1 hunit (by rw [hrew]; exact hp2)
  rw [← hrew, heq1, one_mul]

private lemma primUnit_mod4 {α β : GaussianInt}
    (hre : α.re % 4 = β.re % 4) (him : α.im % 4 = β.im % 4) :
    primUnit α = primUnit β := by
  unfold primUnit
  have h1 : α.re % 2 = β.re % 2 := by omega
  have h2 : α.im % 2 = β.im % 2 := by omega
  have h3 : (α.re + α.im) % 4 = (β.re + β.im) % 4 := by omega
  have h4 : (α.im - α.re) % 4 = (β.im - β.re) % 4 := by omega
  rw [h1, h2, h3, h4]

/-- The Grossencharacter ψ_m on ℤ[i] associated to E_m : y^2 = x^3 - m^2 x. -/
private def psi (m : ℕ) (α : GaussianInt) : GaussianInt :=
  if Odd α.norm then (jacobiSym α.norm m : GaussianInt) * (primUnit α * α) else 0

private lemma psi_mul (m : ℕ) (α β : GaussianInt) :
    psi m (α * β) = psi m α * psi m β := by
  unfold psi
  by_cases hα : Odd α.norm
  · by_cases hβ : Odd β.norm
    · have hαβ : Odd (α * β).norm := by rw [Zsqrtd.norm_mul]; exact hα.mul hβ
      rw [if_pos hαβ, if_pos hα, if_pos hβ, Zsqrtd.norm_mul, jacobiSym.mul_left, Int.cast_mul,
        primUnit_mul_mul hα hβ]
      ring
    · have hnot : ¬ Odd (α * β).norm := by
        rw [Zsqrtd.norm_mul, Int.odd_iff, Int.mul_emod]
        rw [Int.odd_iff] at hβ
        have : β.norm % 2 = 0 := by omega
        rw [this, mul_zero, Int.zero_emod]; decide
      rw [if_neg hnot, if_neg hβ, mul_zero]
  · have hnot : ¬ Odd (α * β).norm := by
      rw [Zsqrtd.norm_mul, Int.odd_iff, Int.mul_emod]
      rw [Int.odd_iff] at hα
      have : α.norm % 2 = 0 := by omega
      rw [this, zero_mul, Int.zero_emod]; decide
    rw [if_neg hnot, if_neg hα, zero_mul]

private lemma psi_unit_mul (m : ℕ) {u : GaussianInt} (hu : IsUnit u) (α : GaussianInt) :
    psi m (u * α) = psi m α := by
  have hunorm : u.norm = 1 := by
    rcases (isUnit_gaussianInt_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp [Zsqrtd.norm, gi]
  unfold psi
  rw [Zsqrtd.norm_mul, hunorm, one_mul]
  by_cases hα : Odd α.norm
  · simp only [hα, ↓reduceIte, primUnit_unit_mul hu hα]
  · simp only [hα, ↓reduceIte]

private lemma psi_star (m : ℕ) (α : GaussianInt) :
    psi m (star α) = star (psi m α) := by
  have hsn : (star α).norm = α.norm := by cases α; simp [Zsqrtd.norm]
  have hsi : ∀ z : ℤ, star (z : GaussianInt) = (z : GaussianInt) := fun z => by ext <;> simp
  unfold psi
  rw [hsn]
  by_cases hα : Odd α.norm
  · simp only [hα, ↓reduceIte, star_mul, hsi, primUnit_star_mul hα, mul_comm]
  · simp only [hα, ↓reduceIte, star_zero]

private lemma psi_of_isPrimary (m : ℕ) {α : GaussianInt} (hα : IsPrimary α) :
    psi m α = (jacobiSym α.norm m : GaussianInt) * α := by
  unfold psi
  simp only [isPrimary_odd_norm hα, ↓reduceIte, primUnit_eq_one_of_isPrimary hα, one_mul]

/-- The periodic multiplier η_m(r₁, r₂) mod 4m such that ψ_m(a + bi) = η_m(a mod 4m, b mod 4m) * (a + bi). -/
private def etaChar (m : ℕ) (r₁ r₂ : ℤ) : GaussianInt :=
  if (r₁ % 2 = 1 ∧ r₂ % 2 = 0) ∨ (r₁ % 2 = 0 ∧ r₂ % 2 = 1) then
    (jacobiSym (r₁ ^ 2 + r₂ ^ 2) m : GaussianInt) * primUnit ⟨r₁, r₂⟩
  else 0

private lemma psi_eq_etaChar_mul {m : ℕ} (hm : 1 ≤ m) (α : GaussianInt) :
    psi m α = etaChar m (α.re % (4 * m : ℤ)) (α.im % (4 * m : ℤ)) * α := by
  set N : ℤ := 4 * m
  have hNpos : 0 < N := by positivity
  have hre4 : (α.re % N) % 4 = α.re % 4 := by
    have : (4 : ℤ) ∣ N := ⟨m, rfl⟩
    exact Int.emod_emod_of_dvd α.re this
  have him4 : (α.im % N) % 4 = α.im % 4 := by
    have : (4 : ℤ) ∣ N := ⟨m, rfl⟩
    exact Int.emod_emod_of_dvd α.im this
  have hre2 : (α.re % N) % 2 = α.re % 2 := by omega
  have him2 : (α.im % N) % 2 = α.im % 2 := by omega
  have hrem : (α.re % N) % (m : ℤ) = α.re % (m : ℤ) :=
    Int.emod_emod_of_dvd α.re ⟨4, by ring⟩
  have himm : (α.im % N) % (m : ℤ) = α.im % (m : ℤ) :=
    Int.emod_emod_of_dvd α.im ⟨4, by ring⟩
  have hjac : jacobiSym α.norm m = jacobiSym ((α.re % N) ^ 2 + (α.im % N) ^ 2) m := by
    rw [norm_gaussianInt_eq]
    apply jacobiSym.mod_left'
    have hsq : ∀ x : ℤ, (x % N) ^ 2 % (m : ℤ) = x ^ 2 % (m : ℤ) := fun x => by
      have hm_mod : (x % N) % (m : ℤ) = x % (m : ℤ) := Int.emod_emod_of_dvd x ⟨4, by ring⟩
      rw [sq, sq, Int.mul_emod, hm_mod, ← Int.mul_emod]
    rw [Int.add_emod, Int.add_emod ((α.re % N) ^ 2), hsq α.re, hsq α.im]
  have hpu : primUnit ⟨α.re % N, α.im % N⟩ = primUnit α :=
    primUnit_mod4 hre4 him4
  unfold psi etaChar
  by_cases h : (α.re % 2 = 1 ∧ α.im % 2 = 0) ∨ (α.re % 2 = 0 ∧ α.im % 2 = 1)
  · have hodd : Odd α.norm := (odd_norm_iff α).mpr h
    have h' : (α.re % N % 2 = 1 ∧ α.im % N % 2 = 0) ∨ (α.re % N % 2 = 0 ∧ α.im % N % 2 = 1) := by
      rwa [hre2, him2]
    rw [if_pos hodd, if_pos h', hjac, hpu, mul_assoc]
  · have hnot : ¬ Odd α.norm := fun ho => h ((odd_norm_iff α).mp ho)
    have hnot' : ¬ ((α.re % N % 2 = 1 ∧ α.im % N % 2 = 0) ∨ (α.re % N % 2 = 0 ∧ α.im % N % 2 = 1)) := by
      rwa [hre2, him2]
    rw [if_neg hnot, if_neg hnot', zero_mul]

/-- Finite set of all Gaussian integers of norm n. -/
private noncomputable def normFinset (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p => (⟨p.1, p.2⟩ : GaussianInt))).filter (fun α => α.norm = (n : ℤ))

private lemma mem_normFinset {n : ℕ} {α : GaussianInt} :
    α ∈ normFinset n ↔ α.norm = (n : ℤ) := by
  simp only [normFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨(α.re, α.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by cases α; rfl⟩, h⟩
    all_goals rw [norm_gaussianInt_eq] at h; nlinarith

open Classical in
/-- Finite set of primary Gaussian integers of norm n. -/
private noncomputable def primFinset (n : ℕ) : Finset GaussianInt :=
  (normFinset n).filter IsPrimary

private lemma mem_primFinset {n : ℕ} {α : GaussianInt} :
    α ∈ primFinset n ↔ α.norm = (n : ℤ) ∧ IsPrimary α := by
  simp [primFinset, mem_normFinset]

private lemma sum_psi_normFinset (m n : ℕ) :
    ∑ α ∈ normFinset n, psi m α = 4 * ∑ α ∈ primFinset n, psi m α := by
  by_cases hn : Odd (n : ℤ)
  · have hbij : ∑ α ∈ normFinset n, psi m α =
        ∑ u ∈ ({1, -1, gi, -gi} : Finset GaussianInt),
          ∑ α ∈ primFinset n, psi m (u * α) := by
      have hcard4 : ∀ α ∈ normFinset n, ∃! p : GaussianInt × GaussianInt,
          p ∈ ({1, -1, gi, -gi} : Finset GaussianInt) ×ˢ primFinset n ∧ p.1 * p.2 = α := fun α hα => by
        have hαn : α.norm = (n : ℤ) := mem_normFinset.mp hα
        have hαodd : Odd α.norm := hαn ▸ hn
        rcases primUnit_isUnit hαodd with ⟨v, hv⟩
        let u : GaussianInt := (v⁻¹ : GaussianIntˣ)
        let β : GaussianInt := primUnit α * α
        have hu_unit : IsUnit u := v⁻¹.isUnit
        have hu_mem : u ∈ ({1, -1, gi, -gi} : Finset GaussianInt) := by
          rcases (isUnit_gaussianInt_iff u).mp hu_unit with h | h | h | h <;> simp [h]
        have hβ_mem : β ∈ primFinset n := by
          rw [mem_primFinset]
          have hvnorm : (primUnit α).norm = 1 := by
            rcases (isUnit_gaussianInt_iff (primUnit α)).mp (primUnit_isUnit hαodd) with h | h | h | h <;>
              simp [h, Zsqrtd.norm, gi]
          exact ⟨by simp [β, Zsqrtd.norm_mul, hvnorm, hαn], isPrimary_primUnit_mul hαodd⟩
        have hmul : u * β = α := by
          dsimp only [u, β]; rw [← hv, ← mul_assoc]
          have : ((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt) = 1 := by exact_mod_cast v.inv_mul
          rw [this, one_mul]
        refine ⟨(u, β), ⟨Finset.mem_product.mpr ⟨hu_mem, hβ_mem⟩, hmul⟩, ?_⟩
        rintro ⟨u', β'⟩ ⟨hmem', heq'⟩
        rcases Finset.mem_product.mp hmem' with ⟨hu'm, hβ'm⟩
        have hu'_unit : IsUnit u' := by
          rw [isUnit_gaussianInt_iff]; simpa using hu'm
        have hβ'_prim : IsPrimary β' := (mem_primFinset.mp hβ'm).2
        have hβ'_eq : β' = β := by
          have := primUnit_unit_mul hu'_unit (isPrimary_odd_norm hβ'_prim)
          rw [heq', primUnit_eq_one_of_isPrimary hβ'_prim, one_mul] at this
          exact this.symm
        subst hβ'_eq
        have hβne : β ≠ 0 := by
          intro h0; have := (mem_primFinset.mp hβ_mem).2; rw [h0, isPrimary_iff_mod] at this; simp at this
        have hu_eq : u' = u := mul_right_cancel₀ hβne (heq'.trans hmul.symm)
        subst hu_eq; rfl
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨u, β⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hum, hβm⟩
        have hu_unit : IsUnit u := by rw [isUnit_gaussianInt_iff]; simpa using hum
        have hunorm : u.norm = 1 := by
          rcases (isUnit_gaussianInt_iff u).mp hu_unit with h | h | h | h <;> simp [h, Zsqrtd.norm, gi]
        rw [mem_normFinset, Zsqrtd.norm_mul, hunorm, one_mul]
        exact (mem_primFinset.mp hβm).1
      · rintro ⟨u₁, β₁⟩ h1 ⟨u₂, β₂⟩ h2 heq
        have hmem : u₁ * β₁ ∈ normFinset n := by
          rcases Finset.mem_product.mp h1 with ⟨hum, hβm⟩
          have hu_unit : IsUnit u₁ := by rw [isUnit_gaussianInt_iff]; simpa using hum
          have hunorm : u₁.norm = 1 := by
            rcases (isUnit_gaussianInt_iff u₁).mp hu_unit with h | h | h | h <;> simp [h, Zsqrtd.norm, gi]
          rw [mem_normFinset, Zsqrtd.norm_mul, hunorm, one_mul]
          exact (mem_primFinset.mp hβm).1
        obtain ⟨p, -, hpuniq⟩ := hcard4 (u₁ * β₁) hmem
        exact (hpuniq (u₁, β₁) ⟨h1, rfl⟩).trans (hpuniq (u₂, β₂) ⟨h2, heq.symm⟩).symm
      · intro α hα
        obtain ⟨p, ⟨hpm, hpeq⟩, -⟩ := hcard4 α hα
        exact ⟨p, hpm, hpeq⟩
      · rintro ⟨u, β⟩ hp; rfl
    rw [hbij]
    have hconst : ∀ u ∈ ({1, -1, gi, -gi} : Finset GaussianInt),
        ∑ α ∈ primFinset n, psi m (u * α) = ∑ α ∈ primFinset n, psi m α := fun u hu => by
      have hu_unit : IsUnit u := by rw [isUnit_gaussianInt_iff]; simpa using hu
      exact Finset.sum_congr rfl fun α _ => psi_unit_mul m hu_unit α
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard : ({1, -1, gi, -gi} : Finset GaussianInt).card = 4 := by
      have h12 : (1 : GaussianInt) ≠ -1 := by intro h; have := congrArg Zsqrtd.re h; simp at this
      have h13 : (1 : GaussianInt) ≠ gi := by intro h; have := congrArg Zsqrtd.re h; simp [gi] at this
      have h14 : (1 : GaussianInt) ≠ -gi := by intro h; have := congrArg Zsqrtd.re h; simp [gi] at this
      have h23 : (-1 : GaussianInt) ≠ gi := by intro h; have := congrArg Zsqrtd.re h; simp [gi] at this
      have h24 : (-1 : GaussianInt) ≠ -gi := by intro h; have := congrArg Zsqrtd.re h; simp [gi] at this
      have h34 : gi ≠ -gi := by intro h; have := congrArg Zsqrtd.im h; simp [gi] at this
      simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    rw [hcard, nsmul_eq_mul]; norm_cast
  · have h1 : ∑ α ∈ normFinset n, psi m α = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hαn : α.norm = (n : ℤ) := mem_normFinset.mp hα
      unfold psi; simp [hαn, hn]
    have h2 : ∑ α ∈ primFinset n, psi m α = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hαn : α.norm = (n : ℤ) := (mem_primFinset.mp hα).1
      unfold psi; simp [hαn, hn]
    rw [h1, h2, mul_zero]

private lemma sum_primFinset_im_zero (m n : ℕ) :
    (∑ α ∈ primFinset n, psi m α).im = 0 := by
  have hstar : star (∑ α ∈ primFinset n, psi m α) = ∑ α ∈ primFinset n, psi m α := by
    rw [star_sum]
    calc ∑ α ∈ primFinset n, star (psi m α)
        = ∑ α ∈ primFinset n, psi m (star α) := Finset.sum_congr rfl fun α _ => (psi_star m α).symm
      _ = ∑ α ∈ primFinset n, psi m α := by
          refine Finset.sum_bij (fun α _ => star α) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro α hα
            rw [mem_primFinset] at hα ⊢
            exact ⟨by cases α; simpa [Zsqrtd.norm] using hα.1, isPrimary_star hα.2⟩
          · intro α₁ _ α₂ _ h; exact star_injective h
          · intro α hα
            refine ⟨star α, ?_, star_star α⟩
            rw [mem_primFinset] at hα ⊢
            exact ⟨by cases α; simpa [Zsqrtd.norm] using hα.1, isPrimary_star hα.2⟩
  have him := congrArg Zsqrtd.im hstar
  have hneg : (star (∑ α ∈ primFinset n, psi m α)).im = -(∑ α ∈ primFinset n, psi m α).im := by
    cases (∑ α ∈ primFinset n, psi m α); rfl
  rw [hneg] at him; omega

/-- The Hecke L-series arithmetic function c_m(n) = Re(∑_{α primary, N(α)=n} ψ_m(α)). -/
private noncomputable def heckeCoeff (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => (∑ α ∈ primFinset n, psi m α).re, by
    have hemp : primFinset 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      rcases mem_primFinset.mp hα with ⟨hn, hp⟩
      have h0 : α = 0 := GaussianInt.norm_eq_zero.mp (by simpa using hn)
      rw [h0, isPrimary_iff_mod] at hp; simp at hp
    simp [hemp]⟩

private lemma heckeCoeff_cast_gaussianInt (m n : ℕ) :
    (heckeCoeff m n : GaussianInt) = ∑ α ∈ primFinset n, psi m α := by
  ext
  · simp [heckeCoeff]
  · simp [sum_primFinset_im_zero m n]

private lemma four_mul_heckeCoeff_eq_sum_complex (m n : ℕ) :
    (4 : ℂ) * (heckeCoeff m n : ℂ) = ∑ α ∈ normFinset n, (psi m α : ℂ) := by
  have h1 : (4 : GaussianInt) * (heckeCoeff m n : GaussianInt) = ∑ α ∈ normFinset n, psi m α := by
    rw [heckeCoeff_cast_gaussianInt, sum_psi_normFinset]
  have h2 := congrArg GaussianInt.toComplex h1
  simpa [map_sum, map_mul, map_ofNat] using h2

private lemma heckeCoeff_one {m : ℕ} : heckeCoeff m 1 = 1 := by
  have h1 : primFinset 1 = {1} := by
    ext α
    rw [mem_primFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hp⟩
      have hu : IsUnit α := (isUnit_gaussianInt_iff α).mpr (isUnit_of_norm_eq_one (by simpa using hn))
      exact isPrimary_unit_unique isPrimary_one hu (by simpa using hp)
    · rintro rfl; exact ⟨by simp [Zsqrtd.norm], isPrimary_one⟩
  simp only [heckeCoeff, ArithmeticFunction.coe_mk, h1, Finset.sum_singleton]
  rw [psi_of_isPrimary m isPrimary_one]
  simp [Zsqrtd.norm]

private lemma coprime_gaussianInt_of_coprime_norm {α β : GaussianInt}
    (h : Nat.Coprime α.norm.natAbs β.norm.natAbs) : IsCoprime α β := by
  let d := EuclideanDomain.gcd α β
  have hd1 : d ∣ α := EuclideanDomain.gcd_dvd_left α β
  have hd2 : d ∣ β := EuclideanDomain.gcd_dvd_right α β
  have hdn1 : d.norm.natAbs ∣ α.norm.natAbs := by
    rcases hd1 with ⟨q, hq⟩
    refine ⟨q.norm.natAbs, ?_⟩
    have := congrArg (fun x : GaussianInt => x.norm.natAbs) hq
    simpa [Zsqrtd.norm_mul, Int.natAbs_mul] using this
  have hdn2 : d.norm.natAbs ∣ β.norm.natAbs := by
    rcases hd2 with ⟨q, hq⟩
    refine ⟨q.norm.natAbs, ?_⟩
    have := congrArg (fun x : GaussianInt => x.norm.natAbs) hq
    simpa [Zsqrtd.norm_mul, Int.natAbs_mul] using this
  have hdn : d.norm.natAbs = 1 := Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hdn1 hdn2)
  have hdu : IsUnit d := by
    have hnorm : d.norm = 1 := by
      have := GaussianInt.abs_natCast_norm d; omega
    exact (isUnit_gaussianInt_iff d).mpr (isUnit_of_norm_eq_one hnorm)
  rcases hdu with ⟨u, hu⟩
  refine ⟨(u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdA α β,
    (u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdB α β, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab α β
  have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
  calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA α β * α +
        ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB α β * β
      = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (α * EuclideanDomain.gcdA α β + β * EuclideanDomain.gcdB α β) := by ring
    _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * d := by rw [← hbez]
    _ = 1 := by rw [← hu, hinv]

private lemma exists_prime_dvd_of_prime_dvd_norm {p : ℕ} (hp : p.Prime) {β : GaussianInt}
    (h : p ∣ β.norm.natAbs) : ∃ π : GaussianInt, Prime π ∧ π ∣ (p : GaussianInt) ∧ π ∣ β := by
  have hp_dvd_mul : (p : GaussianInt) ∣ β * star β := by
    rcases h with ⟨k, hk⟩
    refine ⟨(k : GaussianInt), ?_⟩
    have h1 : β * star β = (β.norm : GaussianInt) := by
      ext <;> simp [Zsqrtd.norm]; ring
    rw [h1]
    have h2 : β.norm = (p : ℤ) * (k : ℤ) := by
      have := GaussianInt.abs_natCast_norm β
      rw [hk] at this; push_cast at this; omega
    rw [h2]; push_cast; rfl
  have hp_ne0 : (p : GaussianInt) ≠ 0 := by
    intro h0; have := congrArg Zsqrtd.re h0; simp at this; exact hp.ne_zero this
  have hp_not_unit : ¬ IsUnit (p : GaussianInt) := by
    intro hu; rw [isUnit_gaussianInt_iff] at hu
    have hre : (p : ℤ) = 1 ∨ (p : ℤ) = -1 ∨ (p : ℤ) = 0 := by
      rcases hu with h | h | h | h <;> have := congrArg Zsqrtd.re h <;> simp [gi] at this <;> omega
    have := hp.two_le; omega
  obtain ⟨π, hπ_irred, hπ_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hp_not_unit hp_ne0
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irred
  have hπ_dvd_mul : π ∣ β * star β := dvd_trans hπ_dvd_p hp_dvd_mul
  rcases hπ_prime.dvd_or_dvd hπ_dvd_mul with h1 | h2
  · exact ⟨π, hπ_prime, hπ_dvd_p, h1⟩
  · refine ⟨star π, ?_, ?_, ?_⟩
    · rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
      refine ⟨fun hu => hπ_irred.not_isUnit ?_, fun a b hab => ?_⟩
      · rcases hu with ⟨u, hu⟩
        have : IsUnit (star (u : GaussianInt)) := by
          rcases (isUnit_gaussianInt_iff u).mp u.isUnit with h | h | h | h <;>
            rw [h] <;> simp [star_gi, isUnit_gaussianInt_iff]
        rwa [hu, star_star] at this
      · have hab' : π = star a * star b := by
          have := congrArg star hab; simpa [star_mul, mul_comm] using this
        rcases hπ_irred.isUnit_or_isUnit hab' with ha | hb
        · left
          rcases (isUnit_gaussianInt_iff (star a)).mp ha with h | h | h | h
          · have := congrArg star h; simp at this; rw [this]; exact isUnit_one
          · have := congrArg star h; simp at this; rw [this]; exact isUnit_one.neg
          · have := congrArg star h; simp [star_gi] at this; rw [this]; rw [isUnit_gaussianInt_iff]; simp
          · have := congrArg star h; simp [star_gi] at this; rw [this]; rw [isUnit_gaussianInt_iff]; simp
        · right
          rcases (isUnit_gaussianInt_iff (star b)).mp hb with h | h | h | h
          · have := congrArg star h; simp at this; rw [this]; exact isUnit_one
          · have := congrArg star h; simp at this; rw [this]; exact isUnit_one.neg
          · have := congrArg star h; simp [star_gi] at this; rw [this]; rw [isUnit_gaussianInt_iff]; simp
          · have := congrArg star h; simp [star_gi] at this; rw [this]; rw [isUnit_gaussianInt_iff]; simp
    · rcases hπ_dvd_p with ⟨q, hq⟩
      refine ⟨star q, ?_⟩
      have := congrArg star hq
      have hsp : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp
      rw [hsp, star_mul, mul_comm] at this; exact this
    · rcases h2 with ⟨q, hq⟩
      refine ⟨star q, ?_⟩
      have := congrArg star hq
      rw [star_star, star_mul, mul_comm] at this; exact this

private lemma heckeCoeff_isMultiplicative (m : ℕ) : (heckeCoeff m).IsMultiplicative := by
  refine ⟨heckeCoeff_one, fun {n₁ n₂} hcop => ?_⟩
  by_cases hn1 : n₁ = 0
  · subst hn1; simp
  by_cases hn2 : n₂ = 0
  · subst hn2; simp
  have hcast : ((heckeCoeff m (n₁ * n₂) : GaussianInt)) =
      (heckeCoeff m n₁ : GaussianInt) * (heckeCoeff m n₂ : GaussianInt) := by
    rw [heckeCoeff_cast_gaussianInt, heckeCoeff_cast_gaussianInt, heckeCoeff_cast_gaussianInt]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨α, β⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hα, hβ⟩
      rw [mem_primFinset] at hα hβ ⊢
      exact ⟨by rw [Zsqrtd.norm_mul, hα.1, hβ.1]; push_cast; rfl, isPrimary_mul hα.2 hβ.2⟩
    · rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hα₁, hβ₁⟩
      rcases Finset.mem_product.mp h2 with ⟨hα₂, hβ₂⟩
      rw [mem_primFinset] at hα₁ hβ₁ hα₂ hβ₂
      have hnα1 : α₁.norm.natAbs = n₁ := by
        rw [hα₁.1]; simp
      have hnβ2 : β₂.norm.natAbs = n₂ := by
        rw [hβ₂.1]; simp
      have hcop' : IsCoprime α₁ β₂ := coprime_gaussianInt_of_coprime_norm (by rwa [hnα1, hnβ2])
      have hdvd : α₁ ∣ α₂ := hcop'.dvd_of_dvd_mul_right ⟨β₁, heq.symm⟩
      rcases hdvd with ⟨u, hu⟩
      have hunorm : u.norm = 1 := by
        have := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, hα₁.1, hα₂.1] at this
        have hn1pos : (0 : ℤ) < (n₁ : ℤ) := by omega
        nlinarith
      have hu_unit : IsUnit u := (isUnit_gaussianInt_iff u).mpr (isUnit_of_norm_eq_one hunorm)
      have hu1 : u = 1 := isPrimary_unit_unique hα₁.2 hu_unit (by rw [mul_comm, ← hu]; exact hα₂.2)
      have hαeq : α₁ = α₂ := by rw [hu, hu1, mul_one]
      subst hαeq
      have hαne : α₁ ≠ 0 := by
        intro h0; rw [h0] at hα₁; simp [Zsqrtd.norm] at hα₁
        exact hn1 (Int.ofNat_eq_zero.mp hα₁.1.symm)
      have hβeq : β₁ = β₂ := mul_left_cancel₀ hαne heq
      subst hβeq; rfl
    · intro γ hγ
      rw [mem_primFinset] at hγ
      rcases hγ with ⟨hγn, hγp⟩
      let d := EuclideanDomain.gcd γ (n₁ : GaussianInt)
      have hd1 : d ∣ γ := EuclideanDomain.gcd_dvd_left γ (n₁ : GaussianInt)
      have hd2 : d ∣ (n₁ : GaussianInt) := EuclideanDomain.gcd_dvd_right γ (n₁ : GaussianInt)
      rcases hd1 with ⟨β, hβ⟩
      rcases hd2 with ⟨k, hk⟩
      have hdne : d ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hβ; rw [hβ] at hγn
        have h0' : (n₁ * n₂ : ℤ) = 0 := by simpa [Zsqrtd.norm] using hγn.symm
        exact mul_ne_zero hn1 hn2 (by exact_mod_cast h0')
      have hcop_βk : IsCoprime β k := by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab γ (n₁ : GaussianInt)
        refine ⟨EuclideanDomain.gcdA γ (n₁ : GaussianInt), EuclideanDomain.gcdB γ (n₁ : GaussianInt), ?_⟩
        apply mul_left_cancel₀ hdne
        calc d * (EuclideanDomain.gcdA γ (n₁ : GaussianInt) * β + EuclideanDomain.gcdB γ (n₁ : GaussianInt) * k)
            = (d * β) * EuclideanDomain.gcdA γ (n₁ : GaussianInt) + (d * k) * EuclideanDomain.gcdB γ (n₁ : GaussianInt) := by ring
          _ = γ * EuclideanDomain.gcdA γ (n₁ : GaussianInt) + (n₁ : GaussianInt) * EuclideanDomain.gcdB γ (n₁ : GaussianInt) := by rw [← hβ, ← hk]
          _ = d * 1 := by rw [← hbez, mul_one]
      have hdn_mul : d.norm.natAbs * β.norm.natAbs = n₁ * n₂ := by
        have h1 : d.norm * β.norm = (n₁ : ℤ) * (n₂ : ℤ) := by
          rw [← Zsqrtd.norm_mul, ← hβ, hγn]; push_cast; rfl
        zify; rw [abs_of_nonneg (GaussianInt.norm_nonneg d), abs_of_nonneg (GaussianInt.norm_nonneg β)]
        exact h1
      have hdn_dvd_sq : d.norm.natAbs ∣ n₁ * n₁ := by
        have h1 : d.norm * k.norm = (n₁ : ℤ) * (n₁ : ℤ) := by
          rw [← Zsqrtd.norm_mul, ← hk]; simp [Zsqrtd.norm]
        refine ⟨k.norm.natAbs, ?_⟩
        zify; rw [abs_of_nonneg (GaussianInt.norm_nonneg d), abs_of_nonneg (GaussianInt.norm_nonneg k)]
        exact h1.symm
      have hdn_cop_n2 : Nat.Coprime d.norm.natAbs n₂ :=
        Nat.Coprime.coprime_dvd_left hdn_dvd_sq (hcop.mul_left hcop)
      have hdn_dvd_n1 : d.norm.natAbs ∣ n₁ :=
        hdn_cop_n2.dvd_of_dvd_mul_right ⟨β.norm.natAbs, hdn_mul.symm⟩
      rcases hdn_dvd_n1 with ⟨t, ht⟩
      have hdn_pos : 0 < d.norm.natAbs := by
        have := GaussianInt.norm_pos.mpr hdne; have := GaussianInt.abs_natCast_norm d; omega
      have hβn_eq : β.norm.natAbs = t * n₂ := by
        have : d.norm.natAbs * β.norm.natAbs = d.norm.natAbs * (t * n₂) := by
          rw [hdn_mul, ht]; ring
        exact Nat.eq_of_mul_eq_mul_left hdn_pos this
      have hk_eq : k = star d * (t : GaussianInt) := by
        apply mul_left_cancel₀ hdne
        rw [← hk]
        have hdstar : d * star d = (d.norm.natAbs : GaussianInt) := by
          have h1 : d * star d = (d.norm : GaussianInt) := by ext <;> simp [Zsqrtd.norm]; ring
          have h2 : (d.norm : GaussianInt) = ((d.norm.natAbs : ℤ) : GaussianInt) := by
            rw [GaussianInt.abs_natCast_norm d]
          rw [h1, h2]; simp
        calc (n₁ : GaussianInt) = ((d.norm.natAbs * t : ℕ) : GaussianInt) := by rw [ht]
          _ = (d.norm.natAbs : GaussianInt) * (t : GaussianInt) := by push_cast; rfl
          _ = d * (star d * (t : GaussianInt)) := by rw [← hdstar]; ring
      have ht1 : t = 1 := by
        by_contra htne
        obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd htne
        have hpβ : p ∣ β.norm.natAbs := dvd_trans hpt ⟨n₂, hβn_eq⟩
        obtain ⟨π, hπ_prime, hπp, hπβ⟩ := exists_prime_dvd_of_prime_dvd_norm hp hpβ
        have hπt : π ∣ (t : GaussianInt) := dvd_trans hπp (by rcases hpt with ⟨q, hq⟩; exact ⟨q, by rw [hq]; push_cast; rfl⟩)
        have hπk : π ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_right hπt _
        exact hπ_prime.not_isUnit (hcop_βk.isUnit_of_dvd' hπβ hπk)
      have hdn_eq : d.norm = (n₁ : ℤ) := by
        rw [← GaussianInt.abs_natCast_norm d, ht, ht1, mul_one]
      have hβn_eq' : β.norm = (n₂ : ℤ) := by
        rw [← GaussianInt.abs_natCast_norm β, hβn_eq, ht1, one_mul]
      have hd_odd : Odd d.norm := by
        by_contra hnot
        have hγodd : Odd (d.norm * β.norm) := by rw [← Zsqrtd.norm_mul, ← hβ]; exact isPrimary_odd_norm hγp
        rw [Int.odd_iff] at hnot hγodd
        have h0 : d.norm % 2 = 0 := by omega
        rw [Int.mul_emod, h0, zero_mul, Int.zero_emod] at hγodd; omega
      have hβ_odd : Odd β.norm := by
        by_contra hnot
        have hγodd : Odd (d.norm * β.norm) := by rw [← Zsqrtd.norm_mul, ← hβ]; exact isPrimary_odd_norm hγp
        rw [Int.odd_iff] at hnot hγodd
        have h0 : β.norm % 2 = 0 := by omega
        rw [Int.mul_emod, h0, mul_zero, Int.zero_emod] at hγodd; omega
      let α' : GaussianInt := primUnit d * d
      let β' : GaussianInt := primUnit β * β
      have hα'_mem : α' ∈ primFinset n₁ := by
        rw [mem_primFinset]
        have hunorm : (primUnit d).norm = 1 := by
          rcases (isUnit_gaussianInt_iff (primUnit d)).mp (primUnit_isUnit hd_odd) with h | h | h | h <;>
            simp [h, Zsqrtd.norm, gi]
        exact ⟨by simp [α', Zsqrtd.norm_mul, hunorm, hdn_eq], isPrimary_primUnit_mul hd_odd⟩
      have hβ'_mem : β' ∈ primFinset n₂ := by
        rw [mem_primFinset]
        have hunorm : (primUnit β).norm = 1 := by
          rcases (isUnit_gaussianInt_iff (primUnit β)).mp (primUnit_isUnit hβ_odd) with h | h | h | h <;>
            simp [h, Zsqrtd.norm, gi]
        exact ⟨by simp [β', Zsqrtd.norm_mul, hunorm, hβn_eq'], isPrimary_primUnit_mul hβ_odd⟩
      have hprod : α' * β' = γ := by
        dsimp only [α', β']
        rw [← primUnit_mul_mul hd_odd hβ_odd, ← hβ, primUnit_eq_one_of_isPrimary hγp, one_mul]
      exact ⟨(α', β'), Finset.mem_product.mpr ⟨hα'_mem, hβ'_mem⟩, hprod⟩
    · rintro ⟨α, β⟩ _; exact (psi_mul m α β).symm
  have := congrArg Zsqrtd.re hcast
  simpa using this

private lemma heckeCoeff_two_pow (m k : ℕ) :
    heckeCoeff m (2 ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simpa using heckeCoeff_one
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hemp : primFinset (2 ^ (k + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      rcases mem_primFinset.mp hα with ⟨hn, hp⟩
      have hodd := isPrimary_odd_norm hp
      rw [hn, Int.odd_iff] at hodd
      have heven : ((2 ^ (k + 1) : ℕ) : ℤ) % 2 = 0 := by
        rw [pow_succ]; push_cast; omega
      omega
    simp [heckeCoeff, hemp]

private lemma heckeCoeff_dvd_m_pow {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hpm : p ∣ m) (k : ℕ) :
    heckeCoeff m (p ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simpa using heckeCoeff_one
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hzero : ∑ α ∈ primFinset (p ^ (k + 1)), psi m α = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      rcases mem_primFinset.mp hα with ⟨hn, hp'⟩
      rw [psi_of_isPrimary m hp', hn]
      have hj0 : jacobiSym ((p ^ (k + 1) : ℕ) : ℤ) m = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨by omega, ?_⟩
        intro hgcd
        have h1 : p ∣ ((p ^ (k + 1) : ℕ) : ℤ).gcd m := by
          rw [Int.gcd_natCast_natCast]
          exact Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero k)) hpm
        rw [hgcd] at h1; exact hp.not_dvd_one h1
      rw [hj0]; simp
    simp [heckeCoeff, hzero]

private lemma heckeCoeff_mod4_eq_three_pow {m p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hpm : ¬ p ∣ m) (k : ℕ) :
    heckeCoeff m (p ^ k) = if Even k then (-(p : ℤ)) ^ (k / 2) else 0 := by
  have hprim_eq : ∀ k : ℕ, primFinset (p ^ k) =
      if Even k then {(-(p : GaussianInt)) ^ (k / 2)} else ∅ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp only [pow_zero, Even.zero, ↓reduceIte, Nat.zero_div]
        ext α; rw [mem_primFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hn, hpr⟩
          have hu : IsUnit α := (isUnit_gaussianInt_iff α).mpr (isUnit_of_norm_eq_one (by simpa using hn))
          exact isPrimary_unit_unique isPrimary_one hu (by simpa using hpr)
        · rintro rfl; exact ⟨by simp [Zsqrtd.norm], isPrimary_one⟩
      · have hnot : ¬ Even 1 := by decide
        simp only [hnot, ↓reduceIte]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro α hα
        rcases mem_primFinset.mp hα with ⟨hn, _⟩
        rw [norm_gaussianInt_eq, pow_one] at hn
        have h1 : α.re ^ 2 % 4 = 0 ∨ α.re ^ 2 % 4 = 1 := by
          rw [sq, Int.mul_emod]
          have : α.re % 4 = 0 ∨ α.re % 4 = 1 ∨ α.re % 4 = 2 ∨ α.re % 4 = 3 := by omega
          rcases this with h | h | h | h <;> rw [h] <;> decide
        have h2 : α.im ^ 2 % 4 = 0 ∨ α.im ^ 2 % 4 = 1 := by
          rw [sq, Int.mul_emod]
          have : α.im % 4 = 0 ∨ α.im % 4 = 1 ∨ α.im % 4 = 2 ∨ α.im % 4 = 3 := by omega
          rcases this with h | h | h | h <;> rw [h] <;> decide
        have hsum_mod4 : (α.re ^ 2 + α.im ^ 2) % 4 ≠ 3 := by
          rw [Int.add_emod]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
        rw [hn] at hsum_mod4
        omega
      · have hev_iff : Even (k + 2) ↔ Even k := by
          constructor
          · rintro ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · rintro ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        have hp_prim : IsPrimary (-(p : GaussianInt)) := isPrimary_neg_natCast_of_mod4_eq_three hp4
        have hp_primeG : Prime (p : GaussianInt) :=
          (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp4
        have hdvd_p : ∀ α : GaussianInt, α.norm = ((p ^ (k + 2) : ℕ) : ℤ) → (-(p : GaussianInt)) ∣ α := fun α hα => by
          have hmul : (p : GaussianInt) ∣ α * star α := by
            have h1 : α * star α = (α.norm : GaussianInt) := by ext <;> simp [Zsqrtd.norm]; ring
            rw [h1, hα, pow_succ]
            refine ⟨((p ^ (k + 1) : ℕ) : GaussianInt), ?_⟩
            push_cast; ring
          have hpdvd : (p : GaussianInt) ∣ α := by
            rcases hp_primeG.dvd_or_dvd hmul with h1 | h2
            · exact h1
            · rcases h2 with ⟨q, hq⟩
              refine ⟨star q, ?_⟩
              have := congrArg star hq
              have hsp : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp
              rw [star_star, star_mul, hsp, mul_comm] at this; exact this
          rcases hpdvd with ⟨q, hq⟩
          exact ⟨-q, by rw [hq]; ring⟩
        ext α
        rw [mem_primFinset]
        by_cases hev : Even k
        · have hev2 : Even (k + 2) := hev_iff.mpr hev
          simp only [hev2, ↓reduceIte, Finset.mem_singleton, hdiv, pow_succ]
          constructor
          · rintro ⟨hn, hpr⟩
            rcases hdvd_p α hn with ⟨β, hβ⟩
            have hβn : β.norm = ((p ^ k : ℕ) : ℤ) := by
              have h1 := congrArg Zsqrtd.norm hβ
              rw [hn, Zsqrtd.norm_mul] at h1
              have hnp : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm, sq]
              rw [hnp] at h1
              have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.pos; positivity
              have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) := by
                rw [pow_add]; push_cast; ring
              have h1' : (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ 2 * β.norm := by
                rw [← hpow]; exact h1
              exact mul_left_cancel₀ hp2pos.ne' h1'.symm
            have hβ_odd : Odd β.norm := by
              rw [hβn, Int.odd_iff]
              have : ((p ^ k : ℕ) : ℤ) % 2 = ((p % 2) ^ k % 2 : ℕ) := by
                exact_mod_cast Nat.pow_mod p k 2
              have hp2 : p % 2 = 1 := by omega
              rw [this, hp2, one_pow]; decide
            have hβ_prim : IsPrimary β := by
              have hu1 := primUnit_isUnit hβ_odd
              rcases hu1 with ⟨u, hu⟩
              have hpr1 : IsPrimary (-(p : GaussianInt) * (primUnit β * β)) :=
                isPrimary_mul hp_prim (isPrimary_primUnit_mul hβ_odd)
              have hrew : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (-(p : GaussianInt) * (primUnit β * β)) = α := by
                rw [hβ, ← hu]
                have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
                calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (-(p : GaussianInt) * ((u : GaussianInt) * β))
                    = (((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt)) * (-(p : GaussianInt) * β) := by ring
                  _ = -(p : GaussianInt) * β := by rw [hinv, one_mul]
              have huinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 :=
                isPrimary_unit_unique hpr1 u⁻¹.isUnit (by rw [hrew]; exact hpr)
              have hu1' : primUnit β = 1 := by
                rw [← hu]
                have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
                rw [huinv, one_mul] at hinv; exact hinv
              simpa [hu1'] using isPrimary_primUnit_mul hβ_odd
            have hβmem : β ∈ primFinset (p ^ k) := mem_primFinset.mpr ⟨hβn, hβ_prim⟩
            rw [ih k (by omega)] at hβmem
            simp only [hev, ↓reduceIte, Finset.mem_singleton] at hβmem
            rw [hβ, hβmem, mul_comm]
          · rintro rfl
            refine ⟨?_, isPrimary_mul (isPrimary_pow hp_prim _) hp_prim⟩
            rw [Zsqrtd.norm_mul, norm_pow_eq]
            have hnp : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm, sq]
            rw [hnp, ← pow_mul, ← pow_add]
            rcases hev with ⟨r, hr⟩
            have hexp : 2 * (k / 2) + 2 = k + 2 := by omega
            rw [hexp]; push_cast; rfl
        · have hev2 : ¬ Even (k + 2) := fun h => hev (hev_iff.mp h)
          simp only [hev2, ↓reduceIte, Finset.notMem_empty, iff_false]
          rintro ⟨hn, hpr⟩
          rcases hdvd_p α hn with ⟨β, hβ⟩
          have hβn : β.norm = ((p ^ k : ℕ) : ℤ) := by
            have h1 := congrArg Zsqrtd.norm hβ
            rw [hn, Zsqrtd.norm_mul] at h1
            have hnp : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm, sq]
            rw [hnp] at h1
            have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.pos; positivity
            have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) := by
              rw [pow_add]; push_cast; ring
            have h1' : (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ 2 * β.norm := by
              rw [← hpow]; exact h1
            exact mul_left_cancel₀ hp2pos.ne' h1'.symm
          have hβ_odd : Odd β.norm := by
            rw [hβn, Int.odd_iff]
            have : ((p ^ k : ℕ) : ℤ) % 2 = ((p % 2) ^ k % 2 : ℕ) := by
              exact_mod_cast Nat.pow_mod p k 2
            have hp2 : p % 2 = 1 := by omega
            rw [this, hp2, one_pow]; decide
          have hβ_prim : IsPrimary β := by
            rcases primUnit_isUnit hβ_odd with ⟨u, hu⟩
            have hpr1 : IsPrimary (-(p : GaussianInt) * (primUnit β * β)) :=
              isPrimary_mul hp_prim (isPrimary_primUnit_mul hβ_odd)
            have hrew : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (-(p : GaussianInt) * (primUnit β * β)) = α := by
              rw [hβ, ← hu]
              have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
              calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (-(p : GaussianInt) * ((u : GaussianInt) * β))
                  = (((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt)) * (-(p : GaussianInt) * β) := by ring
                _ = -(p : GaussianInt) * β := by rw [hinv, one_mul]
            have huinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 :=
              isPrimary_unit_unique hpr1 u⁻¹.isUnit (by rw [hrew]; exact hpr)
            have hu1' : primUnit β = 1 := by
              rw [← hu]
              have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
              rw [huinv, one_mul] at hinv; exact hinv
            simpa [hu1'] using isPrimary_primUnit_mul hβ_odd
          have hβmem : β ∈ primFinset (p ^ k) := mem_primFinset.mpr ⟨hβn, hβ_prim⟩
          rw [ih k (by omega)] at hβmem
          simp [hev] at hβmem
  simp only [heckeCoeff, ArithmeticFunction.coe_mk, hprim_eq k]
  split_ifs with hev
  · rw [Finset.sum_singleton, psi_of_isPrimary m (isPrimary_pow (isPrimary_neg_natCast_of_mod4_eq_three hp4) _)]
    have hnorm : ((-(p : GaussianInt)) ^ (k / 2)).norm = ((p : ℤ) ^ 2) ^ (k / 2) := by
      rw [norm_pow_eq]; congr 1; simp [Zsqrtd.norm, sq]
    rw [hnorm, jacobiSym.pow_left]
    have hsq1 : jacobiSym ((p : ℤ) ^ 2) m = 1 := by
      rw [sq, jacobiSym.mul_left]
      have hcop : ((p : ℤ)).gcd m = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (hp.out.coprime_iff_not_dvd.mpr hpm)
      have hne0 : jacobiSym (p : ℤ) m ≠ 0 := by
        intro h0; exact (jacobiSym.eq_zero_iff.mp h0).2 hcop
      rcases jacobiSym.trichotomy (p : ℤ) m with h | h | h
      · exact absurd h hne0
      · rw [h]; norm_num
      · rw [h]; norm_num
    rw [hsq1, one_pow, Int.cast_one, one_mul]
    have hcast : (-(p : GaussianInt)) ^ (k / 2) = (((-(p : ℤ)) ^ (k / 2) : ℤ) : GaussianInt) := by
      push_cast; rfl
    rw [hcast]; rfl
  · simp

/-- Power series inverse of 1 - a X + p X^2 has coefficients matching a quadratic recurrence. -/
private lemma invOfUnit_quadratic_coeff (a p : ℤ) (c : ℕ → ℤ)
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hrec : ∀ k : ℕ, c (k + 2) - a * c (k + 1) + p * c k = 0) (k : ℕ) :
    (PowerSeries.invOfUnit ((1 - Polynomial.C a * Polynomial.X + Polynomial.C p * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff k = c k := by
  let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C p * Polynomial.X ^ 2
  let f : PowerSeries ℤ := (P : PowerSeries ℤ)
  let g : PowerSeries ℤ := PowerSeries.mk c
  have hf_eq : ∀ n : ℕ, f.coeff n = P.coeff n := fun n => Polynomial.coeff_coe P n
  have hf0 : f.coeff 0 = 1 := by
    rw [hf_eq]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hf1 : f.coeff 1 = -a := by
    rw [hf_eq]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hf2 : f.coeff 2 = p := by
    rw [hf_eq]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hfgt : ∀ n : ℕ, 3 ≤ n → f.coeff n = 0 := fun n hn => by
    rw [hf_eq]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    simp [h0, h1, h2]
  have hfg : f * g = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
    rcases n with _ | _ | n
    · simp [hf0, g, hc0]
    · simp [Finset.sum_range_succ, hf0, hf1, g, hc0, hc1]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range n, f.coeff (x + 1 + 1 + 1) * g.coeff (n + 2 - (x + 1 + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hfgt (x + 1 + 1 + 1) (by omega), zero_mul]
      rw [htail, zero_add]
      have hs0 : n + 2 - 0 = n + 2 := by omega
      have hs1 : n + 2 - 1 = n + 1 := by omega
      have hs2 : n + 2 - 2 = n := by omega
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, hs0, hs1, hs2,
        hf0, hf1, hf2, g, PowerSeries.coeff_mk]
      linarith [hrec n]
  have hinv : f * PowerSeries.invOfUnit f 1 = 1 :=
    PowerSeries.mul_invOfUnit f 1 (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0]; rfl)
  have heq : PowerSeries.invOfUnit f 1 = g := by
    calc PowerSeries.invOfUnit f 1 = 1 * PowerSeries.invOfUnit f 1 := (one_mul _).symm
      _ = (g * f) * PowerSeries.invOfUnit f 1 := by rw [mul_comm g f, hfg]
      _ = g * (f * PowerSeries.invOfUnit f 1) := by rw [mul_assoc]
      _ = g := by rw [hinv, mul_one]
  rw [heq]; simp [g]

private lemma heckeCoeff_mod4_eq_one_pow {m p : ℕ} [hp : Fact p.Prime] (hm_odd : Odd m)
    (hp4 : p % 4 = 1) (hpm : ¬ p ∣ m) (k : ℕ) :
    heckeCoeff m (p ^ k) =
      (PowerSeries.invOfUnit ((1 - Polynomial.C (apEm m p) * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff k := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨J, hJnorm, hJprim, hJap⟩ := exists_primary_jacobi_sum p hp4
  have hJprime : Prime J := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have hun : J.norm = 1 := by
        rcases (isUnit_gaussianInt_iff J).mp hu with h | h | h | h <;> simp [h, Zsqrtd.norm, gi]
      have := hp.out.two_le; omega
    · have hnm : a.norm.natAbs * b.norm.natAbs = p := by
        have h1 := congrArg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul, hJnorm] at h1
        zify; rw [abs_of_nonneg (GaussianInt.norm_nonneg a), abs_of_nonneg (GaussianInt.norm_nonneg b)]
        exact h1.symm
      rcases (Nat.dvd_prime hp.out).mp ⟨b.norm.natAbs, hnm.symm⟩ with ha1 | hap
      · left
        have han : a.norm = 1 := by have := GaussianInt.abs_natCast_norm a; omega
        exact (isUnit_gaussianInt_iff a).mpr (isUnit_of_norm_eq_one han)
      · right
        have hb1 : b.norm.natAbs = 1 := by
          rw [hap] at hnm
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by simpa using hnm)
        have hbn : b.norm = 1 := by have := GaussianInt.abs_natCast_norm b; omega
        exact (isUnit_gaussianInt_iff b).mpr (isUnit_of_norm_eq_one hbn)
  have hJs_prim : IsPrimary (star J) := isPrimary_star hJprim
  have hJs_norm : (star J).norm = (p : ℤ) := by cases J; simpa [Zsqrtd.norm] using hJnorm
  have hJ_ne_star : J ≠ star J := by
    intro h
    have him := congrArg Zsqrtd.im h
    have hneg : (star J).im = -J.im := by cases J; rfl
    have him0 : J.im = 0 := by omega
    rw [norm_gaussianInt_eq, him0] at hJnorm
    have hsq : J.re.natAbs * J.re.natAbs = p := by
      zify; rw [← sq, sq_abs]; linarith
    exact hp.out.not_isSquare ⟨J.re.natAbs, hsq.symm⟩
  have hJ_not_dvd_star : ¬ J ∣ star J := by
    rintro ⟨u, hu⟩
    have hun : u.norm = 1 := by
      have h1 := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hJnorm, hJs_norm] at h1
      have := hp.out.pos; nlinarith
    have hu_unit : IsUnit u := (isUnit_gaussianInt_iff u).mpr (isUnit_of_norm_eq_one hun)
    have hu1 : u = 1 := isPrimary_unit_unique hJprim hu_unit (by rw [mul_comm, ← hu]; exact hJs_prim)
    rw [hu1, mul_one] at hu; exact hJ_ne_star hu.symm
  have hJ_star_mul : J * star J = (p : GaussianInt) := by
    ext
    · have : (J * star J).re = J.norm := by cases J; simp [Zsqrtd.norm]
      rw [this, hJnorm]; simp
    · cases J; simp; ring
  have hprim_eq : ∀ n : ℕ, primFinset (p ^ n) =
      (Finset.range (n + 1)).image (fun r => J ^ r * star J ^ (n - r)) := by
    intro n
    induction n with
    | zero =>
      ext α; rw [mem_primFinset, pow_zero]
      simp only [Nat.zero_add, Finset.range_one, Finset.image_singleton, pow_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, hpr⟩
        have hu : IsUnit α := (isUnit_gaussianInt_iff α).mpr (isUnit_of_norm_eq_one (by simpa using hn))
        exact isPrimary_unit_unique isPrimary_one hu (by simpa using hpr)
      · rintro rfl; exact ⟨by simp [Zsqrtd.norm], isPrimary_one⟩
    | succ n ih =>
      ext α
      rw [mem_primFinset, Finset.mem_image]
      constructor
      · rintro ⟨hn, hpr⟩
        have hmul : J * star J ∣ α * star α := by
          rw [hJ_star_mul]
          have h1 : α * star α = (α.norm : GaussianInt) := by ext <;> simp [Zsqrtd.norm]; ring
          rw [h1, hn, pow_succ]
          refine ⟨((p ^ n : ℕ) : GaussianInt), ?_⟩; push_cast; ring
        have hJ_or_Js : J ∣ α ∨ star J ∣ α := by
          have hJd : J ∣ α * star α := dvd_trans (dvd_mul_right J (star J)) hmul
          rcases hJprime.dvd_or_dvd hJd with h1 | h2
          · exact Or.inl h1
          · right
            rcases h2 with ⟨q, hq⟩
            refine ⟨star q, ?_⟩
            have := congrArg star hq
            rw [star_star, star_mul, mul_comm] at this; exact this
        have hstep : ∀ (π : GaussianInt), IsPrimary π → π.norm = (p : ℤ) → π ∣ α →
            ∃ β ∈ primFinset (p ^ n), α = π * β := fun π hπp hπn hπd => by
          rcases hπd with ⟨β, hβ⟩
          have hβn : β.norm = ((p ^ n : ℕ) : ℤ) := by
            have h1 := congrArg Zsqrtd.norm hβ
            rw [hn, Zsqrtd.norm_mul, hπn] at h1
            have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
            have hpow : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
              rw [pow_succ]; push_cast; ring
            rw [hpow] at h1; exact mul_left_cancel₀ hppos.ne' h1.symm
          have hβodd : Odd β.norm := by
            rw [hβn, Int.odd_iff]
            have : ((p ^ n : ℕ) : ℤ) % 2 = ((p % 2) ^ n % 2 : ℕ) := by exact_mod_cast Nat.pow_mod p n 2
            have hp2' : p % 2 = 1 := by omega
            rw [this, hp2', one_pow]; decide
          have hβp : IsPrimary β := by
            rcases primUnit_isUnit hβodd with ⟨u, hu⟩
            have hpr1 : IsPrimary (π * (primUnit β * β)) := isPrimary_mul hπp (isPrimary_primUnit_mul hβodd)
            have hrew : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (π * (primUnit β * β)) = α := by
              rw [hβ, ← hu]
              have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
              calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (π * ((u : GaussianInt) * β))
                  = (((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt)) * (π * β) := by ring
                _ = π * β := by rw [hinv, one_mul]
            have huinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 :=
              isPrimary_unit_unique hpr1 u⁻¹.isUnit (by rw [hrew]; exact hpr)
            have hu1' : primUnit β = 1 := by
              rw [← hu]
              have hinv : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) = 1 := by exact_mod_cast u.inv_mul
              rw [huinv, one_mul] at hinv; exact hinv
            simpa [hu1'] using isPrimary_primUnit_mul hβodd
          exact ⟨β, mem_primFinset.mpr ⟨hβn, hβp⟩, hβ⟩
        rcases hJ_or_Js with hJα | hJsα
        · obtain ⟨β, hβmem, hαeq⟩ := hstep J hJprim hJnorm hJα
          rw [ih, Finset.mem_image] at hβmem
          obtain ⟨r, hr, rfl⟩ := hβmem
          rw [Finset.mem_range] at hr
          refine ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hαeq, show n + 1 - (r + 1) = n - r by omega, pow_succ]; ring
        · obtain ⟨β, hβmem, hαeq⟩ := hstep (star J) hJs_prim hJs_norm hJsα
          rw [ih, Finset.mem_image] at hβmem
          obtain ⟨r, hr, rfl⟩ := hβmem
          rw [Finset.mem_range] at hr
          refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hαeq, show n + 1 - r = (n - r) + 1 by omega, pow_succ]; ring
      · rintro ⟨r, hr, rfl⟩
        rw [Finset.mem_range] at hr
        refine ⟨?_, isPrimary_mul (isPrimary_pow hJprim r) (isPrimary_pow hJs_prim (n + 1 - r))⟩
        rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, hJnorm, hJs_norm, ← pow_add,
          show r + (n + 1 - r) = n + 1 by omega]; push_cast; rfl
  have hinj : ∀ n : ℕ, Set.InjOn (fun r => J ^ r * star J ^ (n - r)) (Finset.range (n + 1) : Set ℕ) := by
    intro n r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    have hJne : J ≠ 0 := hJprime.ne_zero
    have hJsne : star J ≠ 0 := by intro h0; have := congrArg star h0; simp at this; exact hJne this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : J ^ r₁ * star J ^ (n - r₂) * star J ^ (r₂ - r₁) =
          J ^ r₁ * star J ^ (n - r₂) * J ^ (r₂ - r₁) := by
        calc J ^ r₁ * star J ^ (n - r₂) * star J ^ (r₂ - r₁)
            = J ^ r₁ * star J ^ (n - r₁) := by rw [mul_assoc, ← pow_add, show n - r₂ + (r₂ - r₁) = n - r₁ by omega]
          _ = J ^ r₂ * star J ^ (n - r₂) := heq
          _ = J ^ r₁ * star J ^ (n - r₂) * J ^ (r₂ - r₁) := by
              rw [mul_right_comm, ← pow_add, show r₁ + (r₂ - r₁) = r₂ by omega]
      have h2 : star J ^ (r₂ - r₁) = J ^ (r₂ - r₁) :=
        mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hJne) (pow_ne_zero _ hJsne)) h1
      have hdvd : J ∣ star J ^ (r₂ - r₁) := by rw [h2]; exact dvd_pow_self J (by omega)
      exact hJ_not_dvd_star (hJprime.dvd_of_dvd_pow hdvd)
    · have h1 : J ^ r₂ * star J ^ (n - r₁) * J ^ (r₁ - r₂) =
          J ^ r₂ * star J ^ (n - r₁) * star J ^ (r₁ - r₂) := by
        calc J ^ r₂ * star J ^ (n - r₁) * J ^ (r₁ - r₂)
            = J ^ r₁ * star J ^ (n - r₁) := by rw [mul_right_comm, ← pow_add, show r₂ + (r₁ - r₂) = r₁ by omega]
          _ = J ^ r₂ * star J ^ (n - r₂) := heq
          _ = J ^ r₂ * star J ^ (n - r₁) * star J ^ (r₁ - r₂) := by
              rw [mul_assoc, ← pow_add, show n - r₁ + (r₁ - r₂) = n - r₂ by omega]
      have h2 : J ^ (r₁ - r₂) = star J ^ (r₁ - r₂) :=
        mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hJne) (pow_ne_zero _ hJsne)) h1
      have hdvd : J ∣ star J ^ (r₁ - r₂) := by rw [← h2]; exact dvd_pow_self J (by omega)
      exact hJ_not_dvd_star (hJprime.dvd_of_dvd_pow hdvd)
  -- Express heckeCoeff m (p^n) = (∑_{r=0}^n λ^r (star λ)^{n-r}).re where λ = jacobiSym m p * J
  let ε : ℤ := jacobiSym m p
  have hε_eq : jacobiSym (p : ℤ) m = ε := by
    dsimp only [ε]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hp4 hm_odd
  have hε_sq : ε ^ 2 = 1 := by
    dsimp only [ε]
    have hcop : (m : ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (hp.out.coprime_iff_not_dvd.mpr hpm).symm
    have hne0 : jacobiSym (m : ℤ) p ≠ 0 := fun h0 => (jacobiSym.eq_zero_iff.mp h0).2 hcop
    rcases jacobiSym.trichotomy (m : ℤ) p with h | h | h
    · exact absurd h hne0
    · rw [h]; norm_num
    · rw [h]; norm_num
  let lam : GaussianInt := (ε : GaussianInt) * J
  have hlam_sum : lam + star lam = (apEm m p : GaussianInt) := by
    have hsi : star (ε : GaussianInt) = (ε : GaussianInt) := by ext <;> simp
    rw [apEm_eq_twist m p hp2 hpm, hJap]
    dsimp only [lam, ε]
    rw [star_mul, hsi]
    ext
    · cases J; simp; ring
    · cases J; simp; ring
  have hlam_prod : lam * star lam = (p : GaussianInt) := by
    have hsi : star (ε : GaussianInt) = (ε : GaussianInt) := by ext <;> simp
    dsimp only [lam]
    rw [star_mul, hsi]
    calc (ε : GaussianInt) * J * (star J * (ε : GaussianInt))
        = ((ε ^ 2 : ℤ) : GaussianInt) * (J * star J) := by push_cast; ring
      _ = (p : GaussianInt) := by rw [hε_sq, Int.cast_one, one_mul, hJ_star_mul]
  let S : ℕ → GaussianInt := fun n => ∑ r ∈ Finset.range (n + 1), lam ^ r * star lam ^ (n - r)
  have hhecke_eq_S : ∀ n : ℕ, (heckeCoeff m (p ^ n) : GaussianInt) = S n := fun n => by
    rw [heckeCoeff_cast_gaussianInt, hprim_eq n, Finset.sum_image (hinj n)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hpr : IsPrimary (J ^ r * star J ^ (n - r)) :=
      isPrimary_mul (isPrimary_pow hJprim r) (isPrimary_pow hJs_prim (n - r))
    rw [psi_of_isPrimary m hpr]
    have hnorm : (J ^ r * star J ^ (n - r)).norm = (p : ℤ) ^ n := by
      rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, hJnorm, hJs_norm, ← pow_add,
        show r + (n - r) = n by omega]
    rw [hnorm, jacobiSym.pow_left, hε_eq]
    have hsi : star (ε : GaussianInt) = (ε : GaussianInt) := by ext <;> simp
    dsimp only [lam]
    rw [star_mul, hsi, mul_pow, mul_pow]
    calc ((ε ^ n : ℤ) : GaussianInt) * (J ^ r * star J ^ (n - r))
        = (ε : GaussianInt) ^ (r + (n - r)) * (J ^ r * star J ^ (n - r)) := by
            rw [show r + (n - r) = n by omega]; push_cast; rfl
      _ = (ε : GaussianInt) ^ r * J ^ r * (star J ^ (n - r) * (ε : GaussianInt) ^ (n - r)) := by
            rw [pow_add]; ring
  have hS0 : S 0 = 1 := by simp [S]
  have hS1 : S 1 = (apEm m p : GaussianInt) := by
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one]
    rw [add_comm]; exact hlam_sum
  have hSrec : ∀ n : ℕ, S (n + 2) - (apEm m p : GaussianInt) * S (n + 1) + (p : GaussianInt) * S n = 0 := fun n => by
    rw [← hlam_sum, ← hlam_prod]
    have h1 : lam * S (n + 1) = ∑ r ∈ Finset.range (n + 2), lam ^ (r + 1) * star lam ^ (n + 1 - r) := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring
    have h2 : star lam * S (n + 1) = ∑ r ∈ Finset.range (n + 2), lam ^ r * star lam ^ (n + 2 - r) := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show n + 2 - r = (n + 1 - r) + 1 by omega, pow_succ']; ring
    have h3 : lam * star lam * S n = ∑ r ∈ Finset.range (n + 1), lam ^ (r + 1) * star lam ^ (n + 1 - r) := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ', pow_succ']; ring
    have h4 : S (n + 2) = star lam * S (n + 1) + lam ^ (n + 2) := by
      rw [h2]; dsimp only [S]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h5 : lam * S (n + 1) = lam * star lam * S n + lam ^ (n + 2) := by
      rw [h1, h3, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [add_mul, h4, h5]; ring
  symm
  refine invOfUnit_quadratic_coeff (apEm m p) (p : ℤ) (fun n => heckeCoeff m (p ^ n)) ?_ ?_ ?_ k
  · have := congrArg Zsqrtd.re (hhecke_eq_S 0); rw [hS0] at this; simpa using this
  · have := congrArg Zsqrtd.re (hhecke_eq_S 1); rw [hS1] at this; simpa using this
  · intro n
    have h := congrArg Zsqrtd.re (hSrec n)
    rw [← hhecke_eq_S (n + 2), ← hhecke_eq_S (n + 1), ← hhecke_eq_S n] at h
    simpa using h

/-! Part 3: Local reduction of E_m : y^2 = x^3 - m^2 x at all primes and LFunction = heckeCoeff m -/

/-- The elliptic curve E_m : y^2 = x^3 - m^2 x over ℚ. -/
private def EmCurve (m : ℕ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((m : ℚ) ^ 2), a₆ := 0 }

/-- The integral model of E_m over any commutative ring R. -/
private def EmCurveRing (R : Type*) [CommRing R] (m : ℕ) : WeierstrassCurve R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((m : R) ^ 2), a₆ := 0 }

private lemma EmCurveRing_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (EmCurveRing R m).map f = EmCurveRing S m := by
  ext <;> simp [EmCurveRing]

private lemma EmCurveRing_baseChange (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ) :
    (EmCurveRing R m).baseChange K = EmCurveRing K m :=
  EmCurveRing_map (algebraMap R K) m

private lemma EmCurveRing_Δ (R : Type*) [CommRing R] (m : ℕ) :
    (EmCurveRing R m).Δ = 64 * (m : R) ^ 6 := by
  simp only [EmCurveRing, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma EmCurveRing_c₄ (R : Type*) [CommRing R] (m : ℕ) :
    (EmCurveRing R m).c₄ = 48 * (m : R) ^ 2 := by
  simp only [EmCurveRing, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- A ring isomorphism induces a bijection between points of elliptic curves. -/
private noncomputable def pointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) [W.IsElliptic] :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point := by
  haveI hEll2 : (W.map e.toRingHom).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.isElliptic_iff W).mp inferInstance).map e.toRingHom
  let eEq : {xy : F₁ × F₁ // W.toAffine.Equation xy.1 xy.2} ≃
      {xy : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation xy.1 xy.2} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨⟨e x, e y⟩, (W.toAffine.map_equation (f := e.toRingHom) e.injective x y).mpr h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨⟨e.symm x, e.symm y⟩,
        (W.toAffine.map_equation (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp
          (by simpa [e.apply_symm_apply] using h)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
  exact (WeierstrassCurve.Affine.pointEquiv W.toAffine).trans <|
    (eEq.optionCongr).trans (WeierstrassCurve.Affine.pointEquiv (W.map e.toRingHom).toAffine).symm

/-- A variable change over a field preserves the number of points on an elliptic curve. -/
private noncomputable def pointEquivOfVariableChange {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point := by
  have hpoly : ∀ x y : F,
      let X : F := (C.u : F) ^ 2 * x + C.r
      let Y : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
      (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    intro x y
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
    rw [hinv]
    field_simp [hu]
    ring
  have hiff : ∀ x y : F,
      (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    have hp := hpoly x y
    dsimp only at hp
    have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 C.u.ne_zero
    constructor
    · intro h
      have h0 : y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆) = 0 := sub_eq_zero.mpr h
      rw [h0, mul_zero] at hp
      exact sub_eq_zero.mp hp
    · intro h
      have h0 : ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
          (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) = 0 := sub_eq_zero.mpr h
      rw [h0] at hp
      have := (mul_eq_zero.mp hp.symm).resolve_left hu6
      exact sub_eq_zero.mp this
  let eEq : {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨(C.u : F) ^ 2 * x + C.r, (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t⟩, (hiff x y).mp h⟩
      invFun := fun ⟨⟨X, Y⟩, h⟩ =>
        let x : F := (C.u : F)⁻¹ ^ 2 * (X - C.r)
        let y : F := (C.u : F)⁻¹ ^ 3 * (Y - C.s * (X - C.r) - C.t)
        ⟨⟨x, y⟩, (hiff x y).mpr (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          have hX : (C.u : F) ^ 2 * x + C.r = X := by dsimp only [x]; field_simp [hu]; ring
          have hY : (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t = Y := by
            dsimp only [x, y]; field_simp [hu]; ring
          rw [hX, hY]; exact h)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        ext <;> dsimp <;> field_simp [hu] <;> ring
      right_inv := fun ⟨⟨X, Y⟩, _⟩ => by
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        ext <;> dsimp <;> field_simp [hu] <;> ring }
  exact (WeierstrassCurve.Affine.pointEquiv (C • W).toAffine).trans <|
    (eEq.optionCongr).trans (WeierstrassCurve.Affine.pointEquiv W.toAffine).symm

/-- For p prime and ¬ p ∣ 2*m, the number of points on E_m over ZMod p is 1 + affCount m p. -/
private lemma card_point_EmCurve_zmod {m p : ℕ} [hp : Fact p.Prime] (hpm : ¬ p ∣ 2 * m) :
    Nat.card (EmCurveRing (ZMod p) m).toAffine.Point = 1 + affCount m p := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2m_ne : (64 * (m : ZMod p) ^ 6) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 64 * m ^ 6 := by
      have : ((64 * m ^ 6 : ℕ) : ZMod p) = 0 := by simpa using h0
      exact (ZMod.natCast_eq_zero_iff (64 * m ^ 6) p).mp this
    have : p ∣ 2 * m := by
      rcases hp.out.dvd_mul.mp hdvd with h64 | hm6
      · have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by simpa using h64)
        exact dvd_mul_of_dvd_left h2 m
      · exact dvd_mul_of_dvd_right (hp.out.dvd_of_dvd_pow hm6) 2
    exact hpm this
  have hEll : (EmCurveRing (ZMod p) m).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, EmCurveRing_Δ, isUnit_iff_ne_zero]
    exact h2m_ne
  rw [Nat.card_congr (WeierstrassCurve.Affine.pointEquiv (EmCurveRing (ZMod p) m).toAffine)]
  change Nat.card (Option {xy : ZMod p × ZMod p // (EmCurveRing (ZMod p) m).toAffine.Equation xy.1 xy.2}) =
    1 + affCount m p
  rw [Nat.card_eq_fintype_card, Fintype.card_option]
  have hcard : Fintype.card {xy : ZMod p × ZMod p // (EmCurveRing (ZMod p) m).toAffine.Equation xy.1 xy.2} =
      affCount m p := by
    rw [Fintype.card_subtype, affCount]
    congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      WeierstrassCurve.Affine.equation_iff, EmCurveRing]
    constructor <;> intro h <;> linear_combination h
  rw [hcard]; ring

section LocalReduction

open IsDedekindDomain NumberField

private noncomputable def resFieldEquivZMod
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  exact (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField

private lemma natCard_resField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have : NeZero p := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero⟩
  rw [Nat.card_congr (resFieldEquivZMod v).toEquiv, Nat.card_zmod]

private lemma isUnit_natCast_of_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ}
    (hn : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ n) :
    IsUnit (n : v.adicCompletionIntegers ℚ) := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let eR := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have hunit_iff : ∀ x, IsUnit x ↔ IsUnit (eR x) := fun x =>
    ⟨fun h => h.map eR.toRingHom, fun h => by simpa using h.map eR.symm.toRingHom⟩
  rw [hunit_iff, map_natCast]
  by_contra hnu
  have hmem : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal (n : ℤ_[p])).mpr hnu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
  exact hn ((ZMod.natCast_eq_zero_iff n p).mp hmem)

private lemma valuation_natCast_eq_one (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ}
    (hn : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ n) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (n : v.adicCompletion ℚ) = 1 := by
  have hu : IsUnit (n : v.adicCompletionIntegers ℚ) := isUnit_natCast_of_not_dvd v hn
  have hmem : algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
      (n : v.adicCompletionIntegers ℚ) ∈
      MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
        (v.adicCompletion ℚ)) := by
    rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid]
    exact ⟨(n : v.adicCompletionIntegers ℚ), hu, rfl⟩
  simpa only [MonoidHom.mem_mker, map_natCast] using hmem

private lemma valuation_prime_eq_exp_neg_one (v : HeightOneSpectrum (𝓞 ℚ)) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) ((Rat.HeightOneSpectrum.primesEquiv v).1 : v.adicCompletion ℚ) =
      ↑(Multiplicative.ofAdd (-1 : ℤ)) := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have hp : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let val := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let eR : R ≃+* ℤ_[p] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have hunit_iff : ∀ x : R, IsUnit x ↔ IsUnit (eR x) := fun x =>
    ⟨fun h => h.map eR.toRingHom, fun h => by simpa using h.map eR.symm.toRingHom⟩
  have hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit_iff, map_natCast]
    intro hu
    have hker : (p : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hker
    exact hker hu
  have hp_dvd_of_mem : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R → (p : R) ∣ x := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit_iff] at hx
    have hx' : eR x ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal (eR x)).mpr hx
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx'
    rcases hx' with ⟨c, hc⟩
    refine ⟨eR.symm c, ?_⟩
    apply eR.injective
    rw [map_mul, map_natCast, eR.apply_symm_apply, hc]
  obtain ⟨ϖ, hϖ⟩ := HeightOneSpectrum.valuation_exists_uniformizer K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hϖ_lt : val ϖ < 1 := by
    rw [hϖ]
    exact WithZero.coe_lt_coe.mpr (by decide)
  obtain ⟨ϖR, hϖR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (le_of_lt hϖ_lt)
  have hϖ_mem : ϖR ∈ IsLocalRing.maximalIdeal R := by
    rw [← hϖR] at hϖ_lt
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal R) ϖR).mp hϖ_lt
  rcases hp_dvd_of_mem ϖR hϖ_mem with ⟨c, hc⟩
  have hle1 : (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ≤ val (p : K) := by
    have hmul : val ϖ = val (p : K) * val (algebraMap R K c) := by
      rw [← hϖR, hc, map_mul, map_natCast, Valuation.map_mul]
    have hc_le : val (algebraMap R K c) ≤ 1 :=
      HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) c
    calc (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) = val ϖ := hϖ.symm
      _ = val (p : K) * val (algebraMap R K c) := hmul
      _ ≤ val (p : K) * 1 := by gcongr
      _ = val (p : K) := mul_one _
  have hle2 : val (p : K) ≤ ↑(Multiplicative.ofAdd (-1 : ℤ)) := by
    have hp_lt : val (p : K) < 1 := by
      have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)
        (IsDiscreteValuationRing.maximalIdeal R) (p : R)).mpr hp_mem
      simpa only [map_natCast] using this
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    have hp_ne : val (p : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero
    cases hval : val (p : K) with
    | zero => exact absurd hval hp_ne
    | coe g =>
      rw [hval] at hp_lt
      have hg : Multiplicative.toAdd g < 0 := by
        have : g < Multiplicative.ofAdd (0 : ℤ) := WithZero.coe_lt_coe.mp hp_lt
        exact Multiplicative.toAdd_lt.mpr this
      have hg' : Multiplicative.toAdd g ≤ -1 := by omega
      exact WithZero.coe_le_coe.mpr (Multiplicative.toAdd_le.mp hg')
  exact le_antisymm hle2 hle1

private lemma localEulerFactor_EmCurve_bad {m : ℕ} (hm_odd : Odd m) (hm_sf : Squarefree m)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hbad : (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ 2 * m) :
    ((EmCurve m).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = 1 := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let val := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let W : WeierstrassCurve K := (EmCurve m).baseChange K
  have hW_eq : W = EmCurveRing K m := by
    change (EmCurveRing ℚ m).baseChange K = EmCurveRing K m
    exact EmCurveRing_baseChange ℚ K m
  have hW_int : WeierstrassCurve.IsIntegral R W :=
    ⟨EmCurveRing R m, by rw [hW_eq, EmCurveRing_baseChange]⟩
  have hvp : val (p : K) = ↑(Multiplicative.ofAdd (-1 : ℤ)) := valuation_prime_eq_exp_neg_one v
  have hval_Δ : val W.Δ = ↑(Multiplicative.ofAdd (-6 : ℤ)) ∧ val W.c₄ < 1 := by
    rw [hW_eq, EmCurveRing_Δ, EmCurveRing_c₄]
    rcases hp.dvd_mul.mp hbad with hp2 | hpm
    · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      have h2nm : ¬ p ∣ m := by rw [hp_eq2]; exact Nat.not_even_iff_odd.mpr hm_odd |>.imp fun h => (even_iff_two_dvd.mpr h)
      have hval_m : val (m : K) = 1 := valuation_natCast_eq_one v h2nm
      have h64 : (64 : K) = (p : K) ^ 6 := by rw [hp_eq2]; norm_num
      have h48 : (48 : K) = (p : K) ^ 4 * (3 : K) := by rw [hp_eq2]; norm_num
      constructor
      · rw [h64, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hvp, hval_m, one_pow, mul_one]
        rfl
      · rw [h48, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
          hvp, hval_m, one_pow, mul_one]
        have h3 : val (3 : K) ≤ 1 := by
          simpa only [map_ofNat] using
            HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (3 : R)
        calc (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 4 * val (3 : K)
            ≤ (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 4 * 1 := by gcongr
          _ < 1 := by rw [mul_one]; exact WithZero.coe_lt_coe.mpr (by decide)
    · rcases hpm with ⟨m', hm'⟩
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hm'
        exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr ⟨m', hm'⟩)
      have hnm' : ¬ p ∣ m' := by
        intro h
        have hsq : p * p ∣ m := by rcases h with ⟨q, hq⟩; exact ⟨q, by rw [hm', hq]; ring⟩
        exact hp.not_isUnit (hm_sf p hsq)
      have hn2 : ¬ p ∣ 2 := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have hval_64m' : val (64 * (m' : K) ^ 6) = 1 := by
        have : (64 * (m' : K) ^ 6) = ((64 * m' ^ 6 : ℕ) : K) := by
          rw [Nat.cast_mul, Nat.cast_pow]; norm_num
        rw [this]
        apply valuation_natCast_eq_one v
        intro hd
        rcases hp.dvd_mul.mp hd with h64 | hm6
        · exact hn2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by simpa using h64))
        · exact hnm' (hp.dvd_of_dvd_pow hm6)
      have hm_cast : (m : K) = (p : K) * (m' : K) := by rw [hm', Nat.cast_mul]
      constructor
      · have hΔ_eq : 64 * (m : K) ^ 6 = (p : K) ^ 6 * (64 * (m' : K) ^ 6) := by rw [hm_cast]; ring
        rw [hΔ_eq, Valuation.map_mul, Valuation.map_pow, hvp, hval_64m', mul_one]
        rfl
      · have hc4_eq : 48 * (m : K) ^ 2 = (p : K) ^ 2 * ((48 * m' ^ 2 : ℕ) : K) := by
          rw [hm_cast, Nat.cast_mul, Nat.cast_pow]; norm_num; ring
        rw [hc4_eq, Valuation.map_mul, Valuation.map_pow, hvp]
        have hle : val ((48 * m' ^ 2 : ℕ) : K) ≤ 1 := by
          simpa only [map_natCast] using
            HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) ((48 * m' ^ 2 : ℕ) : R)
        calc (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 2 * val ((48 * m' ^ 2 : ℕ) : K)
            ≤ (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 2 * 1 := by gcongr
          _ < 1 := by rw [mul_one]; exact WithZero.coe_lt_coe.mpr (by decide)
  -- Show W is already IsMinimal R W
  have hW_min : WeierstrassCurve.IsMinimal R W := by
    refine ⟨⟨by simpa using hW_int, fun C hC => ?_⟩⟩
    intro hle
    have : WeierstrassCurve.IsIntegral R W := hW_int
    have : WeierstrassCurve.IsIntegral R (C • W) := hC
    dsimp only at hle ⊢
    rw [one_smul] at hle ⊢
    change (WeierstrassCurve.valuation_Δ_aux R (C • W)).1 ≤ (WeierstrassCurve.valuation_Δ_aux R W).1
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W]
    have hCW_le : val (C • W).Δ ≤ 1 := (WeierstrassCurve.valuation_Δ_aux R (C • W)).2 |> fun h => by
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W)] at h
    rw [WeierstrassCurve.variableChange_Δ, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hval_Δ.1] at hCW_le ⊢
    have hu_ne : val (C.u : K) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact C.u.ne_zero
    cases hvu : val (C.u : K) with
    | zero => exact absurd hvu hu_ne
    | coe g =>
      rw [hvu] at hCW_le
      let k : ℤ := Multiplicative.toAdd g
      have hg : g = Multiplicative.ofAdd k := rfl
      rw [hg] at hCW_le ⊢
      have hpow : (↑(Multiplicative.ofAdd k) : WithZero (Multiplicative ℤ))⁻¹ ^ 12 * ↑(Multiplicative.ofAdd (-6 : ℤ)) =
          ↑(Multiplicative.ofAdd (-12 * k - 6 : ℤ)) := by
        rw [← WithZero.coe_inv, ← WithZero.coe_pow, ← WithZero.coe_mul]
        congr 1; rw [← ofAdd_neg, ← ofAdd_nsmul, ← ofAdd_add]; congr 1; ring
      rw [hpow] at hCW_le ⊢
      have hk : -12 * k - 6 ≤ 0 := Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp hCW_le)
      have hk0 : 0 ≤ k := by omega
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
  -- Now compare W' = W.minimal R with W
  let W' : WeierstrassCurve K := W.minimal R
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  have hW'_eq : W' = C • W := rfl
  have : WeierstrassCurve.IsIntegral R W := hW_int
  have hΔ_eq : val W'.Δ = val W.Δ := by
    have h1 : val W'.Δ ≤ val W.Δ := by
      have hW'_int : WeierstrassCurve.IsIntegral R (C • W) := by rw [← hW'_eq]; infer_instance
      have hmax := hW_min.val_Δ_maximal.2 hW'_int
      have hmax' : (WeierstrassCurve.valuation_Δ_aux R W').1 ≤ (WeierstrassCurve.valuation_Δ_aux R W).1 := by
        by_contra hlt; push Not at hlt
        have hlt' : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W) ≤
            WeierstrassCurve.valuation_Δ_aux R (C • W) := by
          rw [one_smul, ← hW'_eq]; exact le_of_lt hlt
        have hge := hmax hlt'
        dsimp only at hge
        rw [one_smul, ← hW'_eq] at hge
        exact not_le_of_gt hlt hge
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W',
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W] at hmax'
    have h2 : val W.Δ ≤ val W'.Δ := by
      have hW_is : WeierstrassCurve.IsIntegral R (C⁻¹ • W') := by
        rw [hW'_eq, inv_smul_smul]; exact hW_int
      have hmax := (inferInstance : WeierstrassCurve.IsMinimal R W').val_Δ_maximal.2 hW_is
      have hmax' : (WeierstrassCurve.valuation_Δ_aux R W).1 ≤ (WeierstrassCurve.valuation_Δ_aux R W').1 := by
        rw [show W = C⁻¹ • W' by rw [hW'_eq, inv_smul_smul]]
        by_contra hlt; push Not at hlt
        have hlt' : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W') ≤
            WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') := by
          rw [one_smul]; exact le_of_lt hlt
        have hge := hmax hlt'
        dsimp only at hge
        rw [one_smul] at hge
        exact not_le_of_gt hlt hge
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W'] at hmax'
    exact le_antisymm h1 h2
  have hval_u : val (C.u : K) = 1 := by
    have h := hΔ_eq
    rw [hW'_eq, WeierstrassCurve.variableChange_Δ, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hval_Δ.1] at h
    have hpow1 : (val (C.u : K))⁻¹ ^ 12 = 1 := by
      have hne : (↑(Multiplicative.ofAdd (-6 : ℤ)) : WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
      exact mul_right_cancel₀ hne (by rw [one_mul]; exact h)
    have hu_ne : val (C.u : K) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact C.u.ne_zero
    cases hvu : val (C.u : K) with
    | zero => exact absurd hvu hu_ne
    | coe g =>
      rw [hvu] at hpow1
      let k : ℤ := Multiplicative.toAdd g
      have hg : g = Multiplicative.ofAdd k := rfl
      rw [hg] at hpow1 ⊢
      have h12 : (↑(Multiplicative.ofAdd k) : WithZero (Multiplicative ℤ))⁻¹ ^ 12 =
          ↑(Multiplicative.ofAdd (-12 * k : ℤ)) := by
        rw [← WithZero.coe_inv, ← WithZero.coe_pow]
        congr 1; rw [← ofAdd_neg, ← ofAdd_nsmul]; congr 1; ring
      rw [h12] at hpow1
      have hk0 : -12 * k = 0 := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hpow1)
      have : k = 0 := by omega
      rw [this]; rfl
  have hAdd : W'.HasAdditiveReduction R := by
    rw [WeierstrassCurve.hasAdditiveReduction_iff]
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [hΔ_eq, hval_Δ.1]; exact WithZero.coe_lt_coe.mpr (by decide)
    · rw [hW'_eq, WeierstrassCurve.variableChange_c₄, Valuation.map_mul, Valuation.map_pow,
        Units.val_inv_eq_inv_val, map_inv₀, hval_u, inv_one, one_pow, one_mul]
      exact hval_Δ.2
  have hpoly : W.localPolynomial R = 1 := by
    simp only [WeierstrassCurve.localPolynomial, show W.minimal R = W' from rfl]
    have hng : ¬ W'.HasGoodReduction R := hAdd.not_hasGoodReduction
    have hnm : ¬ W'.HasMultiplicativeReduction R := fun hm =>
      (ne_of_lt hAdd.additiveReduction) hm.multiplicativeReduction
    have hns : ¬ W'.HasSplitMultiplicativeReduction R := fun hs => hnm hs.toHasMultiplicativeReduction
    rw [if_neg hng, if_neg hns, if_neg hnm]
  change W.localEulerFactor R = 1
  simp only [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, hpoly]
  have hinv1 : PowerSeries.invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using h
  rw [hinv1, map_one]

private lemma localPolynomial_EmCurve_good {m : ℕ} (v : HeightOneSpectrum (𝓞 ℚ))
    (hgood : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ 2 * m) :
    let p := (Rat.HeightOneSpectrum.primesEquiv v).1
    haveI : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    haveI : NeZero p := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero⟩
    ((EmCurve m).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C (apEm m p) * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have hp : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let val := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let W : WeierstrassCurve K := (EmCurve m).baseChange K
  have hW_eq : W = EmCurveRing K m := EmCurveRing_baseChange ℚ K m
  have hW_int : WeierstrassCurve.IsIntegral R W :=
    ⟨EmCurveRing R m, by rw [hW_eq, EmCurveRing_baseChange]⟩
  have hnd2 : ¬ p ∣ 2 := fun h => hgood (dvd_mul_of_dvd_left h m)
  have hndm : ¬ p ∣ m := fun h => hgood (dvd_mul_of_dvd_right h 2)
  have hval2 : val (2 : K) = 1 := valuation_natCast_eq_one v hnd2
  have hvalm : val (m : K) = 1 := valuation_natCast_eq_one v hndm
  have hval_Δ : val W.Δ = 1 := by
    rw [hW_eq, EmCurveRing_Δ]
    have : (64 : K) = (2 : K) ^ 6 := by norm_num
    rw [this, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hval2, hvalm]
    simp
  -- W' = W.minimal R has val W'.Δ = 1
  let W' : WeierstrassCurve K := W.minimal R
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  have hW'_eq : W' = C • W := rfl
  have : WeierstrassCurve.IsIntegral R W := hW_int
  have hΔ_eq : val W'.Δ = 1 := by
    have h1 : val W'.Δ ≤ 1 := by
      have := (WeierstrassCurve.valuation_Δ_aux R W').2
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W'] at this
    have h2 : 1 ≤ val W'.Δ := by
      rw [← hval_Δ]
      have hW_is : WeierstrassCurve.IsIntegral R (C⁻¹ • W') := by
        rw [hW'_eq, inv_smul_smul]; exact hW_int
      have hmax := (inferInstance : WeierstrassCurve.IsMinimal R W').val_Δ_maximal.2 hW_is
      have hmax' : (WeierstrassCurve.valuation_Δ_aux R W).1 ≤ (WeierstrassCurve.valuation_Δ_aux R W').1 := by
        rw [show W = C⁻¹ • W' by rw [hW'_eq, inv_smul_smul]]
        by_contra hlt; push Not at hlt
        have hlt' : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W') ≤
            WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') := by
          rw [one_smul]; exact le_of_lt hlt
        have hge := hmax hlt'
        dsimp only at hge
        rw [one_smul] at hge
        exact not_le_of_gt hlt hge
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W'] at hmax'
    exact le_antisymm h1 h2
  have hGood : W'.HasGoodReduction R :=
    (WeierstrassCurve.hasGoodReduction_iff R W').mpr ⟨inferInstance, hΔ_eq⟩
  -- Deduce val(C.u) = 1, val(C.s) ≤ 1, val(C.t) ≤ 1, val(C.r) ≤ 1
  have hval_u : val (C.u : K) = 1 := by
    have h := hΔ_eq
    rw [hW'_eq, WeierstrassCurve.variableChange_Δ, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hval_Δ, mul_one] at h
    have hu_ne : val (C.u : K) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact C.u.ne_zero
    cases hvu : val (C.u : K) with
    | zero => exact absurd hvu hu_ne
    | coe g =>
      rw [hvu] at h
      let k : ℤ := Multiplicative.toAdd g
      have hg : g = Multiplicative.ofAdd k := rfl
      rw [hg] at h ⊢
      have h12 : (↑(Multiplicative.ofAdd k) : WithZero (Multiplicative ℤ))⁻¹ ^ 12 =
          ↑(Multiplicative.ofAdd (-12 * k : ℤ)) := by
        rw [← WithZero.coe_inv, ← WithZero.coe_pow]
        congr 1; rw [← ofAdd_neg, ← ofAdd_nsmul]; congr 1; ring
      rw [h12] at h
      have hk0 : -12 * k = 0 := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp h)
      have : k = 0 := by omega
      rw [this]; rfl
  have ha1_le : val W'.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W']
    exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha3_le : val W'.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W']
    exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha6_le : val W'.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W']
    exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have hval_u_inv : val (C.u : K)⁻¹ = 1 := by
    rw [map_inv₀ val, hval_u, inv_one]
  have hval_s : val C.s ≤ 1 := by
    have h1 : W'.a₁ = (C.u : K)⁻¹ * (2 * C.s) := by
      rw [hW'_eq, WeierstrassCurve.variableChange_a₁, hW_eq]; simp [EmCurveRing]
    rw [h1, Valuation.map_mul, Valuation.map_mul, hval_u_inv, one_mul, hval2, one_mul] at ha1_le
    exact ha1_le
  have hval_t : val C.t ≤ 1 := by
    have h3 : W'.a₃ = (C.u : K)⁻¹ ^ 3 * (2 * C.t) := by
      rw [hW'_eq, WeierstrassCurve.variableChange_a₃, hW_eq]; simp [EmCurveRing]
    rw [h3, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hval_u_inv,
      one_pow, one_mul, hval2, one_mul] at ha3_le
    exact ha3_le
  have hval_r : val C.r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h6 : W'.a₆ = (C.u : K)⁻¹ ^ 6 * (C.r ^ 3 - (m : K) ^ 2 * C.r - C.t ^ 2) := by
      rw [hW'_eq, WeierstrassCurve.variableChange_a₆, hW_eq]
      simp only [EmCurveRing, Units.val_inv_eq_inv_val, zero_add, mul_zero, add_zero, sub_zero]
      ring
    have hr3 : C.r ^ 3 = (C.u : K) ^ 6 * W'.a₆ + (m : K) ^ 2 * C.r + C.t ^ 2 := by
      have hu : (C.u : K) ≠ 0 := C.u.ne_zero
      rw [h6, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 6 hu), one_mul]; ring
    have hbound : val (C.r ^ 3) ≤ max (max (val ((C.u : K) ^ 6 * W'.a₆)) (val ((m : K) ^ 2 * C.r))) (val (C.t ^ 2)) := by
      rw [hr3]
      exact (val.map_add _ _).trans (max_le_max_right _ (val.map_add _ _))
    have ht1 : val ((C.u : K) ^ 6 * W'.a₆) ≤ 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, hval_u, one_pow, one_mul]; exact ha6_le
    have ht2 : val ((m : K) ^ 2 * C.r) = val C.r := by
      rw [Valuation.map_mul, Valuation.map_pow, hvalm, one_pow, one_mul]
    have ht3 : val (C.t ^ 2) ≤ 1 := by
      rw [Valuation.map_pow]; exact pow_le_one₀ zero_le hval_t
    have hr3_le : val C.r ^ 3 ≤ val C.r := by
      rw [← Valuation.map_pow]
      refine hbound.trans (max_le (max_le (ht1.trans hgt.le) ht2.le) (ht3.trans hgt.le))
    have hlt_pow : val C.r < val C.r ^ 3 := by
      have hsq : val C.r < val C.r * val C.r := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)
      have hcb : val C.r * val C.r < val C.r * (val C.r * val C.r) := by
        have hpos : 0 < val C.r * val C.r := mul_pos (lt_trans zero_lt_one hgt) (lt_trans zero_lt_one hgt)
        simpa only [one_mul] using mul_lt_mul_of_pos_right hgt hpos
      have hcube : val C.r * (val C.r * val C.r) = val C.r ^ 3 := by
        rw [pow_succ, pow_succ, pow_one, mul_assoc]
      calc val C.r < val C.r * val C.r := hsq
        _ < val C.r * (val C.r * val C.r) := hcb
        _ = val C.r ^ 3 := hcube
    exact not_le_of_gt hlt_pow hr3_le
  -- Lift C to VariableChange R
  have hu_mem : (C.u : K) ∈ (IsUnit.submonoid R).map (algebraMap R K) := by
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid, MonoidHom.mem_mker]
    exact hval_u
  rcases hu_mem with ⟨uR, huR_unit, huR_eq⟩
  have huR_isUnit : IsUnit uR := huR_unit
  obtain ⟨rR, hrR_eq⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_r
  obtain ⟨sR, hsR_eq⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_s
  obtain ⟨tR, htR_eq⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_t
  let C_R : WeierstrassCurve.VariableChange R := ⟨huR_isUnit.unit, rR, sR, tR⟩
  have hCR_map : C_R.map (algebraMap R K) = C := by
    rcases C with ⟨uC, rC, sC, tC⟩
    dsimp only at huR_eq hrR_eq hsR_eq htR_eq
    simp only [WeierstrassCurve.VariableChange.map, C_R]
    congr 1
    exact Units.ext huR_eq
  have hint_eq : WeierstrassCurve.integralModel R W' = C_R • EmCurveRing R m := by
    have hinj := IsFractionRing.injective R K
    have h1 : (WeierstrassCurve.integralModel R W').map (algebraMap R K) =
        (C_R • EmCurveRing R m).map (algebraMap R K) := by
      change (WeierstrassCurve.integralModel R W').baseChange K = _
      rw [WeierstrassCurve.baseChange_integralModel_eq, hW'_eq, ← WeierstrassCurve.map_variableChange,
        hCR_map, EmCurveRing_map, hW_eq]
    apply WeierstrassCurve.ext
    · exact hinj (by simpa using congrArg WeierstrassCurve.a₁ h1)
    · exact hinj (by simpa using congrArg WeierstrassCurve.a₂ h1)
    · exact hinj (by simpa using congrArg WeierstrassCurve.a₃ h1)
    · exact hinj (by simpa using congrArg WeierstrassCurve.a₄ h1)
    · exact hinj (by simpa using congrArg WeierstrassCurve.a₆ h1)
  -- Compute Nat.card (W'.reduction R).toAffine.Point = 1 + affCount m p
  have hEll_red : (W'.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hGood
  let eRes : IsLocalRing.ResidueField R ≃+* ZMod p := resFieldEquivZMod v
  let φ : R →+* ZMod p := eRes.toRingHom.comp (IsLocalRing.residue R)
  have hmap_red : (W'.reduction R).map eRes.toRingHom =
      (C_R.map φ) • EmCurveRing (ZMod p) m := by
    rw [WeierstrassCurve.reduction, hint_eq, WeierstrassCurve.map_map,
      ← WeierstrassCurve.map_variableChange, EmCurveRing_map]
  have hEll_zmod : (EmCurveRing (ZMod p) m).IsElliptic := by
    have h1 : ((W'.reduction R).map eRes.toRingHom).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact ((WeierstrassCurve.isElliptic_iff _).mp hEll_red).map eRes.toRingHom
    rw [hmap_red, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ] at h1
    rw [WeierstrassCurve.isElliptic_iff]
    exact (IsUnit.mul_iff.mp h1).2
  have hcard_pts : Nat.card (W'.reduction R).toAffine.Point = 1 + affCount m p := by
    have e1 := pointEquivOfRingEquiv eRes (W'.reduction R)
    have hcard1 : Nat.card (W'.reduction R).toAffine.Point =
        Nat.card ((W'.reduction R).map eRes.toRingHom).toAffine.Point :=
      Nat.card_congr e1
    rw [hcard1, hmap_red]
    have : (EmCurveRing (ZMod p) m).IsElliptic := hEll_zmod
    rw [Nat.card_congr (pointEquivOfVariableChange (C_R.map φ) (EmCurveRing (ZMod p) m))]
    exact card_point_EmCurve_zmod hgood
  have hcard_q : Nat.card (IsLocalRing.ResidueField R) = p :=
    natCard_resField_adicCompletionIntegers v
  change W.localPolynomial R = 1 - Polynomial.C (apEm m p) * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2
  simp only [WeierstrassCurve.localPolynomial, show W.minimal R = W' from rfl,
    if_pos hGood, hcard_q, hcard_pts]
  have ha_eq : (p : ℤ) + 1 - ((1 + affCount m p : ℕ) : ℤ) = apEm m p := by
    simp only [apEm]; push_cast; ring
  rw [ha_eq]

private lemma localEulerFactor_EmCurve_good_pow {m : ℕ} (hm_odd : Odd m)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hgood : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ 2 * m) (k : ℕ) :
    ((EmCurve m).baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ) ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ k) =
      heckeCoeff m ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ k) := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  have hp : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard_q : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
    natCard_resField_adicCompletionIntegers v
  change WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      ((EmCurve m).baseChange (v.adicCompletion ℚ)) (p ^ k) = heckeCoeff m (p ^ k)
  rw [WeierstrassCurve.localEulerFactor, hcard_q,
    ArithmeticFunction.ofPowerSeries_apply_pow hp.out.one_lt,
    WeierstrassCurve.localPowerSeries, localPolynomial_EmCurve_good v hgood]
  change ¬ p ∣ 2 * m at hgood
  have hp_ne2 : p ≠ 2 := fun h => hgood (by rw [h]; exact dvd_mul_right 2 m)
  have hpm : ¬ p ∣ m := fun h => hgood (dvd_mul_of_dvd_right h 2)
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp_ne2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with hp4 | hp4
  · exact (heckeCoeff_mod4_eq_one_pow hm_odd hp4 hpm k).symm
  · have hap0 : apEm m p = 0 := by
      rw [apEm_eq_twist m p hp_ne2 hpm, apE1_mod4_eq_three p hp4, mul_zero]
    rw [hap0, map_zero, zero_mul, sub_zero]
    rw [heckeCoeff_mod4_eq_three_pow hp4 hpm k]
    have hinv := invOfUnit_quadratic_coeff 0 (p : ℤ)
      (fun n => if Even n then (-(p : ℤ)) ^ (n / 2) else 0)
      (by simp) (by simp)
      (fun n => by
        by_cases hn : Even n
        · have hn2 : Even (n + 2) := hn.add (even_two)
          have hno : ¬ Even (n + 1) := by
            rcases hn with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
          simp only [if_pos hn2, if_neg hno, if_pos hn, mul_zero, sub_zero]
          rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]; ring
        · have hn2 : ¬ Even (n + 2) := fun h => hn (by rcases h with ⟨s, hs⟩; exact ⟨s - 1, by omega⟩)
          simp only [if_neg hn2, if_neg hn, zero_mul, mul_zero, sub_zero, add_zero]) k
    simpa only [map_zero, zero_mul, sub_zero] using hinv

private lemma EmCurve_LFunction_eq_heckeCoeff {m : ℕ} (hm : 1 ≤ m) (hm_odd : Odd m)
    (hm_sf : Squarefree m) :
    (EmCurve m).LFunction = heckeCoeff m := by
  classical
  let f : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ((EmCurve m).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v =>
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let ps : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    ((EmCurve m).baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hq_eq : ∀ v, q v = (Rat.HeightOneSpectrum.primesEquiv v).1 :=
    natCard_resField_adicCompletionIntegers
  have hps_const : ∀ v, (ps v).constantCoeff = 1 := by
    intro v
    dsimp only [ps, WeierstrassCurve.localPowerSeries]
    by_cases hbad : (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ 2 * m
    · have hf1 := localEulerFactor_EmCurve_bad hm_odd hm_sf v hbad
      have h1 := congrArg (fun g : ArithmeticFunction ℤ => g 1) hf1
      simp only [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_one,
        ArithmeticFunction.one_apply, ↓reduceIte] at h1
      exact h1
    · rw [localPolynomial_EmCurve_good v hbad]
      let p := (Rat.HeightOneSpectrum.primesEquiv v).1
      have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      have : NeZero p := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero⟩
      let P : Polynomial ℤ := 1 - Polynomial.C (apEm m p) * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2
      have hP0 : ((P : PowerSeries ℤ)).constantCoeff = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]
        simp [P, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      have hmul := PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (by rw [hP0]; rfl)
      have hc := congrArg PowerSeries.constantCoeff hmul
      rw [map_mul, hP0, one_mul, map_one] at hc
      exact hc
  have hf_mult : ∀ v, (f v).IsMultiplicative := by
    intro v
    change (ArithmeticFunction.ofPowerSeries (q v) (ps v)).IsMultiplicative
    refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v) ?_ (ps v) (hps_const v)
    rw [hq_eq v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow
  have hL_mult : (EmCurve m).LFunction.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_eulerProduct f hf_mult
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (EmCurve m).LFunction hL_mult (heckeCoeff m) (heckeCoeff_isMultiplicative m)]
  intro p k hp
  -- Establish Northcott q so we can use tendsTo_eulerProduct_ofPowerSeries
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    have hfin : Set.Finite {n : Nat.Primes | n.1 ≤ B} :=
      (Set.finite_le_nat B).preimage Subtype.val_injective.injOn
    have hsub : {v : HeightOneSpectrum (𝓞 ℚ) | q v ≤ B} =
        (Rat.HeightOneSpectrum.primesEquiv) ⁻¹' {n : Nat.Primes | n.1 ≤ B} := by
      ext v; simp [hq_eq v]
    rw [hsub]
    exact hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)
  let v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hv₀_p : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hv₀_q : q v₀ = p := by rw [hq_eq, hv₀_p]
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q ps hps_const (p ^ k)
  rw [Filter.eventually_atTop] at htend
  obtain ⟨s₀, hs₀⟩ := htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
  have hprod_eq : (∏ v ∈ s, f v) (p ^ k) = (EmCurve m).LFunction (p ^ k) :=
    hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hprod_eq]
  -- Evaluate finite product at p^k: all factors with v ≠ v₀ vanish on p^j for j ≥ 1
  have hother : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v₀ → ∀ j : ℕ,
      f v (p ^ j) = if j = 0 then 1 else 0 := by
    intro v hv j
    rcases j with _ | j
    · simp [(hf_mult v).1]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      change ArithmeticFunction.ofPowerSeries (q v) (ps v) (p ^ (j + 1)) = 0
      have hqv_prime : (q v).Prime := by rw [hq_eq]; exact (Rat.HeightOneSpectrum.primesEquiv v).2
      rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
      · rfl
      · rintro ⟨r, hr⟩
        have hqv_ne_p : q v ≠ p := by
          intro heq
          apply hv
          apply Rat.HeightOneSpectrum.primesEquiv.injective
          apply Subtype.ext
          rw [← hq_eq v, heq, ← hv₀_q, hq_eq v₀]
        have hr_ne0 : r ≠ 0 := by
          intro hr0; rw [hr0, pow_zero] at hr
          have : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
          omega
        have hdvd : q v ∣ p ^ (j + 1) := ⟨(q v) ^ (r - 1), by
          rw [← hr, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hr_ne0)]⟩
        have hqp : q v ∣ p := hqv_prime.dvd_of_dvd_pow hdvd
        exact hqv_ne_p ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqp)
  have hprod_eval : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), v₀ ∉ t → ∀ j : ℕ,
      (∏ v ∈ t, f v) (p ^ j) = if j = 0 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro j; simp only [Finset.prod_empty]
      rcases j with _ | j
      · simp
      · simp [ArithmeticFunction.one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)))]
    | insert a t ha ih =>
      intro j
      have hav₀ : a ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self a t)
      have hv₀t : v₀ ∉ t := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
      have hdiv : (p ^ j).divisorsAntidiagonal =
          (Finset.range (j + 1)).image (fun r => (p ^ r, p ^ (j - r))) := by
        ext ⟨d₁, d₂⟩
        rw [Nat.mem_divisorsAntidiagonal, Finset.mem_image]
        constructor
        · rintro ⟨hmul, hne⟩
          have hd1 : d₁ ∣ p ^ j := ⟨d₂, hmul.symm⟩
          obtain ⟨r, hrle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd1
          refine ⟨r, Finset.mem_range.mpr (by omega), Prod.ext rfl ?_⟩
          have hpos : 0 < p ^ r := pow_pos hp.pos r
          have h2 : p ^ r * d₂ = p ^ r * p ^ (j - r) := by
            rw [hmul, ← pow_add, Nat.add_sub_cancel' hrle]
          exact (Nat.eq_of_mul_eq_mul_left hpos h2).symm
        · rintro ⟨r, hr, hpair⟩
          rw [Finset.mem_range] at hr
          injection hpair with h1 h2
          subst h1; subst h2
          exact ⟨by rw [← pow_add, Nat.add_sub_cancel' (by omega)], pow_ne_zero j hp.ne_zero⟩
      rw [hdiv, Finset.sum_image]
      · simp_rw [hother a hav₀, ih hv₀t]
        rcases j with _ | j
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_range] at hr
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp [hr0]
      · intro r₁ _ r₂ _ heq
        have h1 : p ^ r₁ = p ^ r₂ := congrArg Prod.fst heq
        exact Nat.pow_right_injective hp.one_lt h1
  let t : Finset (HeightOneSpectrum (𝓞 ℚ)) := s.erase v₀
  have hs_eq : s = insert v₀ t := (Finset.insert_erase (Finset.mem_insert_self v₀ s₀)).symm
  have hv₀t : v₀ ∉ t := Finset.notMem_erase v₀ s
  rw [hs_eq, Finset.prod_insert hv₀t, ArithmeticFunction.mul_apply]
  have hdiv : (p ^ k).divisorsAntidiagonal =
      (Finset.range (k + 1)).image (fun r => (p ^ r, p ^ (k - r))) := by
    ext ⟨d₁, d₂⟩
    rw [Nat.mem_divisorsAntidiagonal, Finset.mem_image]
    constructor
    · rintro ⟨hmul, _⟩
      obtain ⟨r, hrle, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨d₂, hmul.symm⟩
      refine ⟨r, Finset.mem_range.mpr (by omega), Prod.ext rfl ?_⟩
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r)
        (by rw [hmul, ← pow_add, Nat.add_sub_cancel' hrle])).symm
    · rintro ⟨r, hr, hpair⟩
      rw [Finset.mem_range] at hr
      injection hpair with h1 h2; subst h1; subst h2
      exact ⟨by rw [← pow_add, Nat.add_sub_cancel' (by omega)], pow_ne_zero k hp.ne_zero⟩
  rw [hdiv, Finset.sum_image]
  · simp_rw [hprod_eval t hv₀t]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one]
      -- Match f v₀ (p ^ k) with heckeCoeff m (p ^ k)
      by_cases hbad : p ∣ 2 * m
      · have hbad' : (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ 2 * m := by
          rw [hv₀_p]; exact hbad
        have hf1 : f v₀ = 1 := localEulerFactor_EmCurve_bad hm_odd hm_sf v₀ hbad'
        rw [hf1]
        rcases hp.dvd_mul.mp hbad with hp2 | hpm
        · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          subst hp_eq2
          rw [heckeCoeff_two_pow]
          rcases k with _ | k
          · simp
          · simp [ArithmeticFunction.one_apply_ne (ne_of_gt (one_lt_pow₀ (by norm_num : 1 < 2) (Nat.succ_ne_zero k)))]
        · rw [heckeCoeff_dvd_m_pow hm hp hpm]
          rcases k with _ | k
          · simp
          · simp [ArithmeticFunction.one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)))]
      · have hgood' : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ 2 * m := by
          rw [hv₀_p]; exact hbad
        have h := localEulerFactor_EmCurve_good_pow hm_odd v₀ hgood' k
        rw [hv₀_p] at h
        exact h
    · intro r hr hne
      rw [Finset.mem_range] at hr
      have : k - r ≠ 0 := by omega
      simp [this]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · intro r₁ _ r₂ _ heq
    exact Nat.pow_right_injective hp.one_lt (congrArg Prod.fst heq)

end LocalReduction

/-! Part 4: Entire analytic continuation of L(E_m, s) via 2D theta Mellin transform -/

section AnalyticContinuation

open Filter Topology Asymptotics Real Set MeasureTheory Complex

/-- Embed a Gaussian integer into ℂ. -/
private def giToComplex (α : GaussianInt) : ℂ :=
  (α.re : ℂ) + Complex.I * (α.im : ℂ)

private lemma giToComplex_eq_toComplex (α : GaussianInt) :
    giToComplex α = GaussianInt.toComplex α := by
  cases α with | mk a b =>
  simp [giToComplex, GaussianInt.toComplex, mul_comm]

private lemma giToComplex_zero : giToComplex 0 = 0 := by
  simp [giToComplex]

private lemma giToComplex_mul_int (c : ℤ) (α : GaussianInt) :
    giToComplex ((c : GaussianInt) * α) = (c : ℂ) * giToComplex α := by
  cases α with | mk a b =>
  simp [giToComplex]
  ring

private lemma giToComplex_mul (α β : GaussianInt) :
    giToComplex (α * β) = giToComplex α * giToComplex β := by
  cases α with | mk a b =>
  cases β with | mk c d =>
  simp only [giToComplex, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination -(b : ℂ) * (d : ℂ) * Complex.I_sq

private lemma norm_giToComplex_sq (α : GaussianInt) :
    ‖giToComplex α‖ ^ 2 = (α.norm : ℝ) := by
  have h1 : ‖giToComplex α‖ ^ 2 = Complex.normSq (giToComplex α) := Complex.sq_norm (giToComplex α)
  rw [h1, giToComplex, Complex.normSq_apply]
  have hre : ((α.re : ℂ) + Complex.I * (α.im : ℂ)).re = (α.re : ℝ) := by simp
  have him : ((α.re : ℂ) + Complex.I * (α.im : ℂ)).im = (α.im : ℝ) := by simp
  rw [hre, him, norm_gaussianInt_eq]
  push_cast; ring

private lemma norm_giToComplex (α : GaussianInt) :
    ‖giToComplex α‖ = Real.sqrt (α.norm : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (giToComplex α)), norm_giToComplex_sq]

private lemma norm_giToComplex_psi_le (m : ℕ) (α : GaussianInt) :
    ‖giToComplex (psi m α)‖ ≤ ‖giToComplex α‖ := by
  by_cases hodd : Odd α.norm
  · unfold psi
    rw [if_pos hodd, giToComplex_mul_int, giToComplex_mul, norm_mul, norm_mul]
    have hj : ‖(jacobiSym α.norm m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases jacobiSym.trichotomy α.norm m with h | h | h <;> rw [h] <;> norm_num
    have hu : ‖giToComplex (primUnit α)‖ = 1 := by
      rw [norm_giToComplex]
      have hunit := primUnit_isUnit hodd
      rcases (isUnit_gaussianInt_iff (primUnit α)).mp hunit with h | h | h | h <;>
        rw [h] <;> simp [Zsqrtd.norm, gi]
    rw [hu, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  · unfold psi; rw [if_neg hodd, giToComplex_zero, norm_zero]
    exact norm_nonneg _

/-- 2D theta block kernel for residue class (r₁, r₂) mod 4m. -/
private noncomputable def blockKernel (m : ℕ) (r₁ r₂ : Fin (4 * m)) (t : ℝ) : ℂ :=
  let N : ℝ := (4 * m : ℕ)
  let a₁ : UnitAddCircle := (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle)
  let a₂ : UnitAddCircle := (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle)
  (N : ℂ) * (↑(HurwitzZeta.oddKernel a₁ (N ^ 2 * t) * HurwitzZeta.evenKernel a₂ (N ^ 2 * t)) +
    Complex.I * ↑(HurwitzZeta.evenKernel a₁ (N ^ 2 * t) * HurwitzZeta.oddKernel a₂ (N ^ 2 * t)))

/-- The full weight-2 CM theta kernel for E_m. -/
private noncomputable def thetaKernel (m : ℕ) (t : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
    giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t

private lemma isBigO_atTop_evenKernel_one (a : UnitAddCircle) :
    HurwitzZeta.evenKernel a =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨p, hp, hsub⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub a
  have hexp : (fun x : ℝ => rexp (-p * x)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, abs_one, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : (fun x => HurwitzZeta.evenKernel a x - (if a = 0 then (1 : ℝ) else 0)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := hsub.trans hexp
  have h2 : (fun _ : ℝ => if a = 0 then (1 : ℝ) else 0) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    split_ifs
    · exact isBigO_refl _ _
    · exact isBigO_zero _ _
  have h3 := h1.add h2
  refine h3.congr' (Eventually.of_forall fun x => by ring) (Eventually.of_forall fun _ => rfl)

private lemma isBigO_atTop_cosKernel_one (a : UnitAddCircle) :
    HurwitzZeta.cosKernel a =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨p, hp, hsub⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  have hexp : (fun x : ℝ => rexp (-p * x)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, abs_one, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : (fun x => HurwitzZeta.cosKernel a x - 1) =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
    hsub.trans hexp
  have h3 := h1.add (isBigO_refl (fun _ : ℝ => (1 : ℝ)) atTop)
  refine h3.congr' (Eventually.of_forall fun x => by ring) (Eventually.of_forall fun _ => rfl)

private lemma isBigO_atTop_odd_mul_even (a₁ a₂ : UnitAddCircle) (α : ℝ) :
    (fun x => HurwitzZeta.oddKernel a₁ x * HurwitzZeta.evenKernel a₂ x) =O[atTop]
      (fun x : ℝ => x ^ (-α)) := by
  obtain ⟨p, hp, hodd⟩ := HurwitzZeta.isBigO_atTop_oddKernel a₁
  have heven := isBigO_atTop_evenKernel_one a₂
  have hprod : (fun x => HurwitzZeta.oddKernel a₁ x * HurwitzZeta.evenKernel a₂ x) =O[atTop]
      (fun x => rexp (-p * x)) := by
    simpa only [mul_one] using hodd.mul heven
  exact hprod.trans (isLittleO_exp_neg_mul_rpow_atTop hp (-α)).isBigO

private lemma isBigO_nhdsGT_odd_mul_even (a₁ a₂ : UnitAddCircle) (β : ℝ) :
    (fun x => HurwitzZeta.oddKernel a₁ x * HurwitzZeta.evenKernel a₂ x) =O[𝓝[>] 0]
      (fun x : ℝ => x ^ (-β)) := by
  obtain ⟨p, hp, hsin⟩ := HurwitzZeta.isBigO_atTop_sinKernel a₁
  have hcos := isBigO_atTop_cosKernel_one a₂
  have hprod : (fun u => HurwitzZeta.sinKernel a₁ u * HurwitzZeta.cosKernel a₂ u) =O[atTop]
      (fun u : ℝ => u ^ (β - 2)) := by
    have h1 : (fun u => HurwitzZeta.sinKernel a₁ u * HurwitzZeta.cosKernel a₂ u) =O[atTop]
        (fun u => rexp (-p * u)) := by simpa only [mul_one] using hsin.mul hcos
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hp (β - 2)).isBigO
  have htend : Tendsto (fun x : ℝ => 1 / x) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hcomp := hprod.comp_tendsto htend
  have hmul := (isBigO_refl (fun x : ℝ => 1 / x ^ (2 : ℝ)) (𝓝[>] 0)).mul hcomp
  refine hmul.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [HurwitzZeta.oddKernel_functional_equation a₁ x,
      HurwitzZeta.evenKernel_functional_equation a₂ x]
    have hpow : x ^ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (2 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [mul_mul_mul_comm, one_div_mul_one_div, hpow]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    simp only [one_div]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    congr 1; ring

private lemma continuousOn_blockKernel {m : ℕ} (hm : 1 ≤ m) (r₁ r₂ : Fin (4 * m)) :
    ContinuousOn (blockKernel m r₁ r₂) (Ioi 0) := by
  let N : ℝ := (4 * m : ℕ)
  have hN : 0 < N := by positivity
  have hscale : MapsTo (fun t : ℝ => N ^ 2 * t) (Ioi 0) (Ioi 0) := fun t ht => by
    simp only [mem_Ioi] at ht ⊢; positivity
  have hc_scale : ContinuousOn (fun t : ℝ => N ^ 2 * t) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  unfold blockKernel
  dsimp only
  refine continuousOn_const.mul (ContinuousOn.add ?_ (continuousOn_const.mul ?_))
  · exact continuous_ofReal.comp_continuousOn
      (((HurwitzZeta.continuousOn_oddKernel _).comp hc_scale hscale).mul
        ((HurwitzZeta.continuousOn_evenKernel _).comp hc_scale hscale))
  · exact continuous_ofReal.comp_continuousOn
      (((HurwitzZeta.continuousOn_evenKernel _).comp hc_scale hscale).mul
        ((HurwitzZeta.continuousOn_oddKernel _).comp hc_scale hscale))

private lemma isBigO_atTop_blockKernel {m : ℕ} (hm : 1 ≤ m) (r₁ r₂ : Fin (4 * m)) (α : ℝ) :
    blockKernel m r₁ r₂ =O[atTop] (fun t : ℝ => t ^ (-α)) := by
  let N : ℝ := (4 * m : ℕ)
  have hN : 0 < N := by positivity
  have hN2 : 0 < N ^ 2 := by positivity
  have htend : Tendsto (fun t : ℝ => N ^ 2 * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hN2 tendsto_id
  have hscale_rpow : (fun t : ℝ => (N ^ 2 * t) ^ (-α)) =O[atTop] (fun t : ℝ => t ^ (-α)) := by
    refine IsBigO.of_bound ((N ^ 2) ^ (-α)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.mul_rpow hN2.le ht.le, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hN2.le _), Real.norm_eq_abs]
  have hterm1 : (fun t : ℝ => (↑(HurwitzZeta.oddKernel (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t) *
      HurwitzZeta.evenKernel (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t)) : ℂ)) =O[atTop]
      (fun t : ℝ => t ^ (-α)) := by
    have h0 := (isBigO_atTop_odd_mul_even (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle)
      (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) α).comp_tendsto htend |>.trans hscale_rpow
    rw [← isBigO_norm_left] at h0 ⊢
    simpa only [Function.comp_apply, Complex.norm_real] using h0
  have hterm2 : (fun t : ℝ => (↑(HurwitzZeta.evenKernel (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t) *
      HurwitzZeta.oddKernel (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t)) : ℂ)) =O[atTop]
      (fun t : ℝ => t ^ (-α)) := by
    have h0 := (isBigO_atTop_odd_mul_even (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle)
      (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) α).comp_tendsto htend |>.trans hscale_rpow
    rw [← isBigO_norm_left] at h0 ⊢
    simpa only [Function.comp_apply, Complex.norm_real, mul_comm] using h0
  exact (hterm1.add (hterm2.const_mul_left Complex.I)).const_mul_left (N : ℂ)

private lemma isBigO_nhdsGT_blockKernel {m : ℕ} (hm : 1 ≤ m) (r₁ r₂ : Fin (4 * m)) (β : ℝ) :
    blockKernel m r₁ r₂ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-β)) := by
  let N : ℝ := (4 * m : ℕ)
  have hN : 0 < N := by positivity
  have hN2 : 0 < N ^ 2 := by positivity
  have htend : Tendsto (fun t : ℝ => N ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℝ => N ^ 2 * t) (𝓝 0) (𝓝 (N ^ 2 * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hN2 ht
  have hscale_rpow : (fun t : ℝ => (N ^ 2 * t) ^ (-β)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-β)) := by
    refine IsBigO.of_bound ((N ^ 2) ^ (-β)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.mul_rpow hN2.le ht.le, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hN2.le _), Real.norm_eq_abs]
  have hterm1 : (fun t : ℝ => (↑(HurwitzZeta.oddKernel (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t) *
      HurwitzZeta.evenKernel (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t)) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-β)) := by
    have h0 := (isBigO_nhdsGT_odd_mul_even (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle)
      (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) β).comp_tendsto htend |>.trans hscale_rpow
    rw [← isBigO_norm_left] at h0 ⊢
    simpa only [Function.comp_apply, Complex.norm_real] using h0
  have hterm2 : (fun t : ℝ => (↑(HurwitzZeta.evenKernel (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t) *
      HurwitzZeta.oddKernel (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle) (N ^ 2 * t)) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-β)) := by
    have h0 := (isBigO_nhdsGT_odd_mul_even (((r₂.1 : ℝ) / N : ℝ) : UnitAddCircle)
      (((r₁.1 : ℝ) / N : ℝ) : UnitAddCircle) β).comp_tendsto htend |>.trans hscale_rpow
    rw [← isBigO_norm_left] at h0 ⊢
    simpa only [Function.comp_apply, Complex.norm_real, mul_comm] using h0
  exact (hterm1.add (hterm2.const_mul_left Complex.I)).const_mul_left (N : ℂ)

private lemma differentiable_mellin_thetaKernel {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (mellin (thetaKernel m)) := by
  have hcont : ContinuousOn (thetaKernel m) (Ioi 0) := by
    unfold thetaKernel
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun r₁ _ =>
      continuousOn_finsetSum _ fun r₂ _ => continuousOn_const.mul (continuousOn_blockKernel hm r₁ r₂))
  have hloc : LocallyIntegrableOn (thetaKernel m) (Ioi 0) :=
    hcont.locallyIntegrableOn measurableSet_Ioi
  have htop : ∀ α : ℝ, thetaKernel m =O[atTop] (fun t : ℝ => t ^ (-α)) := fun α => by
    unfold thetaKernel
    have hsum : (∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        fun t : ℝ => giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =O[atTop]
        (fun t : ℝ => t ^ (-α)) :=
      IsBigO.sum fun r₁ _ => IsBigO.sum fun r₂ _ =>
        (isBigO_atTop_blockKernel hm r₁ r₂ α).const_mul_left _
    have heq : (fun t : ℝ => ∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =
        (∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
          fun t : ℝ => giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) := by
      ext t; simp only [Finset.sum_apply]
    have hsum' : (fun t : ℝ => ∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =O[atTop]
        (fun t : ℝ => t ^ (-α)) := heq ▸ hsum
    exact hsum'.const_mul_left (1 / 4 : ℂ)
  have hbot : ∀ β : ℝ, thetaKernel m =O[𝓝[>] 0] (fun t : ℝ => t ^ (-β)) := fun β => by
    unfold thetaKernel
    have hsum : (∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        fun t : ℝ => giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =O[𝓝[>] 0]
        (fun t : ℝ => t ^ (-β)) :=
      IsBigO.sum fun r₁ _ => IsBigO.sum fun r₂ _ =>
        (isBigO_nhdsGT_blockKernel hm r₁ r₂ β).const_mul_left _
    have heq : (fun t : ℝ => ∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =
        (∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
          fun t : ℝ => giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) := by
      ext t; simp only [Finset.sum_apply]
    have hsum' : (fun t : ℝ => ∑ r₁ : Fin (4 * m), ∑ r₂ : Fin (4 * m),
        giToComplex (etaChar m r₁.1 r₂.1) * blockKernel m r₁ r₂ t) =O[𝓝[>] 0]
        (fun t : ℝ => t ^ (-β)) := heq ▸ hsum
    exact hsum'.const_mul_left (1 / 4 : ℂ)
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (lt_add_one s.re)
    (hbot (s.re - 1)) (sub_one_lt s.re)

private lemma hasSum_blockKernel {m : ℕ} (hm : 1 ≤ m) (r₁ r₂ : Fin (4 * m)) {t : ℝ} (ht : 0 < t) :
    HasSum
      (fun k : ℤ × ℤ =>
        (((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℂ) + Complex.I * ((((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℂ))) *
          ↑(rexp (-Real.pi * ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) ^ 2 +
            ((4 * m : ℤ) * k.2 + r₂.1 : ℤ) ^ 2 : ℤ) : ℝ) * t))))
      (blockKernel m r₁ r₂ t) := by
  let N : ℝ := (4 * m : ℕ)
  have hN : 0 < N := by positivity
  have hNne : N ≠ 0 := ne_of_gt hN
  have hN2t : 0 < N ^ 2 * t := by positivity
  let a₁ : ℝ := (r₁.1 : ℝ) / N
  let a₂ : ℝ := (r₂.1 : ℝ) / N
  have hodd1 := HurwitzZeta.hasSum_int_oddKernel a₁ hN2t
  have heven2 := HurwitzZeta.hasSum_int_evenKernel a₂ hN2t
  have heven1 := HurwitzZeta.hasSum_int_evenKernel a₁ hN2t
  have hodd2 := HurwitzZeta.hasSum_int_oddKernel a₂ hN2t
  have hprod1 : HasSum
      (fun k : ℤ × ℤ =>
        ((k.1 : ℝ) + a₁) * rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t)) *
        rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t)))
      (HurwitzZeta.oddKernel a₁ (N ^ 2 * t) * HurwitzZeta.evenKernel a₂ (N ^ 2 * t)) := by
    refine hodd1.mul heven2 ?_
    refine Summable.of_norm ?_
    have hn1 := hodd1.summable.norm
    have hn2 := heven2.summable.norm
    simpa only [norm_mul] using hn1.mul_of_nonneg hn2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod2 : HasSum
      (fun k : ℤ × ℤ =>
        rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t)) *
        (((k.2 : ℝ) + a₂) * rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t))))
      (HurwitzZeta.evenKernel a₁ (N ^ 2 * t) * HurwitzZeta.oddKernel a₂ (N ^ 2 * t)) := by
    refine heven1.mul hodd2 ?_
    refine Summable.of_norm ?_
    have hn1 := heven1.summable.norm
    have hn2 := hodd2.summable.norm
    simpa only [norm_mul] using hn1.mul_of_nonneg hn2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcomb := ((hasSum_ofReal.mpr hprod1).add ((hasSum_ofReal.mpr hprod2).mul_left Complex.I)).mul_left (N : ℂ)
  refine hcomb.congr_fun fun k => ?_
  have hscale1 : N * ((k.1 : ℝ) + a₁) = (((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℝ) := by
    dsimp only [a₁, N]; field_simp [hNne]; push_cast; ring
  have hscale2 : N * ((k.2 : ℝ) + a₂) = (((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℝ) := by
    dsimp only [a₂, N]; field_simp [hNne]; push_cast; ring
  have hexp_eq : rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t)) *
      rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t)) =
      rexp (-Real.pi * ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) ^ 2 +
        ((4 * m : ℤ) * k.2 + r₂.1 : ℤ) ^ 2 : ℤ) : ℝ) * t) := by
    rw [← Real.exp_add]
    congr 1
    have hsq1 : ((k.1 : ℝ) + a₁) ^ 2 * N ^ 2 = ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℝ)) ^ 2 := by
      rw [← hscale1]; ring
    have hsq2 : ((k.2 : ℝ) + a₂) ^ 2 * N ^ 2 = ((((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℝ)) ^ 2 := by
      rw [← hscale2]; ring
    push_cast at hsq1 hsq2 ⊢
    linear_combination (-Real.pi * t) * hsq1 + (-Real.pi * t) * hsq2
  have hscale1_c : (N : ℂ) * (((k.1 : ℝ) + a₁ : ℝ) : ℂ) = (((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℂ) := by
    exact_mod_cast hscale1
  have hscale2_c : (N : ℂ) * (((k.2 : ℝ) + a₂ : ℝ) : ℂ) = (((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℂ) := by
    exact_mod_cast hscale2
  have hexp_c : (↑(rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t))) : ℂ) *
      ↑(rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t))) =
      ↑(rexp (-Real.pi * ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) ^ 2 +
        ((4 * m : ℤ) * k.2 + r₂.1 : ℤ) ^ 2 : ℤ) : ℝ) * t)) := by
    exact_mod_cast hexp_eq
  symm
  simp only [ofReal_mul]
  calc (N : ℂ) *
        ((((k.1 : ℝ) + a₁ : ℝ) : ℂ) * ↑(rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t))) *
            ↑(rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t))) +
          Complex.I * (↑(rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t))) *
            ((((k.2 : ℝ) + a₂ : ℝ) : ℂ) * ↑(rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t))))))
      = ((N : ℂ) * (((k.1 : ℝ) + a₁ : ℝ) : ℂ) + Complex.I * ((N : ℂ) * (((k.2 : ℝ) + a₂ : ℝ) : ℂ))) *
        (↑(rexp (-Real.pi * ((k.1 : ℝ) + a₁) ^ 2 * (N ^ 2 * t))) *
          ↑(rexp (-Real.pi * ((k.2 : ℝ) + a₂) ^ 2 * (N ^ 2 * t)))) := by ring
    _ = ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℂ) + Complex.I * (((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℂ)) *
        ↑(rexp (-Real.pi * ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) ^ 2 +
          ((4 * m : ℤ) * k.2 + r₂.1 : ℤ) ^ 2 : ℤ) : ℝ) * t)) := by
        rw [hscale1_c, hscale2_c, hexp_c]

private lemma hasSum_prod_of_fintype_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι × κ → ℂ} {S : ι → ℂ} (h : ∀ i, HasSum (fun k => g (i, k)) (S i)) :
    HasSum g (∑ i : ι, S i) := by
  have h1 : ∀ i : ι, HasSum (fun p : ι × κ => if p.1 = i then g p else 0) (S i) := by
    intro i
    have hinj : Function.Injective (Prod.mk i : κ → ι × κ) := fun _ _ heq => (Prod.mk.inj heq).2
    refine (hinj.hasSum_iff ?_).mp ?_
    · rintro ⟨j, k⟩ hj
      simp only [Set.mem_range, not_exists, Prod.mk.injEq, not_and] at hj
      have hji : j ≠ i := fun heq => hj k heq.symm rfl
      simp [hji]
    · convert h i using 1; ext k; simp
  have hsum := hasSum_sum (s := (Finset.univ : Finset ι)) (fun i _ => h1 i)
  refine hsum.congr_fun fun p => ?_
  simp

private lemma hasSum_thetaKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasSum (fun α : GaussianInt => (giToComplex (psi m α) / 4) * ↑(rexp (-Real.pi * (α.norm : ℝ) * t)))
      (thetaKernel m t) := by
  have hNpos : (0 : ℤ) < (4 * m : ℤ) := by omega
  let eDiv : (Fin (4 * m) × Fin (4 * m)) × (ℤ × ℤ) ≃ GaussianInt :=
    { toFun := fun ⟨⟨r₁, r₂⟩, ⟨k₁, k₂⟩⟩ => ⟨(4 * m : ℤ) * k₁ + r₁.1, (4 * m : ℤ) * k₂ + r₂.1⟩
      invFun := fun α =>
        (⟨⟨(α.re % (4 * m : ℤ)).toNat, by
            have h1 := Int.emod_nonneg α.re (ne_of_gt hNpos)
            have h2 := Int.emod_lt_of_pos α.re hNpos
            omega⟩,
          ⟨(α.im % (4 * m : ℤ)).toNat, by
            have h1 := Int.emod_nonneg α.im (ne_of_gt hNpos)
            have h2 := Int.emod_lt_of_pos α.im hNpos
            omega⟩⟩,
         ⟨α.re / (4 * m : ℤ), α.im / (4 * m : ℤ)⟩)
      left_inv := by
        rintro ⟨⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩, ⟨k₁, k₂⟩⟩
        have h1 : ((4 * m : ℤ) * k₁ + r₁) % (4 * m : ℤ) = r₁ := by
          rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have h2 : ((4 * m : ℤ) * k₂ + r₂) % (4 * m : ℤ) = r₂ := by
          rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have hd1 : ((4 * m : ℤ) * k₁ + r₁) / (4 * m : ℤ) = k₁ := by
          rw [Int.mul_add_ediv_left _ _ (ne_of_gt hNpos),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        have hd2 : ((4 * m : ℤ) * k₂ + r₂) / (4 * m : ℤ) = k₂ := by
          rw [Int.mul_add_ediv_left _ _ (ne_of_gt hNpos),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        apply Prod.ext
        · apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
        · apply Prod.ext <;> dsimp only <;> omega
      right_inv := by
        intro α
        have h1 := Int.emod_nonneg α.re (ne_of_gt hNpos)
        have h2 := Int.emod_nonneg α.im (ne_of_gt hNpos)
        have hd1 := Int.emod_add_mul_ediv α.re (4 * m : ℤ)
        have hd2 := Int.emod_add_mul_ediv α.im (4 * m : ℤ)
        ext <;> dsimp only <;> omega }
  let g_term : GaussianInt → ℂ := fun α =>
    (giToComplex (psi m α) / 4) * ↑(rexp (-Real.pi * (α.norm : ℝ) * t))
  refine (eDiv.hasSum_iff (f := g_term)).mp ?_
  have hfiber : ∀ r : Fin (4 * m) × Fin (4 * m),
      HasSum (fun k : ℤ × ℤ => g_term (eDiv (r, k)))
        ((1 / 4 : ℂ) * (giToComplex (etaChar m r.1.1 r.2.1) * blockKernel m r.1 r.2 t)) := by
    rintro ⟨r₁, r₂⟩
    have hb := ((hasSum_blockKernel hm r₁ r₂ ht).mul_left (giToComplex (etaChar m r₁.1 r₂.1))).mul_left (1 / 4 : ℂ)
    refine hb.congr_fun fun k => ?_
    let α : GaussianInt := eDiv ((r₁, r₂), k)
    have hre : α.re = (4 * m : ℤ) * k.1 + r₁.1 := rfl
    have him : α.im = (4 * m : ℤ) * k.2 + r₂.1 := rfl
    have hmod1 : α.re % (4 * m : ℤ) = r₁.1 := by
      rw [hre, mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hmod2 : α.im % (4 * m : ℤ) = r₂.1 := by
      rw [him, mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hpsi : psi m α = etaChar m r₁.1 r₂.1 * α := by
      have h := psi_eq_etaChar_mul hm α
      rw [hmod1, hmod2] at h
      exact h
    have hgi : giToComplex (psi m α) = giToComplex (etaChar m r₁.1 r₂.1) *
        ((((4 * m : ℤ) * k.1 + r₁.1 : ℤ) : ℂ) + Complex.I * ((((4 * m : ℤ) * k.2 + r₂.1 : ℤ) : ℂ))) := by
      rw [hpsi, giToComplex_mul]
      rfl
    have hnorm : α.norm = ((4 * m : ℤ) * k.1 + r₁.1) ^ 2 + ((4 * m : ℤ) * k.2 + r₂.1) ^ 2 := by
      rw [norm_gaussianInt_eq, hre, him]
    dsimp only [g_term]
    change (giToComplex (psi m α) / 4) * ↑(rexp (-Real.pi * (α.norm : ℝ) * t)) = _
    rw [hgi, hnorm]; ring
  have hall := hasSum_prod_of_fintype_left (g := fun p => g_term (eDiv p)) hfiber
  have hsum_eq : ∑ r : Fin (4 * m) × Fin (4 * m),
      (1 / 4 : ℂ) * (giToComplex (etaChar m r.1.1 r.2.1) * blockKernel m r.1 r.2 t) = thetaKernel m t := by
    unfold thetaKernel
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
  rw [hsum_eq] at hall
  exact hall

private lemma summable_gaussianInt_psi_div_rpow {m : ℕ} {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun α : GaussianInt => ‖giToComplex (psi m α) / 4‖ / (α.norm : ℝ) ^ s.re) := by
  let σ : ℝ := s.re - 1 / 2
  have hσ : 1 < σ := by dsimp only [σ]; linarith
  let g : ℤ → ℝ := fun k => ((max 1 k.natAbs : ℕ) : ℝ) ^ (-σ)
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg_summ : Summable g := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hσ
    have hpos : Summable (fun n : ℕ => g (n : ℤ)) := by
      refine Summable.of_nonneg_of_le (fun n => hg_nonneg n) (fun n => ?_) (hnat.add (summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        simp only [Finset.mem_singleton] at hn; simp [hn]) : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0)))
      rcases n with _ | n
      · simp only [g, Int.natAbs_zero, Nat.max_eq_left (by omega : 0 ≤ 1), Nat.cast_one,
          Real.one_rpow, Nat.cast_zero, ↓reduceIte]
        have : (0 : ℝ) ≤ ((0 : ℝ) ^ σ)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg le_rfl _)
        linarith
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, g, Int.natAbs_natCast,
          Nat.max_eq_right (Nat.succ_pos n)]
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have hneg : Summable (fun n : ℕ => g (-(n : ℤ))) := by
      convert hpos using 1; ext n; simp [g]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩
  let eGI : GaussianInt ≃ ℤ × ℤ :=
    { toFun := fun α => (α.re, α.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hprod : Summable (fun α : GaussianInt => g α.re * g α.im) :=
    (eGI.summable_iff (f := fun p : ℤ × ℤ => g p.1 * g p.2)).mpr
      (hg_summ.mul_of_nonneg hg_summ hg_nonneg hg_nonneg)
  refine Summable.of_nonneg_of_le (fun α => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by exact_mod_cast GaussianInt.norm_nonneg α) _))
    (fun α => ?_) hprod
  by_cases hα : α = 0
  · subst hα; simp only [psi, show ¬ Odd (0 : GaussianInt).norm by simp [Zsqrtd.norm], ↓reduceIte,
      giToComplex_zero, zero_div, norm_zero, zero_div]
    exact mul_nonneg (hg_nonneg _) (hg_nonneg _)
  · have hn_pos : (0 : ℝ) < (α.norm : ℝ) := by
      exact_mod_cast GaussianInt.norm_pos.mpr hα
    have hnorm_le : ‖giToComplex (psi m α) / 4‖ ≤ (α.norm : ℝ) ^ (1 / 2 : ℝ) := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖giToComplex (psi m α)‖ / 4 ≤ ‖giToComplex (psi m α)‖ := by
        have := norm_nonneg (giToComplex (psi m α)); linarith
      calc ‖giToComplex (psi m α)‖ / 4 ≤ ‖giToComplex (psi m α)‖ := h1
        _ ≤ ‖giToComplex α‖ := norm_giToComplex_psi_le m α
        _ = Real.sqrt (α.norm : ℝ) := norm_giToComplex α
        _ = (α.norm : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hdiv_le : ‖giToComplex (psi m α) / 4‖ / (α.norm : ℝ) ^ s.re ≤ (α.norm : ℝ) ^ (-σ) := by
      calc ‖giToComplex (psi m α) / 4‖ / (α.norm : ℝ) ^ s.re
          ≤ (α.norm : ℝ) ^ (1 / 2 : ℝ) / (α.norm : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right hnorm_le (Real.rpow_nonneg hn_pos.le _)
        _ = (α.norm : ℝ) ^ (1 / 2 - s.re) := (Real.rpow_sub hn_pos _ _).symm
        _ = (α.norm : ℝ) ^ (-σ) := by congr 1; dsimp only [σ]; ring
    have hamgm : ((max 1 α.re.natAbs : ℕ) : ℝ) * ((max 1 α.im.natAbs : ℕ) : ℝ) ≤ (α.norm : ℝ) := by
      rw [norm_gaussianInt_eq]
      have hnat_ineq : max 1 α.re.natAbs * max 1 α.im.natAbs ≤ α.re.natAbs ^ 2 + α.im.natAbs ^ 2 := by
        by_cases hre0 : α.re.natAbs = 0
        · have him_pos : 1 ≤ α.im.natAbs := by
            by_contra hlt
            have him0 : α.im.natAbs = 0 := by omega
            apply hα; ext <;> simp [Int.natAbs_eq_zero.mp hre0, Int.natAbs_eq_zero.mp him0]
          rw [hre0, Nat.max_eq_left (by omega), Nat.max_eq_right him_pos, one_mul, zero_pow two_ne_zero, zero_add]
          nlinarith
        · by_cases him0 : α.im.natAbs = 0
          · have hre_pos : 1 ≤ α.re.natAbs := by omega
            rw [him0, Nat.max_eq_right hre_pos, Nat.max_eq_left (by omega), mul_one, zero_pow two_ne_zero, add_zero]
            nlinarith
          · have hre_pos : 1 ≤ α.re.natAbs := by omega
            have him_pos : 1 ≤ α.im.natAbs := by omega
            rw [Nat.max_eq_right hre_pos, Nat.max_eq_right him_pos]
            zify; nlinarith [sq_nonneg ((α.re.natAbs : ℤ) - (α.im.natAbs : ℤ))]
      have hcast : ((α.re.natAbs ^ 2 + α.im.natAbs ^ 2 : ℕ) : ℤ) = α.re ^ 2 + α.im ^ 2 := by
        push_cast; simp
      have hZ : ((max 1 α.re.natAbs * max 1 α.im.natAbs : ℕ) : ℤ) ≤ α.re ^ 2 + α.im ^ 2 := by
        rw [← hcast]; exact_mod_cast hnat_ineq
      have hR : (((max 1 α.re.natAbs * max 1 α.im.natAbs : ℕ) : ℤ) : ℝ) ≤ ((α.re ^ 2 + α.im ^ 2 : ℤ) : ℝ) :=
        Int.cast_le.mpr hZ
      simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul] using hR
    have hprod_pos : (0 : ℝ) < ((max 1 α.re.natAbs : ℕ) : ℝ) * ((max 1 α.im.natAbs : ℕ) : ℝ) := by
      positivity
    calc ‖giToComplex (psi m α) / 4‖ / (α.norm : ℝ) ^ s.re
        ≤ (α.norm : ℝ) ^ (-σ) := hdiv_le
      _ ≤ (((max 1 α.re.natAbs : ℕ) : ℝ) * ((max 1 α.im.natAbs : ℕ) : ℝ)) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos hamgm (by linarith)
      _ = g α.re * g α.im := Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Main theorem: Hecke-Deuring entire continuation of L(E_m, s) for odd squarefree m ≥ 1. -/
private theorem entire_continuation_Em {m : ℕ} (hm : 1 ≤ m) (hm_odd : Odd m) (hm_sf : Squarefree m) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = (EmCurve m).LSeries s := by
  let L : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * mellin (thetaKernel m) s
  refine ⟨L, ?_, ?_⟩
  · have hpi : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ) ^ s) :=
      Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact (hpi.mul Complex.differentiable_one_div_Gamma).mul (differentiable_mellin_thetaKernel hm)
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have : Countable GaussianInt :=
      Function.Injective.countable (f := fun α : GaussianInt => (α.re, α.im))
        (fun a b h => by cases a; cases b; simp only [Prod.mk.injEq] at h; rw [h.1, h.2])
    have hmellin := hasSum_mellin_pi_mul
      (a := fun α : GaussianInt => giToComplex (psi m α) / 4)
      (q := fun α : GaussianInt => (α.norm : ℝ))
      (F := thetaKernel m) (s := s)
      (fun α => by
        by_cases h0 : α = 0
        · left; subst h0; simp [psi, Zsqrtd.norm, giToComplex]
        · right; exact_mod_cast GaussianInt.norm_pos.mpr h0)
      hs0
      (fun t ht => hasSum_thetaKernel hm ht)
      (summable_gaussianInt_psi_div_rpow hs)
    have hL_hasSum : HasSum
        (fun α : GaussianInt => (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s) (L s) := by
      have h1 := hmellin.mul_left ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹)
      have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpi_cancel : (Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ hpi_ne, add_neg_cancel, Complex.cpow_zero]
      refine h1.congr_fun fun α => ?_
      symm
      calc (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
            ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (giToComplex (psi m α) / 4) / ((α.norm : ℝ) : ℂ) ^ s)
          = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s)) * ((Complex.Gamma s)⁻¹ * Complex.Gamma s) *
              (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s := by push_cast; ring
        _ = (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s := by
            rw [hpi_cancel, inv_mul_cancel₀ hGamma_ne, one_mul, one_mul]
    -- Group sum by fiber n = α.norm.natAbs
    let eFib : (Σ n : ℕ, {α : GaussianInt // α.norm.natAbs = n}) ≃ GaussianInt :=
      { toFun := fun ⟨_, α⟩ => α.1
        invFun := fun α => ⟨α.norm.natAbs, ⟨α, rfl⟩⟩
        left_inv := fun ⟨n, ⟨α, hα⟩⟩ => by subst hα; rfl
        right_inv := fun _ => rfl }
    have hsig : HasSum (fun p : Σ n : ℕ, {α : GaussianInt // α.norm.natAbs = n} =>
        (giToComplex (psi m p.2.1) / 4) / (p.2.1.norm : ℂ) ^ s) (L s) :=
      eFib.hasSum_iff.mpr hL_hasSum
    have hfiber : ∀ n : ℕ, HasSum
        (fun x : {α : GaussianInt // α.norm.natAbs = n} =>
          (giToComplex (psi m x.1) / 4) / (x.1.norm : ℂ) ^ s)
        (LSeries.term ((↑) ∘ heckeCoeff m) s n) := by
      intro n
      let eN : {α : GaussianInt // α.norm.natAbs = n} ≃ {α : GaussianInt // α ∈ normFinset n} :=
        Equiv.subtypeEquivRight fun α => by
          rw [mem_normFinset]
          have hnn := GaussianInt.norm_nonneg α
          constructor
          · intro h; zify at h; rw [abs_of_nonneg hnn] at h; exact h
          · intro h; rw [h]; simp
      refine (eN.hasSum_iff (f := fun x : {α : GaussianInt // α ∈ normFinset n} =>
        (giToComplex (psi m x.1) / 4) / (x.1.norm : ℂ) ^ s)).mpr ?_
      have hfin : HasSum (fun x : {α : GaussianInt // α ∈ normFinset n} =>
          (giToComplex (psi m x.1) / 4) / (x.1.norm : ℂ) ^ s)
          (∑ α ∈ normFinset n, (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s) := by
        convert hasSum_fintype _ using 1
        rw [Finset.univ_eq_attach, Finset.sum_attach (normFinset n)
          (fun α => (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s)]
      convert hfin using 1
      rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero]
        refine (Finset.sum_eq_zero fun α hα => ?_).symm
        have h0 : α = 0 := by
          have := mem_normFinset.mp hα
          exact GaussianInt.norm_eq_zero.mp (by simpa using this)
        subst h0; simp [psi, Zsqrtd.norm, giToComplex]
      · rw [LSeries.term_of_ne_zero hn, Function.comp_apply]
        have hsum_n : ∑ α ∈ normFinset n, (giToComplex (psi m α) / 4) / (α.norm : ℂ) ^ s =
            (∑ α ∈ normFinset n, giToComplex (psi m α)) / 4 / (n : ℂ) ^ s := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [mem_normFinset.mp hα]; push_cast; rfl
        rw [hsum_n]
        have h4 := four_mul_heckeCoeff_eq_sum_complex m n
        have h4' : ∑ α ∈ normFinset n, giToComplex (psi m α) = 4 * (heckeCoeff m n : ℂ) := by
          simp_rw [giToComplex_eq_toComplex]
          exact h4.symm
        rw [h4']
        have h4ne : (4 : ℂ) ≠ 0 := by norm_num
        field_simp [h4ne]
    have hLSeries_hasSum : HasSum (LSeries.term ((↑) ∘ heckeCoeff m) s) (L s) :=
      hsig.sigma hfiber
    change L s = LSeries ((↑) ∘ (EmCurve m).LFunction) s
    rw [EmCurve_LFunction_eq_heckeCoeff hm hm_odd hm_sf, LSeries]
    exact hLSeries_hasSum.tsum_eq.symm

end AnalyticContinuation

end OMA.P_oeis_a072069_R1_H1

theorem OMA.solution : OMA.R_oeis_a072069_R1.H1 := by
  intro m hm hm_odd hm_sf
  exact OMA.P_oeis_a072069_R1_H1.entire_continuation_Em hm hm_odd hm_sf
