import OMAReductions.R_Mersenne_new_mersenne_conjecture_R4
import Mathlib

/-
# Gauss Cubic and Biquadratic Reciprocity Cunningham Factor Theorem

Proves `OMA.R_Mersenne_new_mersenne_conjecture_R4.H2`:
for every prime `p ≥ 11` with `p % 48 ∉ {13, 17, 19, 31}` and `¬ (2 * p + 1).Prime`:
1. Euler-Gauss Cubic Reciprocity for 2 (`q = 6 * p + 1 = x^2 + 27 * y^2` prime):
   using a self-contained cubic Jacobi sum `J = ∑ a, χ(a) χ(1 - a)` in `ℤ[ω]` (represented as
   `ℤ × ℤ`), proves `norm J = q`, `J ≡ χ(2) (mod 2)` via `a ↦ 1 - a`, `3 ∣ J.2` via the
   3-cycle `a ↦ (1 - a)⁻¹`, and uniqueness of `4q = u^2 + 3v^2` with `3 ∣ v`, concluding
   `(2 : ZMod q) ^ (2 * p) = 1`.
2. Gauss Biquadratic Reciprocity for 2 (`q = 8 * p + 1 = a^2 + 64 * c^2` prime):
   using `s = -a / b` (`b = 8c`, `s^2 = -1`), the identity `2 = (-s) * (1 + s)^2` in `ZMod q`,
   and quadratic reciprocity (`jacobiSym`), proves `(2 : ZMod q) ^ (2 * p) = 1`.

In both cases `nmc_of_not_special_of_cunningham_factor` yields `NewMersenneConjectureStatement p`.
-/

open Mersenne Finset
open OMA.R_Mersenne_new_mersenne_conjecture_R4

namespace MersenneReciprocityH2

/-- Multiplication in `ℤ[ω]` represented as `ℤ × ℤ` (`(a, b)` stands for `a + b ω`, `ω^2 = -1 - ω`). -/
def mulE (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- Conjugation in `ℤ[ω]`: `a + b ω ↦ a + b ω^2 = (a - b) - b ω`. -/
def conjE (u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 - u.2, -u.2)

/-- Norm in `ℤ[ω]`: `N(a + b ω) = a^2 - a b + b^2`. -/
def normE (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2

lemma mulE_comm (u v : ℤ × ℤ) : mulE u v = mulE v u := by
  ext <;> simp [mulE] <;> ring

lemma mulE_assoc (u v w : ℤ × ℤ) : mulE (mulE u v) w = mulE u (mulE v w) := by
  ext <;> simp [mulE] <;> ring

lemma mulE_add_left (u v w : ℤ × ℤ) : mulE (u + v) w = mulE u w + mulE v w := by
  ext <;> simp [mulE] <;> ring

lemma mulE_add_right (u v w : ℤ × ℤ) : mulE u (v + w) = mulE u v + mulE u w := by
  ext <;> simp [mulE] <;> ring

lemma mulE_zero_left (u : ℤ × ℤ) : mulE (0, 0) u = (0, 0) := by
  ext <;> simp [mulE]

lemma mulE_zero_right (u : ℤ × ℤ) : mulE u (0, 0) = (0, 0) := by
  ext <;> simp [mulE]

lemma mulE_one_left (u : ℤ × ℤ) : mulE (1, 0) u = u := by
  ext <;> simp [mulE]

lemma mulE_one_right (u : ℤ × ℤ) : mulE u (1, 0) = u := by
  ext <;> simp [mulE]

lemma conjE_add (u v : ℤ × ℤ) : conjE (u + v) = conjE u + conjE v := by
  ext <;> simp [conjE] <;> ring

lemma conjE_mulE (u v : ℤ × ℤ) : conjE (mulE u v) = mulE (conjE u) (conjE v) := by
  ext <;> simp [conjE, mulE] <;> ring

lemma mulE_conjE (u : ℤ × ℤ) : mulE u (conjE u) = (normE u, 0) := by
  ext <;> simp [mulE, conjE, normE] <;> ring

lemma mulE_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (v : ℤ × ℤ) :
    mulE (∑ i ∈ s, f i) v = ∑ i ∈ s, mulE (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp [mulE]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mulE_add_left, ih]

lemma mulE_sum_right {ι : Type*} (s : Finset ι) (u : ℤ × ℤ) (f : ι → ℤ × ℤ) :
    mulE u (∑ i ∈ s, f i) = ∑ i ∈ s, mulE u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp [mulE]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mulE_add_right, ih]

lemma conjE_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    conjE (∑ i ∈ s, f i) = ∑ i ∈ s, conjE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjE]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjE_add, ih]

lemma exists_prim_cube_root {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) :
    ∃ ζ : ZMod q, ζ ≠ 1 ∧ ζ ^ 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
  set k := (q - 1) / 3
  have hk3 : 3 * k = q - 1 := by omega
  set ζ : ZMod q := ((g ^ k : (ZMod q)ˣ) : ZMod q)
  refine ⟨ζ, ?_, ?_⟩
  · intro h1
    have hgu : g ^ k = 1 := Units.ext h1
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have hkpos : 0 < k := by
      have := hq.two_le
      omega
    have := Nat.le_of_dvd hkpos hdvd
    omega
  · have hpow : (g ^ k) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm k 3, hk3, ← hord, pow_orderOf_eq_one]
    have hv := congrArg Units.val hpow
    simpa only [ζ, Units.val_pow_eq_pow_val, Units.val_one] using hv

/-- Cubic character `χ : ZMod q → ℤ × ℤ` associated to a primitive cube root of unity `ζ`. -/
noncomputable def cubicChar {q : ℕ} (ζ : ZMod q) (a : ZMod q) : ℤ × ℤ :=
  open Classical in
  if a = 0 then (0, 0)
  else if a ^ ((q - 1) / 3) = 1 then (1, 0)
  else if a ^ ((q - 1) / 3) = ζ then (0, 1)
  else (-1, -1)

lemma cube_root_trichotomy {q : ℕ} (hq : q.Prime) {ζ a : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) (ha : a ^ 3 = 1) :
    a = 1 ∨ a = ζ ∨ a = ζ ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
    have h : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ1)
  have hprod : (a - 1) * (a - ζ) * (a - ζ ^ 2) = 0 := by
    calc (a - 1) * (a - ζ) * (a - ζ ^ 2)
        = a ^ 3 - 1 - (a ^ 2 - a) * (ζ ^ 2 + ζ + 1) + a * (ζ ^ 3 - 1) - (ζ ^ 3 - 1) := by ring
      _ = 0 := by rw [ha, hζ2, hζ3]; ring
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; left; exact sub_eq_zero.mp h2
  · right; right; exact sub_eq_zero.mp h3

lemma cubicChar_mul {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) (a b : ZMod q) :
    cubicChar ζ (a * b) = mulE (cubicChar ζ a) (cubicChar ζ b) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases ha : a = 0
  · subst ha; simp [cubicChar, mulE_zero_left]
  by_cases hb : b = 0
  · subst hb; simp [cubicChar, mulE_zero_right]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hk3 : 3 * ((q - 1) / 3) = q - 1 := by omega
  have ha3 : (a ^ ((q - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm _ 3, hk3]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hb3 : (b ^ ((q - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm _ 3, hk3]
    exact ZMod.pow_card_sub_one_eq_one hb
  have hζ2_ne_1 : ζ ^ 2 ≠ 1 := by
    intro h
    have : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [h, mul_one] at this
    exact hζ1 this
  have hζ2_ne_ζ : ζ ^ 2 ≠ ζ := by
    intro h
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0] at hζ3; norm_num at hζ3
    have : ζ * (ζ - 1) = 0 := by linear_combination h
    exact hζ1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hζ0))
  have hζ4 : ζ ^ 2 * ζ ^ 2 = ζ := by
    calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ3, one_mul]
  rcases cube_root_trichotomy hq hζ1 hζ3 ha3 with ha1 | haζ | haζ2 <;>
  rcases cube_root_trichotomy hq hζ1 hζ3 hb3 with hb1 | hbζ | hbζ2
  · simp [cubicChar, ha, hb, hab, mul_pow, ha1, hb1, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, ha1, hbζ, hζ1, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, ha1, hbζ2, hζ2_ne_1, hζ2_ne_ζ, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, haζ, hb1, hζ1, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, haζ, hbζ, ← sq, hζ1, hζ2_ne_1, hζ2_ne_ζ, mulE]
  · have hmul : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    simp [cubicChar, ha, hb, hab, mul_pow, haζ, hbζ2, hmul, hζ1, hζ2_ne_1, hζ2_ne_ζ, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, haζ2, hb1, hζ2_ne_1, hζ2_ne_ζ, mulE]
  · have hmul : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    simp [cubicChar, ha, hb, hab, mul_pow, haζ2, hbζ, hmul, hζ1, hζ2_ne_1, hζ2_ne_ζ, mulE]
  · simp [cubicChar, ha, hb, hab, mul_pow, haζ2, hbζ2, hζ4, hζ1, hζ2_ne_1, hζ2_ne_ζ, mulE]

lemma cubicChar_one {q : ℕ} (hq : q.Prime) {ζ : ZMod q} :
    cubicChar ζ 1 = (1, 0) := by
  have : Fact q.Prime := ⟨hq⟩
  simp [cubicChar]

lemma cubicChar_neg_one {q : ℕ} (hq : q.Prime) (hmod6 : q % 6 = 1) {ζ : ZMod q} :
    cubicChar ζ (-1) = (1, 0) := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have heven : Even ((q - 1) / 3) := ⟨(q - 1) / 6, by omega⟩
  simp [cubicChar, hne, heven.neg_one_pow]

lemma cubicChar_inv {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) {a : ZMod q} (ha : a ≠ 0) :
    cubicChar ζ a⁻¹ = conjE (cubicChar ζ a) := by
  have : Fact q.Prime := ⟨hq⟩
  have hk3 : 3 * ((q - 1) / 3) = q - 1 := by omega
  have ha3 : (a ^ ((q - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm _ 3, hk3]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hζ2_ne_1 : ζ ^ 2 ≠ 1 := by
    intro h
    have h1 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [h, mul_one] at h1
    exact hζ1 h1
  have hζ2_ne_ζ : ζ ^ 2 ≠ ζ := by
    intro h
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0] at hζ3; norm_num at hζ3
    exact hζ1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : ζ * (ζ - 1) = 0)).resolve_left hζ0))
  have hinv_eq : (a⁻¹) ^ ((q - 1) / 3) = (a ^ ((q - 1) / 3))⁻¹ := inv_pow a _
  have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
  rcases cube_root_trichotomy hq hζ1 hζ3 ha3 with h1 | hζ | hζ2
  · simp [cubicChar, ha, ha_inv, hinv_eq, h1, conjE]
  · have hi : ζ⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hζ3])
    simp [cubicChar, ha, ha_inv, hinv_eq, hζ, hi, hζ1, hζ2_ne_1, hζ2_ne_ζ, conjE]
  · have hi : (ζ ^ 2)⁻¹ = ζ := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hζ3])
    simp [cubicChar, ha, ha_inv, hinv_eq, hζ2, hi, hζ1, hζ2_ne_1, hζ2_ne_ζ, conjE]

lemma cubicChar_sq_eq_conj {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) {a : ZMod q} (ha : a ≠ 0) :
    mulE (cubicChar ζ a) (cubicChar ζ a) = conjE (cubicChar ζ a) := by
  have : Fact q.Prime := ⟨hq⟩
  have hk3 : 3 * ((q - 1) / 3) = q - 1 := by omega
  have ha3 : (a ^ ((q - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm _ 3, hk3]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hζ2_ne_1 : ζ ^ 2 ≠ 1 := by
    intro h
    have h1 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [h, mul_one] at h1
    exact hζ1 h1
  have hζ2_ne_ζ : ζ ^ 2 ≠ ζ := by
    intro h
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0] at hζ3; norm_num at hζ3
    exact hζ1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : ζ * (ζ - 1) = 0)).resolve_left hζ0))
  rcases cube_root_trichotomy hq hζ1 hζ3 ha3 with h1 | hζ | hζ2
  · simp [cubicChar, ha, h1, mulE, conjE]
  · simp [cubicChar, ha, hζ, hζ1, mulE, conjE]
  · simp [cubicChar, ha, hζ2, hζ2_ne_1, hζ2_ne_ζ, mulE, conjE]

lemma cubicChar_cube_eq_one {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) {a : ZMod q} (ha : a ≠ 0) :
    mulE (cubicChar ζ a) (conjE (cubicChar ζ a)) = (1, 0) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← cubicChar_inv hq hmod hζ1 hζ3 ha, ← cubicChar_mul hq hmod hζ1 hζ3, mul_inv_cancel₀ ha,
    cubicChar_one hq]

lemma sum_cubicChar_eq_zero {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hmod : q % 3 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) :
    ∑ a : ZMod q, cubicChar ζ a = (0, 0) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
  set c : ZMod q := (g : ZMod q)
  have hc0 : c ≠ 0 := Units.ne_zero g
  have hcpow : c ^ ((q - 1) / 3) ≠ 1 := by
    intro h1
    have hgu : g ^ ((q - 1) / 3) = 1 := Units.ext h1
    have hdvd := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have hpos : 0 < (q - 1) / 3 := by have := hq.two_le; omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  set S : ℤ × ℤ := ∑ a : ZMod q, cubicChar ζ a
  have hperm : ∑ a : ZMod q, cubicChar ζ (c * a) = S :=
    Equiv.sum_comp (Equiv.mulLeft₀ c hc0) (cubicChar ζ)
  have hscale : mulE (cubicChar ζ c) S = S := by
    rw [mulE_sum_right]
    have hcongr : ∑ a : ZMod q, mulE (cubicChar ζ c) (cubicChar ζ a) =
        ∑ a : ZMod q, cubicChar ζ (c * a) :=
      Finset.sum_congr rfl fun a _ => (cubicChar_mul hq hmod hζ1 hζ3 c a).symm
    rw [hcongr, hperm]
  have hval : cubicChar ζ c = (0, 1) ∨ cubicChar ζ c = (-1, -1) := by
    simp only [cubicChar, hc0, hcpow, ↓reduceIte]
    by_cases h : c ^ ((q - 1) / 3) = ζ
    · left; simp [h]
    · right; simp [h]
  rcases hval with h | h
  · rw [h] at hscale
    have h1 : -S.2 = S.1 := by simpa [mulE] using congrArg Prod.fst hscale
    have h2 : S.1 - S.2 = S.2 := by simpa [mulE] using congrArg Prod.snd hscale
    ext <;> omega
  · rw [h] at hscale
    have h1 : -S.1 + S.2 = S.1 := by simpa [mulE] using congrArg Prod.fst hscale
    have h2 : -S.1 = S.2 := by simpa [mulE] using congrArg Prod.snd hscale
    ext <;> omega

lemma jacobi_cubic_norm {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hmod6 : q % 6 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) :
    normE (∑ a : ZMod q, mulE (cubicChar ζ a) (cubicChar ζ (1 - a))) = (q : ℤ) := by
  have hmod : q % 3 = 1 := by omega
  set J : ℤ × ℤ := ∑ a : ZMod q, mulE (cubicChar ζ a) (cubicChar ζ (1 - a))
  have hmul : mulE J (conjE J) = ((q : ℤ), 0) := by
    rw [conjE_sum, mulE_sum_left]
    simp_rw [mulE_sum_right, conjE_mulE]
    have hinner : ∀ a : ZMod q,
        ∑ b : ZMod q, mulE (mulE (cubicChar ζ a) (cubicChar ζ (1 - a)))
            (mulE (conjE (cubicChar ζ b)) (conjE (cubicChar ζ (1 - b)))) =
        if a = 0 ∨ a = 1 then (0, 0)
        else ∑ t : ZMod q, mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
            (conjE (cubicChar ζ (1 - a * t⁻¹))) := by
      intro a
      by_cases ha0 : a = 0
      · simp [ha0, cubicChar, mulE_zero_left]
      by_cases ha1 : a = 1
      · simp [ha1, cubicChar, mulE_zero_right, mulE_zero_left]
      have hcond : ¬ (a = 0 ∨ a = 1) := by tauto
      rw [if_neg hcond]
      let e : ZMod q ≃ ZMod q :=
        { toFun := fun b => a * b⁻¹
          invFun := fun t => a * t⁻¹
          left_inv := fun b => by
            by_cases hb : b = 0
            · simp [hb]
            · field_simp [ha0, hb]
          right_inv := fun t => by
            by_cases ht : t = 0
            · simp [ht]
            · field_simp [ha0, ht] }
      refine Fintype.sum_equiv e _ _ ?_
      intro b
      change mulE (mulE (cubicChar ζ a) (cubicChar ζ (1 - a)))
          (mulE (conjE (cubicChar ζ b)) (conjE (cubicChar ζ (1 - b)))) =
        mulE (mulE (cubicChar ζ (a * b⁻¹)) (cubicChar ζ (1 - a)))
          (conjE (cubicChar ζ (1 - a * (a * b⁻¹)⁻¹)))
      by_cases hb0 : b = 0
      · subst hb0; simp [cubicChar, conjE, mulE_zero_left, mulE_zero_right]
      have hinv : a * (a * b⁻¹)⁻¹ = b := by field_simp [ha0, hb0]
      rw [hinv, cubicChar_mul hq hmod hζ1 hζ3 a b⁻¹, cubicChar_inv hq hmod hζ1 hζ3 hb0]
      ext <;> simp [mulE, conjE] <;> ring
    have hsum1 : ∑ a : ZMod q, ∑ b : ZMod q,
        mulE (mulE (cubicChar ζ a) (cubicChar ζ (1 - a)))
          (mulE (conjE (cubicChar ζ b)) (conjE (cubicChar ζ (1 - b)))) =
        ∑ a : ZMod q, if a = 0 ∨ a = 1 then (0, 0)
          else ∑ t : ZMod q, mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
            (conjE (cubicChar ζ (1 - a * t⁻¹))) :=
      Finset.sum_congr rfl fun a _ => hinner a
    rw [hsum1]
    have hdrop : ∑ a : ZMod q, (if a = 0 ∨ a = 1 then (0, 0)
          else ∑ t : ZMod q, mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
            (conjE (cubicChar ζ (1 - a * t⁻¹)))) =
        ∑ a : ZMod q, ∑ t : ZMod q,
          if a = 0 ∨ a = 1 then (0, 0)
          else mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
            (conjE (cubicChar ζ (1 - a * t⁻¹))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hdrop, Finset.sum_comm]
    have hby_t : ∀ t : ZMod q,
        (∑ a : ZMod q, if a = 0 ∨ a = 1 then (0, 0)
          else mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
            (conjE (cubicChar ζ (1 - a * t⁻¹)))) =
        if t = 0 then (0, 0) else if t = 1 then (((q : ℤ) - 2), 0)
        else -(conjE (cubicChar ζ t) + cubicChar ζ t) := by
      intro t
      by_cases ht0 : t = 0
      · subst ht0
        have : ∀ a : ZMod q, (if a = 0 ∨ a = 1 then ((0, 0) : ℤ × ℤ)
            else mulE (mulE (cubicChar ζ 0) (cubicChar ζ (1 - a)))
              (conjE (cubicChar ζ (1 - a * 0⁻¹)))) = 0 := by
          intro a; split_ifs <;> (ext <;> simp [cubicChar, mulE])
        simp_rw [this]
        ext <;> simp
      by_cases ht1 : t = 1
      · subst ht1
        simp only [one_ne_zero, ↓reduceIte, inv_one, mul_one, cubicChar_one hq, mulE_one_left]
        have hterm : ∀ a : ZMod q,
            (if a = 0 ∨ a = 1 then (0, 0)
             else mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a)))) =
            if a = 0 ∨ a = 1 then (0, 0) else (1, 0) := by
          intro a
          split_ifs with h
          · rfl
          · have h1a : (1 : ZMod q) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt Or.inr h))
            exact cubicChar_cube_eq_one hq hmod hζ1 hζ3 h1a
        simp_rw [hterm]
        have hcard : (Finset.univ.filter fun a : ZMod q => ¬ (a = 0 ∨ a = 1)).card = q - 2 := by
          have hsub : (Finset.univ.filter fun a : ZMod q => a = 0 ∨ a = 1) = ({0, 1} : Finset (ZMod q)) := by
            ext x; simp
          have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
            (p := fun a => a = 0 ∨ a = 1)
          rw [hsub, Finset.card_pair zero_ne_one, Finset.card_univ, ZMod.card q] at hcompl
          omega
        have hsum_ite : ∑ a : ZMod q, (if a = 0 ∨ a = 1 then ((0, 0) : ℤ × ℤ) else (1, 0)) =
            ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ (a = 0 ∨ a = 1)), ((1, 0) : ℤ × ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
        rw [hsum_ite, Finset.sum_const, hcard]
        have hq2 : 2 ≤ q := hq.two_le
        ext <;> simp <;> omega
      · simp only [ht0, ht1, ↓reduceIte]
        have hfull : ∑ a : ZMod q,
            (if a = 0 ∨ a = 1 then (0, 0)
             else mulE (mulE (cubicChar ζ t) (cubicChar ζ (1 - a)))
               (conjE (cubicChar ζ (1 - a * t⁻¹)))) =
            mulE (cubicChar ζ t)
              ((∑ a : ZMod q, mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))) -
               (1, 0)) := by
          have h01 : ∑ a : ZMod q,
              (if a = 0 ∨ a = 1 then (0, 0)
               else mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))) =
              (∑ a : ZMod q, mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))) -
              (1, 0) := by
            have hadd : (∑ a : ZMod q,
                (if a = 0 ∨ a = 1 then (0, 0)
                 else mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))))) +
                (∑ a : ZMod q,
                (if a = 0 ∨ a = 1 then mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))
                 else (0, 0))) =
                ∑ a : ZMod q, mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
            have hpair : ∑ a : ZMod q,
                (if a = 0 ∨ a = 1 then mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))
                 else (0, 0)) = (1, 0) := by
              have hsub : ∑ a : ZMod q,
                  (if a = 0 ∨ a = 1 then mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))
                   else (0, 0)) =
                  ∑ a ∈ ({0, 1} : Finset (ZMod q)),
                    mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) := by
                have h0 : (∑ a : ZMod q,
                    if a = 0 ∨ a = 1 then mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))
                    else (0 : ℤ × ℤ)) =
                    ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a = 0 ∨ a = 1),
                      mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) :=
                  (Finset.sum_filter _ _).symm
                rw [show ((0, 0) : ℤ × ℤ) = 0 from rfl, h0]
                congr 1; ext x; simp
              rw [hsub, Finset.sum_pair zero_ne_one]
              simp [conjE, mulE, cubicChar]
            rw [hpair] at hadd
            have h1 := congrArg Prod.fst hadd
            have h2 := congrArg Prod.snd hadd
            ext
            · simp only [Prod.fst_sub]; simp only [Prod.fst_add] at h1; omega
            · simp only [Prod.snd_sub]; simp only [Prod.snd_add] at h2; omega
          rw [← h01, mulE_sum_right]
          refine Finset.sum_congr rfl fun a _ => by
            split_ifs
            · exact (mulE_zero_right _).symm
            · exact mulE_assoc _ _ _
        rw [hfull]
        have hsum_a : ∑ a : ZMod q, mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) =
            -cubicChar ζ t := by
          have hbij : ∑ a ∈ (Finset.univ.erase t),
              mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) =
              ∑ u ∈ (Finset.univ.erase t), cubicChar ζ u := by
            refine Finset.sum_nbij (fun a => (1 - a) * (1 - a * t⁻¹)⁻¹) ?_ ?_ ?_ ?_
            · intro a ha
              rw [Finset.mem_erase] at ha ⊢
              refine ⟨?_, Finset.mem_univ _⟩
              have hden : 1 - a * t⁻¹ ≠ 0 := by
                intro h0
                have : a * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                have : a = t := by
                  calc a = a * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                    _ = t := by rw [this, one_mul]
                exact ha.1 this
              intro heq
              have h1 : 1 - a = t * (1 - a * t⁻¹) := by
                have := congrArg (· * (1 - a * t⁻¹)) heq
                rw [inv_mul_cancel_right₀ hden] at this
                rw [this, mul_comm]
              have h2 : t * (1 - a * t⁻¹) = t - a := by
                rw [mul_sub, mul_one, mul_comm a t⁻¹, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
              rw [h2] at h1
              exact ht1 (by linear_combination -h1)
            · intro a ha b hb hab
              rw [Finset.mem_coe, Finset.mem_erase] at ha hb
              have hda : 1 - a * t⁻¹ ≠ 0 := fun h0 => ha.1 (by
                have : a * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                calc a = a * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                  _ = t := by rw [this, one_mul])
              have hdb : 1 - b * t⁻¹ ≠ 0 := fun h0 => hb.1 (by
                have : b * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                calc b = b * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                  _ = t := by rw [this, one_mul])
              have hcross : (1 - a) * (1 - b * t⁻¹) = (1 - b) * (1 - a * t⁻¹) := by
                have := congrArg (fun z => z * (1 - a * t⁻¹) * (1 - b * t⁻¹)) hab
                dsimp only at this
                rw [inv_mul_cancel_right₀ hda] at this
                have hr : (1 - b) * (1 - b * t⁻¹)⁻¹ * (1 - a * t⁻¹) * (1 - b * t⁻¹) =
                    (1 - b) * (1 - a * t⁻¹) := by
                  rw [mul_assoc _ (1 - a * t⁻¹), mul_comm (1 - a * t⁻¹), ← mul_assoc,
                    inv_mul_cancel_right₀ hdb]
                rw [hr] at this
                exact this
              have hfact : (a - b) * (t⁻¹ - 1) = 0 := by linear_combination hcross
              have ht1' : t⁻¹ - 1 ≠ 0 := by
                intro h0; exact ht1 (inv_eq_one.mp (sub_eq_zero.mp h0))
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right ht1')
            · intro u hu
              rw [Finset.mem_coe, Finset.mem_erase] at hu
              have hden : 1 - u * t⁻¹ ≠ 0 := fun h0 => hu.1 (by
                have : u * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                calc u = u * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                  _ = t := by rw [this, one_mul])
              set a : ZMod q := (1 - u) * (1 - u * t⁻¹)⁻¹
              have hat : a ≠ t := by
                intro heq
                have h1 : 1 - u = t * (1 - u * t⁻¹) := by
                  have := congrArg (· * (1 - u * t⁻¹)) heq
                  rw [inv_mul_cancel_right₀ hden] at this
                  rw [this, mul_comm]
                have h2 : t * (1 - u * t⁻¹) = t - u := by
                  rw [mul_sub, mul_one, mul_comm u t⁻¹, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
                rw [h2] at h1
                exact ht1 (by linear_combination -h1)
              refine ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hat, Finset.mem_univ _⟩), ?_⟩
              have hda : 1 - a * t⁻¹ ≠ 0 := fun h0 => hat (by
                have : a * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                calc a = a * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                  _ = t := by rw [this, one_mul])
              dsimp only
              rw [mul_inv_eq_iff_eq_mul₀ hda]
              have ha1 : a * (1 - u * t⁻¹) = 1 - u := inv_mul_cancel_right₀ hden (1 - u)
              have hkey : (1 - a) * (1 - u * t⁻¹) = u * (1 - a * t⁻¹) * (1 - u * t⁻¹) := by
                linear_combination -ha1 + t⁻¹ * u * ha1
              exact mul_right_cancel₀ hden hkey
            · intro a ha
              rw [Finset.mem_erase] at ha
              have hda : 1 - a * t⁻¹ ≠ 0 := fun h0 => ha.1 (by
                have : a * t⁻¹ = 1 := (sub_eq_zero.mp h0).symm
                calc a = a * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
                  _ = t := by rw [this, one_mul])
              rw [cubicChar_mul hq hmod hζ1 hζ3, cubicChar_inv hq hmod hζ1 hζ3 hda]
          have hsum_full : ∑ a : ZMod q,
              mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹))) =
              (∑ a ∈ Finset.univ.erase t,
                mulE (cubicChar ζ (1 - a)) (conjE (cubicChar ζ (1 - a * t⁻¹)))) +
              mulE (cubicChar ζ (1 - t)) (conjE (cubicChar ζ (1 - t * t⁻¹))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), add_comm]
          have hlast : mulE (cubicChar ζ (1 - t)) (conjE (cubicChar ζ (1 - t * t⁻¹))) = (0, 0) := by
            rw [mul_inv_cancel₀ ht0, sub_self]
            simp [cubicChar, conjE, mulE_zero_right]
          rw [hsum_full, hlast, show ((0, 0) : ℤ × ℤ) = 0 from rfl, add_zero, hbij]
          have hu_sum : (∑ u ∈ Finset.univ.erase t, cubicChar ζ u) + cubicChar ζ t =
              ∑ u : ZMod q, cubicChar ζ u := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), add_comm]
          rw [sum_cubicChar_eq_zero hq hmod hζ1 hζ3] at hu_sum
          have h1 := congrArg Prod.fst hu_sum
          have h2 := congrArg Prod.snd hu_sum
          ext
          · simp only [Prod.fst_neg]; simp only [Prod.fst_add] at h1; omega
          · simp only [Prod.snd_neg]; simp only [Prod.snd_add] at h2; omega
        rw [hsum_a]
        have hsq := cubicChar_sq_eq_conj hq hmod hζ1 hζ3 ht0
        have hsub_mul : mulE (cubicChar ζ t) (-cubicChar ζ t - (1, 0)) =
            -(mulE (cubicChar ζ t) (cubicChar ζ t) + cubicChar ζ t) := by
          ext <;> simp [mulE] <;> ring
        rw [hsub_mul, hsq]
    rw [Finset.sum_congr rfl fun t _ => hby_t t]
    have hsum_rest : ∑ t : ZMod q, (if t = 0 then (0, 0) else if t = 1 then (((q : ℤ) - 2), 0)
        else -(conjE (cubicChar ζ t) + cubicChar ζ t)) =
        (((q : ℤ) - 2), 0) +
        ∑ t : ZMod q, (if t = 0 ∨ t = 1 then (0, 0)
          else -(conjE (cubicChar ζ t) + cubicChar ζ t)) := by
      have h1 : ∑ t : ZMod q, (if t = 0 then ((0, 0) : ℤ × ℤ) else if t = 1 then (((q : ℤ) - 2), 0)
          else (0, 0)) = (((q : ℤ) - 2), 0) := by
        rw [Finset.sum_eq_single 1]
        · simp [one_ne_zero]
        · intro t _ ht1; split_ifs <;> rfl
        · intro h; exact absurd (Finset.mem_univ 1) h
      conv_rhs => rw [← h1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by
        by_cases h0 : t = 0
        · simp [h0]
        · by_cases h1' : t = 1
          · subst h1'; ext <;> simp
          · simp [h0, h1']
    rw [hsum_rest]
    have hsum_neg : ∑ t : ZMod q, (if t = 0 ∨ t = 1 then ((0, 0) : ℤ × ℤ)
        else -(conjE (cubicChar ζ t) + cubicChar ζ t)) = (2, 0) := by
      have htot : (∑ t : ZMod q, (if t = 0 ∨ t = 1 then ((0, 0) : ℤ × ℤ)
            else (conjE (cubicChar ζ t) + cubicChar ζ t))) +
          (∑ t : ZMod q, (if t = 0 ∨ t = 1 then (conjE (cubicChar ζ t) + cubicChar ζ t)
            else (0, 0))) =
          ∑ t : ZMod q, (conjE (cubicChar ζ t) + cubicChar ζ t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      have hrhs : ∑ t : ZMod q, (conjE (cubicChar ζ t) + cubicChar ζ t) = (0, 0) := by
        rw [Finset.sum_add_distrib, ← conjE_sum, sum_cubicChar_eq_zero hq hmod hζ1 hζ3]
        simp [conjE]
      have h01 : ∑ t : ZMod q, (if t = 0 ∨ t = 1 then (conjE (cubicChar ζ t) + cubicChar ζ t)
          else (0, 0)) = (2, 0) := by
        have hsub : ∑ t : ZMod q, (if t = 0 ∨ t = 1 then (conjE (cubicChar ζ t) + cubicChar ζ t)
            else (0, 0)) =
            ∑ t ∈ ({0, 1} : Finset (ZMod q)), (conjE (cubicChar ζ t) + cubicChar ζ t) := by
          have h0 : (∑ t : ZMod q,
              if t = 0 ∨ t = 1 then (conjE (cubicChar ζ t) + cubicChar ζ t) else (0 : ℤ × ℤ)) =
              ∑ t ∈ Finset.univ.filter (fun t : ZMod q => t = 0 ∨ t = 1),
                (conjE (cubicChar ζ t) + cubicChar ζ t) :=
            (Finset.sum_filter _ _).symm
          rw [show ((0, 0) : ℤ × ℤ) = 0 from rfl, h0]
          congr 1; ext x; simp
        rw [hsub, Finset.sum_pair zero_ne_one]
        simp [cubicChar, conjE]
      rw [hrhs, h01] at htot
      have hneg : ∑ t : ZMod q, (if t = 0 ∨ t = 1 then ((0, 0) : ℤ × ℤ)
            else -(conjE (cubicChar ζ t) + cubicChar ζ t)) =
          -(∑ t : ZMod q, (if t = 0 ∨ t = 1 then ((0, 0) : ℤ × ℤ)
            else (conjE (cubicChar ζ t) + cubicChar ζ t))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [hneg]
      have h1 := congrArg Prod.fst htot
      have h2 := congrArg Prod.snd htot
      ext
      · simp only [Prod.fst_neg]; simp only [Prod.fst_add] at h1; omega
      · simp only [Prod.snd_neg]; simp only [Prod.snd_add] at h2; omega
    rw [hsum_neg]
    ext <;> simp <;> ring
  have h1 := congrArg Prod.fst (mulE_conjE J)
  have h2 := congrArg Prod.fst hmul
  linarith

/-- Mod-2 congruence for the cubic Jacobi sum via the involution `a ↦ 1 - a`:
`J ≡ χ(2) (mod 2)` in `ℤ × ℤ`. -/
lemma jacobi_cubic_mod_two {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hmod6 : q % 6 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) :
    let J := ∑ a : ZMod q, mulE (cubicChar ζ a) (cubicChar ζ (1 - a))
    2 ∣ (J.2 - (cubicChar ζ 2).2) := by
  have hmod : q % 3 = 1 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := Nat.le_of_dvd (by decide) this
    have := hq.two_le
    omega
  set f : ZMod q → ℤ × ℤ := fun a => mulE (cubicChar ζ a) (cubicChar ζ (1 - a))
  have hsym : ∀ a : ZMod q, f (1 - a) = f a := by
    intro a; simp only [f, sub_sub_cancel]; exact mulE_comm _ _
  have hfixed : f (2 : ZMod q)⁻¹ = cubicChar ζ 2 := by
    have h12 : (1 : ZMod q) - (2 : ZMod q)⁻¹ = (2 : ZMod q)⁻¹ := by
      have : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      linear_combination -this
    simp only [f, h12]
    rw [cubicChar_sq_eq_conj hq hmod hζ1 hζ3 (inv_ne_zero h2ne),
      cubicChar_inv hq hmod hζ1 hζ3 h2ne]
    ext <;> simp [conjE]
  -- Pair `a` and `1 - a` on `ZMod q \ {2⁻¹}` by adding `J` to itself via `a ↦ 1 - a`!
  -- Actually: `2 * J = ∑_a (f a + f (1 - a))`, no we need `J - f (2⁻¹)` to be EVEN!
  -- Partition `univ.erase 2⁻¹` into `{a | a.val < (1 - a).val}` and `{a | (1 - a).val < a.val}`!
  set S1 : Finset (ZMod q) := Finset.univ.filter fun a => a.val < (1 - a).val
  set S2 : Finset (ZMod q) := Finset.univ.filter fun a => (1 - a).val < a.val
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2; omega
  have hunion : S1 ∪ S2 = Finset.univ.erase (2 : ZMod q)⁻¹ := by
    ext a
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, trivial⟩
      intro heq
      have h12 : (1 : ZMod q) - a = a := by
        rw [heq]; have := mul_inv_cancel₀ h2ne; linear_combination -this
      rw [h12] at h; omega
    · intro ⟨hne, _⟩
      have hne' : a ≠ 1 - a := by
        intro heq
        have : (2 : ZMod q) * a = 1 := by linear_combination heq
        have : a = (2 : ZMod q)⁻¹ := by
          calc a = (2 : ZMod q)⁻¹ * ((2 : ZMod q) * a) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
            _ = (2 : ZMod q)⁻¹ := by rw [this, mul_one]
        exact hne this
      have hval_ne : a.val ≠ (1 - a).val := fun hv => hne' (ZMod.val_injective q hv)
      omega
  have hS1S2 : ∑ a ∈ S2, f a = ∑ a ∈ S1, f a := by
    refine Finset.sum_nbij (fun a => 1 - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa [sub_sub_cancel] using ha
    · intro a _ b _ hab; dsimp only at hab; linear_combination -hab
    · intro a ha
      simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨1 - a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
      · simpa [sub_sub_cancel] using ha
      · dsimp only; ring
    · intro a _; exact (hsym a).symm
  have hsplit : ∑ a : ZMod q, f a = f (2 : ZMod q)⁻¹ + 2 • ∑ a ∈ S1, f a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (2 : ZMod q)⁻¹), ← hunion,
      Finset.sum_union hdisj, hS1S2, two_nsmul]
  change 2 ∣ ((∑ a : ZMod q, f a).2 - (cubicChar ζ 2).2)
  rw [hsplit, hfixed]
  refine ⟨(∑ a ∈ S1, f a).2, ?_⟩
  simp

/-- Mod-3 congruence for the cubic Jacobi sum via the 3-cycle `φ(a) = (1 - a)⁻¹`:
`3 ∣ J.2`. -/
lemma jacobi_cubic_mod_three {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hmod6 : q % 6 = 1) {ζ : ZMod q}
    (hζ1 : ζ ≠ 1) (hζ3 : ζ ^ 3 = 1) :
    3 ∣ (∑ a : ZMod q, mulE (cubicChar ζ a) (cubicChar ζ (1 - a))).2 := by
  have hmod : q % 3 = 1 := by omega
  set f : ZMod q → ℤ × ℤ := fun a => mulE (cubicChar ζ a) (cubicChar ζ (1 - a))
  have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
    have h : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ1)
  set φ : ZMod q → ZMod q := fun a => (1 - a)⁻¹
  have hφ_inv : ∀ a : ZMod q, a ≠ 0 → a ≠ 1 → f (φ a) = f a := by
    intro a ha0 ha1
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have h1φ : 1 - φ a = -a * (1 - a)⁻¹ := by
      simp only [φ]
      field_simp [h1a]
      ring
    simp only [f, φ]
    rw [h1φ, cubicChar_mul hq hmod hζ1 hζ3 (-a) (1 - a)⁻¹,
      show (-a : ZMod q) = (-1) * a by ring,
      cubicChar_mul hq hmod hζ1 hζ3 (-1) a, cubicChar_neg_one hq hmod6, mulE_one_left,
      cubicChar_inv hq hmod hζ1 hζ3 h1a]
    have hcc : mulE (conjE (cubicChar ζ (1 - a))) (conjE (cubicChar ζ (1 - a))) =
        cubicChar ζ (1 - a) := by
      rw [← conjE_mulE, cubicChar_sq_eq_conj hq hmod hζ1 hζ3 h1a]
      ext <;> simp [conjE]
    calc mulE (conjE (cubicChar ζ (1 - a))) (mulE (cubicChar ζ a) (conjE (cubicChar ζ (1 - a))))
        = mulE (cubicChar ζ a) (mulE (conjE (cubicChar ζ (1 - a))) (conjE (cubicChar ζ (1 - a)))) := by
          rw [← mulE_assoc, mulE_comm (conjE _), mulE_assoc]
      _ = mulE (cubicChar ζ a) (cubicChar ζ (1 - a)) := by rw [hcc]
  have hφ3 : ∀ a : ZMod q, a ≠ 0 → a ≠ 1 → φ (φ (φ a)) = a := by
    intro a ha0 ha1
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hφ1 : 1 - φ a = -a * (1 - a)⁻¹ := by simp only [φ]; field_simp [h1a]; ring
    have hφ1_ne : 1 - φ a ≠ 0 := by rw [hφ1]; exact mul_ne_zero (neg_ne_zero.mpr ha0) (inv_ne_zero h1a)
    have hφ2 : φ (φ a) = (a - 1) * a⁻¹ := by
      simp only [φ] at hφ1 ⊢
      rw [hφ1, mul_inv, inv_inv]
      field_simp [ha0]
      ring
    have h1φ2 : 1 - φ (φ a) = a⁻¹ := by
      rw [hφ2]; field_simp [ha0]; ring
    simp only [φ]
    rw [h1φ2, inv_inv]
  -- Fixed points of φ on `ZMod q \ {0, 1}` are `-ζ` and `-ζ^2` (since `a * (1 - a) = 1 ↔ a^2 - a + 1 = 0`)
  have hfp_iff : ∀ a : ZMod q, a ≠ 0 → a ≠ 1 → (φ a = a ↔ a = -ζ ∨ a = -ζ ^ 2) := by
    intro a ha0 ha1
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    constructor
    · intro h
      have hqeq : a * (1 - a) = 1 := by
        have := congrArg (· * (1 - a)) h
        simp only [φ] at this
        rw [inv_mul_cancel₀ h1a] at this
        exact this.symm
      have hfac : (a + ζ) * (a + ζ ^ 2) = 0 := by
        calc (a + ζ) * (a + ζ ^ 2)
            = a ^ 2 + a * (ζ + ζ ^ 2) + ζ ^ 3 := by ring
          _ = a ^ 2 + a * (-1) + 1 := by rw [hζ3]; linear_combination a * hζ2
          _ = 0 := by linear_combination -hqeq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact eq_neg_of_add_eq_zero_left h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    · intro h
      have hqeq : a * (1 - a) = 1 := by
        rcases h with rfl | rfl
        · linear_combination -hζ2
        · calc (-ζ ^ 2) * (1 - -ζ ^ 2) = -(ζ ^ 2 + ζ ^ 4) := by ring
            _ = -(ζ ^ 2 + ζ * ζ ^ 3) := by ring
            _ = -(ζ ^ 2 + ζ) := by rw [hζ3, mul_one]
            _ = 1 := by linear_combination -hζ2
      simp only [φ]
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hqeq)
  -- Value of f at fixed points is `(1, 0)` (second coordinate 0!)
  have hf_fp : ∀ a : ZMod q, (a = -ζ ∨ a = -ζ ^ 2) → (f a).2 = 0 := by
    intro a ha
    have ha_mul : a * (1 - a) = 1 := by
      rcases ha with rfl | rfl
      · linear_combination -hζ2
      · calc (-ζ ^ 2) * (1 - -ζ ^ 2) = -(ζ ^ 2 + ζ * ζ ^ 3) := by ring
          _ = -(ζ ^ 2 + ζ) := by rw [hζ3, mul_one]
          _ = 1 := by linear_combination -hζ2
    have hfa : f a = (1, 0) := by
      simp only [f]
      rw [← cubicChar_mul hq hmod hζ1 hζ3, ha_mul, cubicChar_one hq]
    simp [hfa]
  -- Now partition `U = univ \ {0, 1, -ζ, -ζ^2}` into `T0, T1, T2` according to minimum `.val` in `{a, φ a, φ (φ a)}`!
  set U : Finset (ZMod q) := Finset.univ.filter fun a => a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -ζ ∧ a ≠ -ζ ^ 2
  have hU_closed : ∀ a ∈ U, φ a ∈ U := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨ha0, ha1, haz1, haz2⟩ := ha
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    refine ⟨inv_ne_zero h1a, ?_, ?_, ?_⟩
    · intro h; exact ha0 (by have := inv_eq_one.mp h; linear_combination -this)
    · intro h
      have hfix : φ (-ζ) = -ζ := (hfp_iff (-ζ)
        (by intro h0; have : ζ = 0 := neg_eq_zero.mp h0; rw [this] at hζ3; norm_num at hζ3)
        (by intro h1; have : ζ = -1 := by linear_combination -h1
            rw [this] at hζ3
            have h20 : (2 : ZMod q) = 0 := by linear_combination -hζ3
            have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h20)
            have := hq.two_le; omega)).mpr (Or.inl rfl)
      have ha_eq : a = -ζ := by
        have := congrArg (fun z => φ (φ z)) h
        rw [hφ3 a ha0 ha1, hfix, hfix] at this
        exact this
      exact haz1 ha_eq
    · intro h
      have hfix : φ (-ζ ^ 2) = -ζ ^ 2 := (hfp_iff (-ζ ^ 2)
        (by intro h0; have : ζ ^ 2 = 0 := neg_eq_zero.mp h0
            have : ζ ^ 3 = 0 := by rw [pow_succ, this, zero_mul]
            rw [this] at hζ3; norm_num at hζ3)
        (by intro h1; have hsq : ζ ^ 2 = -1 := by linear_combination -h1
            have : ζ = 0 := by linear_combination hζ2 - hsq
            rw [this] at hζ3; norm_num at hζ3)).mpr (Or.inr rfl)
      have ha_eq : a = -ζ ^ 2 := by
        have := congrArg (fun z => φ (φ z)) h
        rw [hφ3 a ha0 ha1, hfix, hfix] at this
        exact this
      exact haz2 ha_eq
  have hU_distinct : ∀ a ∈ U, a ≠ φ a ∧ a ≠ φ (φ a) ∧ φ a ≠ φ (φ a) := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    have h1 : a ≠ φ a := fun h => by
      rcases (hfp_iff a ha'.1 ha'.2.1).mp h.symm with h' | h'
      · exact ha'.2.2.1 h'
      · exact ha'.2.2.2 h'
    have hφa := hU_closed a ha
    have hφa' := (Finset.mem_filter.mp hφa).2
    have h3 : φ a ≠ φ (φ a) := fun h => by
      rcases (hfp_iff (φ a) hφa'.1 hφa'.2.1).mp h.symm with h' | h'
      · exact hφa'.2.2.1 h'
      · exact hφa'.2.2.2 h'
    have h2 : a ≠ φ (φ a) := fun h => by
      have := congrArg φ h
      rw [hφ3 a ha'.1 ha'.2.1] at this
      exact h1 this.symm
    exact ⟨h1, h2, h3⟩
  set T0 : Finset (ZMod q) := U.filter fun a => a.val < (φ a).val ∧ a.val < (φ (φ a)).val
  set T1 : Finset (ZMod q) := U.filter fun a => (φ (φ a)).val < a.val ∧ (φ (φ a)).val < (φ a).val
  set T2 : Finset (ZMod q) := U.filter fun a => (φ a).val < a.val ∧ (φ a).val < (φ (φ a)).val
  have hdisj01 : Disjoint T0 T1 := by rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
  have hdisj02 : Disjoint T0 T2 := by rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
  have hdisj12 : Disjoint T1 T2 := by rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
  have hU_eq : U = T0 ∪ T1 ∪ T2 := by
    ext a
    simp only [T0, T1, T2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      obtain ⟨h1, h2, h3⟩ := hU_distinct a ha
      have v1 : a.val ≠ (φ a).val := fun hv => h1 (ZMod.val_injective q hv)
      have v2 : a.val ≠ (φ (φ a)).val := fun hv => h2 (ZMod.val_injective q hv)
      have v3 : (φ a).val ≠ (φ (φ a)).val := fun hv => h3 (ZMod.val_injective q hv)
      by_cases c1 : a.val < (φ a).val
      · by_cases c2 : a.val < (φ (φ a)).val
        · left; left; exact ⟨ha, c1, c2⟩
        · left; right; exact ⟨ha, by omega, by omega⟩
      · by_cases c3 : (φ a).val < (φ (φ a)).val
        · right; exact ⟨ha, by omega, c3⟩
        · left; right; exact ⟨ha, by omega, by omega⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hT1 : ∑ a ∈ T1, (f a).2 = ∑ a ∈ T0, (f a).2 := by
    refine Finset.sum_nbij (fun a => φ (φ a)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have haU := ha.1
      have ha' := (Finset.mem_filter.mp haU).2
      have hφ2U := hU_closed (φ a) (hU_closed a haU)
      have h3 := hφ3 a ha'.1 ha'.2.1
      have hφa := (Finset.mem_filter.mp (hU_closed a haU)).2
      have h4 : φ (φ (φ (φ a))) = φ a := congrArg φ h3
      refine ⟨hφ2U, ?_, ?_⟩
      · rw [h3]; exact ha.2.1
      · rw [h4]; exact ha.2.2
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' := (Finset.mem_filter.mp ha.1).2
      have hb' := (Finset.mem_filter.mp hb.1).2
      dsimp only at hab
      have := congrArg φ hab
      rwa [hφ3 a ha'.1 ha'.2.1, hφ3 b hb'.1 hb'.2.1] at this
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      have hbU := hb.1
      have hb' := (Finset.mem_filter.mp hbU).2
      have h3 := hφ3 b hb'.1 hb'.2.1
      refine ⟨φ b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hU_closed b hbU, ?_, ?_⟩), ?_⟩
      · rw [h3]; exact hb.2.1
      · rw [h3]; exact hb.2.2
      · dsimp only; exact h3
    · intro a ha
      rw [Finset.mem_filter] at ha
      have ha' := (Finset.mem_filter.mp ha.1).2
      have hφa' := (Finset.mem_filter.mp (hU_closed a ha.1)).2
      rw [hφ_inv (φ a) hφa'.1 hφa'.2.1, hφ_inv a ha'.1 ha'.2.1]
  have hT2 : ∑ a ∈ T2, (f a).2 = ∑ a ∈ T0, (f a).2 := by
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have haU := ha.1
      have ha' := (Finset.mem_filter.mp haU).2
      have h3 := hφ3 a ha'.1 ha'.2.1
      refine ⟨hU_closed a haU, ?_, ?_⟩
      · exact ha.2.2
      · rw [h3]; exact ha.2.1
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' := (Finset.mem_filter.mp ha.1).2
      have hb' := (Finset.mem_filter.mp hb.1).2
      have := congrArg (fun z => φ (φ z)) hab
      rwa [hφ3 a ha'.1 ha'.2.1, hφ3 b hb'.1 hb'.2.1] at this
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      have hbU := hb.1
      have hb' := (Finset.mem_filter.mp hbU).2
      have h3 := hφ3 b hb'.1 hb'.2.1
      have h4 : φ (φ (φ (φ b))) = φ b := congrArg φ h3
      refine ⟨φ (φ b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hU_closed (φ b) (hU_closed b hbU), ?_, ?_⟩), ?_⟩
      · rw [h3]; exact hb.2.2
      · rw [h3]; exact hb.2.1
      · exact h3
    · intro a ha
      rw [Finset.mem_filter] at ha
      have ha' := (Finset.mem_filter.mp ha.1).2
      rw [hφ_inv a ha'.1 ha'.2.1]
  have hU_snd : ∑ a ∈ U, (f a).2 = 3 * ∑ a ∈ T0, (f a).2 := by
    rw [hU_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.sum_union hdisj01, hT1, hT2]
    ring
  have hall_eq : (∑ a : ZMod q, f a).2 = ∑ a ∈ U, (f a).2 := by
    rw [Prod.snd_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ U) fun a _ haU => ?_
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at haU
    by_cases h0 : a = 0
    · simp [f, h0, cubicChar, mulE_zero_left]
    · by_cases h1 : a = 1
      · simp [f, h1, cubicChar, mulE_zero_right]
      · have hfp : a = -ζ ∨ a = -ζ ^ 2 := by tauto
        exact hf_fp a hfp
  rw [hall_eq, hU_snd]
  exact dvd_mul_right 3 _

/-- Pure integer uniqueness of `4 * q = u^2 + 3 * v^2` with `3 ∣ v` when `q = x^2 + 27 * y^2`. -/
lemma two_dvd_v_of_four_q_rep {q x y : ℕ} {u₁ v₁ : ℤ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (hx3 : ¬ 3 ∣ x) (hdiv3 : 3 ∣ v₁)
    (h4q1 : u₁ ^ 2 + 3 * v₁ ^ 2 = 4 * (q : ℤ))
    (hrep : q = x ^ 2 + 27 * y ^ 2) : 2 ∣ v₁ := by
  set u₂ : ℤ := 2 * (x : ℤ)
  set v₂ : ℤ := 6 * (y : ℤ)
  have h4q2 : u₂ ^ 2 + 3 * v₂ ^ 2 = 4 * (q : ℤ) := by
    have hq_int : (q : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by exact_mod_cast hrep
    simp only [u₂, v₂]; linear_combination -4 * hq_int
  have hprod : (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ + u₂ * v₁) = 4 * (q : ℤ) * (v₂ ^ 2 - v₁ ^ 2) := by
    linear_combination v₂ ^ 2 * h4q1 - v₁ ^ 2 * h4q2
  have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_dvd_prod : (q : ℤ) ∣ (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ + u₂ * v₁) :=
    ⟨4 * (v₂ ^ 2 - v₁ ^ 2), by linear_combination hprod⟩
  have hcase : ∀ (s : ℤ), s = 1 ∨ s = -1 → (q : ℤ) ∣ (u₁ * v₂ + s * (u₂ * v₁)) → 2 ∣ v₁ := by
    intro s hs hqB
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hbrah : (u₁ * u₂ - s * (3 * v₁ * v₂)) ^ 2 + 3 * (u₁ * v₂ + s * (u₂ * v₁)) ^ 2 =
        16 * (q : ℤ) ^ 2 := by
      have h16 : (u₁ ^ 2 + 3 * v₁ ^ 2) * (u₂ ^ 2 + 3 * v₂ ^ 2) = 16 * (q : ℤ) ^ 2 := by
        rw [h4q1, h4q2]; ring
      linear_combination h16 + (9 * v₁ ^ 2 * v₂ ^ 2 + 3 * u₂ ^ 2 * v₁ ^ 2) * hs2
    obtain ⟨B, hB⟩ := hqB
    have hqA2 : (q : ℤ) ∣ (u₁ * u₂ - s * (3 * v₁ * v₂)) ^ 2 := by
      refine ⟨16 * (q : ℤ) - 3 * (q : ℤ) * B ^ 2, ?_⟩
      linear_combination hbrah - 3 * (B * (q : ℤ) + (u₁ * v₂ + s * (u₂ * v₁))) * hB
    have hqA : (q : ℤ) ∣ (u₁ * u₂ - s * (3 * v₁ * v₂)) :=
      hq_prime_int.dvd_of_dvd_pow hqA2
    obtain ⟨A, hA⟩ := hqA
    have hAB : A ^ 2 + 3 * B ^ 2 = 16 := by
      have hq0 : ((q : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by omega)
      have hmul_eq : (q : ℤ) ^ 2 * (A ^ 2 + 3 * B ^ 2) = (q : ℤ) ^ 2 * 16 := by
        linear_combination hbrah - (u₁ * u₂ - s * (3 * v₁ * v₂) + (q : ℤ) * A) * hA -
          3 * (u₁ * v₂ + s * (u₂ * v₁) + (q : ℤ) * B) * hB
      exact mul_left_cancel₀ hq0 hmul_eq
    have hsolve : 4 * v₁ = s * (B * u₂ - A * v₂) := by
      have hq0 : (q : ℤ) ≠ 0 := by omega
      have hlin : (q : ℤ) * (4 * v₁) = (q : ℤ) * (s * (B * u₂ - A * v₂)) := by
        have h1 : s * (u₂ * (u₁ * v₂ + s * (u₂ * v₁)) - v₂ * (u₁ * u₂ - s * (3 * v₁ * v₂))) =
            v₁ * (u₂ ^ 2 + 3 * v₂ ^ 2) := by
          linear_combination v₁ * (u₂ ^ 2 + 3 * v₂ ^ 2) * hs2
        rw [h4q2] at h1
        linear_combination -h1 + s * u₂ * hB - s * v₂ * hA
      exact mul_left_cancel₀ hq0 hlin
    have hB_range : -2 ≤ B ∧ B ≤ 2 := by
      have hB2 : B ^ 2 ≤ 5 := by nlinarith [sq_nonneg A, hAB]
      constructor <;> nlinarith
    have hB_cases : B = -2 ∨ B = -1 ∨ B = 0 ∨ B = 1 ∨ B = 2 := by omega
    rcases hB_cases with rfl | rfl | rfl | rfl | rfl
    · have hA2 : A ^ 2 = 4 := by linarith
      have hA_cases : A = 2 ∨ A = -2 := by
        have hf : (A - 2) * (A + 2) = 0 := by linear_combination hA2
        rcases mul_eq_zero.mp hf with h | h <;> [left; right] <;> linarith
      exfalso
      obtain ⟨t, ht⟩ := hdiv3
      have h3x : (3 : ℤ) ∣ (x : ℤ) := by
        rcases hA_cases with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [u₂, v₂] at hsolve
        · exact ⟨-t - (y : ℤ), by omega⟩
        · exact ⟨t - (y : ℤ), by omega⟩
        · exact ⟨-t + (y : ℤ), by omega⟩
        · exact ⟨t + (y : ℤ), by omega⟩
      exact hx3 (Int.natCast_dvd_natCast.mp h3x)
    · exfalso
      have hA2 : A ^ 2 = 13 := by linarith
      have hlo : -3 ≤ A := by nlinarith
      have hhi : A ≤ 3 := by nlinarith
      interval_cases A <;> norm_num at hA2
    · have hA2 : A ^ 2 = 16 := by linarith
      have hA_cases : A = 4 ∨ A = -4 := by
        have hf : (A - 4) * (A + 4) = 0 := by linear_combination hA2
        rcases mul_eq_zero.mp hf with h | h <;> [left; right] <;> linarith
      rcases hA_cases with rfl | rfl <;> rcases hs with rfl | rfl <;>
        (simp only [u₂, v₂] at hsolve; omega)
    · exfalso
      have hA2 : A ^ 2 = 13 := by linarith
      have hlo : -3 ≤ A := by nlinarith
      have hhi : A ≤ 3 := by nlinarith
      interval_cases A <;> norm_num at hA2
    · have hA2 : A ^ 2 = 4 := by linarith
      have hA_cases : A = 2 ∨ A = -2 := by
        have hf : (A - 2) * (A + 2) = 0 := by linear_combination hA2
        rcases mul_eq_zero.mp hf with h | h <;> [left; right] <;> linarith
      exfalso
      obtain ⟨t, ht⟩ := hdiv3
      have h3x : (3 : ℤ) ∣ (x : ℤ) := by
        rcases hA_cases with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [u₂, v₂] at hsolve
        · exact ⟨t + (y : ℤ), by omega⟩
        · exact ⟨-t + (y : ℤ), by omega⟩
        · exact ⟨t - (y : ℤ), by omega⟩
        · exact ⟨-t - (y : ℤ), by omega⟩
      exact hx3 (Int.natCast_dvd_natCast.mp h3x)
  rcases hq_prime_int.dvd_or_dvd hq_dvd_prod with hminus | hplus
  · exact hcase (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hminus)
  · exact hcase 1 (Or.inl rfl) (by simpa using hplus)

/-- Euler-Gauss Cubic Reciprocity for 2: if `q ≥ 7` is prime and `q = x^2 + 27 * y^2`,
then `(2 : ZMod q) ^ ((q - 1) / 3) = 1`. -/
theorem two_pow_cubic_of_sq_add_27 {q x y : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hrep : q = x ^ 2 + 27 * y ^ 2) :
    (2 : ZMod q) ^ ((q - 1) / 3) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hx3 : ¬ 3 ∣ x := by
    intro h3
    have h3q : 3 ∣ q := by
      obtain ⟨t, rfl⟩ := h3
      exact ⟨3 * t ^ 2 + 9 * y ^ 2, by rw [hrep]; ring⟩
    rcases hq.eq_one_or_self_of_dvd 3 h3q with h1 | hself <;> omega
  have hmod3 : q % 3 = 1 := by
    have : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with hx | hx
    · have : (x ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hx]
      omega
    · have : (x ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hx]
      omega
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hmod6 : q % 6 = 1 := by
    have : q % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  obtain ⟨ζ, hζ1, hζ3⟩ := exists_prim_cube_root hq hmod3
  set J : ℤ × ℤ := ∑ a : ZMod q, mulE (cubicChar ζ a) (cubicChar ζ (1 - a))
  have hnorm : J.1 ^ 2 - J.1 * J.2 + J.2 ^ 2 = (q : ℤ) :=
    jacobi_cubic_norm hq hmod6 hζ1 hζ3
  have hmod2 : 2 ∣ (J.2 - (cubicChar ζ 2).2) := jacobi_cubic_mod_two hq hmod6 hζ1 hζ3
  have hdiv3 : 3 ∣ J.2 := jacobi_cubic_mod_three hq hmod6 hζ1 hζ3
  have h4q1 : (2 * J.1 - J.2) ^ 2 + 3 * J.2 ^ 2 = 4 * (q : ℤ) := by
    linear_combination 4 * hnorm
  have h2_dvd_v1 : 2 ∣ J.2 := two_dvd_v_of_four_q_rep hq hq7 hx3 hdiv3 h4q1 hrep
  have h2_dvd_chi2 : 2 ∣ (cubicChar ζ 2).2 := by
    have : (cubicChar ζ 2).2 = J.2 - (J.2 - (cubicChar ζ 2).2) := by ring
    rw [this]
    exact dvd_sub h2_dvd_v1 hmod2
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0)
    omega
  by_contra hne
  simp only [cubicChar, h2ne, hne, ↓reduceIte] at h2_dvd_chi2
  split_ifs at h2_dvd_chi2 <;> norm_num at h2_dvd_chi2

/-- Gauss Biquadratic Reciprocity for 2 (1828): if `q` is an odd prime and `q = a^2 + 64 * c^2`,
then `(2 : ZMod q) ^ ((q - 1) / 4) = 1`. -/
theorem two_pow_quartic_of_sq_add_64 {q a c : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hrep : q = a ^ 2 + 64 * c ^ 2) :
    (2 : ZMod q) ^ ((q - 1) / 4) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have ha_odd : Odd a := by
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have ha2 : a % 2 = 1 := by
      have hsq2 : (a ^ 2) % 2 = 1 := by omega
      rw [sq, Nat.mul_mod] at hsq2
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · simp [h0] at hsq2
      · exact h1
    exact Nat.odd_iff.mpr ha2
  have ha_pos : 0 < a := by obtain ⟨t, ht⟩ := ha_odd; omega
  have hc_pos : 0 < c := by
    by_contra hc0
    have : c = 0 := by omega
    rw [this] at hrep
    have hsq : q = a * a := by rw [hrep]; ring
    rcases hq.eq_one_or_self_of_dvd a ⟨a, hsq⟩ with h1 | hself
    · rw [h1] at hsq; omega
    · rw [hself] at hsq; nlinarith
  set b : ℕ := 8 * c
  have hq_ab : q = a ^ 2 + b ^ 2 := by rw [hrep]; simp only [b]; ring
  have hq_mod8 : q % 8 = 1 := by
    obtain ⟨t, rfl⟩ := ha_odd
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have hev : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
    obtain ⟨u, hu⟩ := hev
    omega
  have hq_mod4 : q % 4 = 1 := by omega
  have hcop_ab : Nat.Coprime a b := by
    by_contra hnc
    set g := Nat.gcd a b
    have hg1 : 1 < g := by
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
      have : g ≠ 1 := hnc
      omega
    have hg2 : g ^ 2 ∣ q := by
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
      refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
      calc q = a ^ 2 + b ^ 2 := hq_ab
        _ = (g * a') ^ 2 + (g * b') ^ 2 := by rw [← ha', ← hb']
        _ = g ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
    have hg_dvd : g ∣ q := dvd_trans (dvd_pow_self g (by decide)) hg2
    rcases hq.eq_one_or_self_of_dvd g hg_dvd with h1 | hself
    · omega
    · rw [hself] at hg2
      have := Nat.le_of_dvd hq.pos hg2
      nlinarith [hq.two_le]
  have hb_lt_q : b < q := by nlinarith
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff b q).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set s : ZMod q := -(a : ZMod q) * (b : ZMod q)⁻¹
  have hs2 : s ^ 2 = -1 := by
    have hab0 : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod q) = 0 := by
        rw [← hq_ab, ZMod.natCast_self]
      push_cast at this
      exact this
    simp only [s]
    field_simp [hb_ne]
    linear_combination hab0
  have htwo_eq : (2 : ZMod q) = (-s) * (1 + s) ^ 2 := by
    linear_combination (2 + s) * hs2
  have hpow_split : (2 : ZMod q) ^ ((q - 1) / 4) =
      (-s) ^ ((q - 1) / 4) * (1 + s) ^ ((q - 1) / 2) := by
    rw [htwo_eq, mul_pow, ← pow_mul]
    congr 2
    omega
  have hfac1 : (-s) ^ ((q - 1) / 4) = (-1 : ZMod q) ^ ((q - 1) / 8) := by
    have hdiv : (q - 1) / 4 = 2 * ((q - 1) / 8) := by omega
    rw [hdiv, pow_mul, neg_sq, hs2]
  have h1s : (1 : ZMod q) + s = (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) * (b : ZMod q)⁻¹ := by
    simp only [s]
    push_cast
    field_simp [hb_ne]
    ring
  have hhalf : q / 2 = (q - 1) / 2 := by omega
  have hleg_b : (b : ZMod q) ^ ((q - 1) / 2) = 1 := by
    have hcast : ((legendreSym q (b : ℤ) : ℤ) : ZMod q) = (b : ZMod q) ^ ((q - 1) / 2) := by
      rw [← hhalf, legendreSym.eq_pow]; simp
    rw [← hcast]
    have hjb : jacobiSym (b : ℤ) q = 1 := by
      obtain ⟨e, m, hm_odd, hb_eq⟩ : ∃ e m : ℕ, Odd m ∧ b = 2 ^ e * m := by
        refine ⟨b.factorization 2, b / 2 ^ (b.factorization 2), ?_, ?_⟩
        · have hb0 : b ≠ 0 := by omega
          have hnot2 : ¬ 2 ∣ b / 2 ^ (b.factorization 2) := Nat.not_dvd_ordCompl Nat.prime_two hb0
          exact Nat.odd_iff.mpr (by omega)
        · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b 2)).symm
      rw [hb_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left]
      have h2q : jacobiSym 2 q = 1 := by
        have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
        rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq_mod8, hq2]
      rw [h2q, one_pow, one_mul]
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq_mod4]
      have hmod_m : (q : ℤ) % (m : ℤ) = ((a : ℤ) ^ 2) % (m : ℤ) := by
        have h1 : (q : ℤ) = (a : ℤ) ^ 2 + (2 ^ e : ℤ) ^ 2 * (m : ℤ) ^ 2 := by
          have : q = a ^ 2 + (2 ^ e * m) ^ 2 := by rw [← hb_eq]; exact hq_ab
          exact_mod_cast (by rw [this]; ring : q = a ^ 2 + (2 ^ e) ^ 2 * m ^ 2)
        rw [h1]
        have : (a : ℤ) ^ 2 + (2 ^ e : ℤ) ^ 2 * (m : ℤ) ^ 2 =
            (a : ℤ) ^ 2 + (m : ℤ) * ((2 ^ e : ℤ) ^ 2 * (m : ℤ)) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left (q : ℤ) m, hmod_m, ← jacobiSym.mod_left, jacobiSym.pow_left]
      have hcop_am : Nat.Coprime a m := hcop_ab.coprime_dvd_right ⟨2 ^ e, by rw [hb_eq]; ring⟩
      have hj_ne : jacobiSym (a : ℤ) m ≠ 0 := by
        intro h0
        have := (jacobiSym.eq_zero_iff (a := (a : ℤ)) (b := m)).mp h0
        have hcop_z : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_am
        have hgcd : Int.gcd (a : ℤ) (m : ℤ) = 1 := by simpa using hcop_am
        rw [hgcd] at this
        exact absurd this.2 (by decide)
      rcases jacobiSym.trichotomy (a : ℤ) m with h | h | h
      · exact absurd h hj_ne
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hleg_eq : legendreSym q (b : ℤ) = jacobiSym (b : ℤ) q :=
      jacobiSym.legendreSym.to_jacobiSym q (b : ℤ)
    rw [hleg_eq, hjb]
    simp
  have hleg_ba : (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) ^ ((q - 1) / 2) =
      (-1 : ZMod q) ^ ((q - 1) / 8) := by
    set d : ℕ := if a ≤ b then b - a else a - b
    have hd_odd : Odd d := by
      have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
      have hb2 : b % 2 = 0 := by simp only [b]; omega
      simp only [d]
      split_ifs <;> exact Nat.odd_iff.mpr (by omega)
    have hd_sq : (d : ℤ) ^ 2 = ((b : ℤ) - (a : ℤ)) ^ 2 := by
      simp only [d]
      split_ifs with h
      · rw [Nat.cast_sub h]
      · rw [Nat.cast_sub (by omega)]; ring
    have hd_pow : (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) ^ ((q - 1) / 2) =
        ((d : ℤ) : ZMod q) ^ ((q - 1) / 2) := by
      have heven : Even ((q - 1) / 2) := ⟨(q - 1) / 4, by omega⟩
      by_cases h : a ≤ b
      · have : (d : ℤ) = (b : ℤ) - (a : ℤ) := by simp only [d, if_pos h]; exact Nat.cast_sub h
        rw [this]
      · have : (d : ℤ) = -((b : ℤ) - (a : ℤ)) := by
          simp only [d, if_neg h]; rw [Nat.cast_sub (by omega)]; ring
        rw [this, Int.cast_neg, heven.neg_pow]
    rw [hd_pow]
    have hcast : ((legendreSym q (d : ℤ) : ℤ) : ZMod q) = ((d : ℤ) : ZMod q) ^ ((q - 1) / 2) := by
      rw [← hhalf, legendreSym.eq_pow]
    rw [← hcast]
    have hjd : jacobiSym (d : ℤ) q = jacobiSym 2 d := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hd_odd hq_mod4]
      have h2d_mul : jacobiSym 2 d * jacobiSym (q : ℤ) d = 1 := by
        rw [← jacobiSym.mul_left]
        have h2q : (2 : ℤ) * (q : ℤ) = ((a : ℤ) + (b : ℤ)) ^ 2 + (d : ℤ) ^ 2 := by
          have hq_z : (q : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hq_ab
          linear_combination 2 * hq_z - hd_sq
        have hmod_d : ((2 : ℤ) * (q : ℤ)) % (d : ℤ) = (((a : ℤ) + (b : ℤ)) ^ 2) % (d : ℤ) := by
          rw [h2q, sq (d : ℤ), Int.add_mul_emod_self_left]
        rw [jacobiSym.mod_left ((2 : ℤ) * (q : ℤ)) d, hmod_d, ← jacobiSym.mod_left, jacobiSym.pow_left]
        have hcop_sum : Nat.Coprime (a + b) d := by
          by_contra hnc
          set g := Nat.gcd (a + b) d
          have hg1 : 1 < g := by
            have hg0 : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
            have : g ≠ 1 := hnc
            omega
          have hgd : g ∣ d := Nat.gcd_dvd_right _ _
          have hgs : g ∣ a + b := Nat.gcd_dvd_left _ _
          have hg_odd : Odd g := hd_odd.of_dvd_nat hgd
          have hg_2a : g ∣ 2 * a := by
            simp only [d] at hgd
            split_ifs at hgd with h
            · have : 2 * a = (a + b) - (b - a) := by omega
              rw [this]; exact Nat.dvd_sub hgs hgd
            · have : 2 * a = (a + b) + (a - b) := by omega
              rw [this]; exact dvd_add hgs hgd
          have hg_2b : g ∣ 2 * b := by
            simp only [d] at hgd
            split_ifs at hgd with h
            · have : 2 * b = (a + b) + (b - a) := by omega
              rw [this]; exact dvd_add hgs hgd
            · have : 2 * b = (a + b) - (a - b) := by omega
              rw [this]; exact Nat.dvd_sub hgs hgd
          have hg_cop2 : Nat.Coprime g 2 := Nat.coprime_two_right.mpr hg_odd
          have hga : g ∣ a := hg_cop2.dvd_of_dvd_mul_left hg_2a
          have hgb : g ∣ b := hg_cop2.dvd_of_dvd_mul_left hg_2b
          have hg_ab : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
          rw [hcop_ab] at hg_ab
          have := Nat.le_of_dvd (by decide) hg_ab
          omega
        have hj_ne : jacobiSym ((a : ℤ) + (b : ℤ)) d ≠ 0 := by
          intro h0
          have := (jacobiSym.eq_zero_iff (a := ((a : ℤ) + (b : ℤ))) (b := d)).mp h0
          have hgcd : Int.gcd ((a : ℤ) + (b : ℤ)) (d : ℤ) = 1 := by
            rw [show ((a : ℤ) + (b : ℤ)) = ((a + b : ℕ) : ℤ) by push_cast; rfl,
              Int.gcd_natCast_natCast]
            exact hcop_sum
          rw [hgcd] at this
          exact absurd this.2 (by decide)
        rcases jacobiSym.trichotomy ((a : ℤ) + (b : ℤ)) d with h | h | h
        · exact absurd h hj_ne
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hj2_sq : jacobiSym 2 d * jacobiSym 2 d = 1 := by
        rw [jacobiSym.at_two hd_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd_odd
        have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [h, hd2]
      calc jacobiSym (q : ℤ) d = (jacobiSym 2 d * jacobiSym 2 d) * jacobiSym (q : ℤ) d := by
            rw [hj2_sq, one_mul]
        _ = jacobiSym 2 d * (jacobiSym 2 d * jacobiSym (q : ℤ) d) := by ring
        _ = jacobiSym 2 d := by rw [h2d_mul, mul_one]
    have hleg_eq : legendreSym q (d : ℤ) = jacobiSym (d : ℤ) q :=
      jacobiSym.legendreSym.to_jacobiSym q (d : ℤ)
    rw [hleg_eq, hjd, jacobiSym.at_two hd_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    -- Compare `d % 8` with `(q - 1) / 8 % 2`: since `b = 8c`, `d ≡ ±a (mod 8)` and `q = a^2 + 64 c^2`!
    have ha_mod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      have := Nat.odd_iff.mp ha_odd; omega
    have hq_parity : (q - 1) / 8 % 2 = if a % 8 = 1 ∨ a % 8 = 7 then 0 else 1 := by
      have hq16 : q % 16 = (a ^ 2) % 16 := by
        rw [hrep]; omega
      have ha16 : (a ^ 2) % 16 = if a % 8 = 1 ∨ a % 8 = 7 then 1 else 9 := by
        have h : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 7 ∨
            a % 16 = 9 ∨ a % 16 = 11 ∨ a % 16 = 13 ∨ a % 16 = 15 := by
          have := Nat.odd_iff.mp ha_odd; omega
        rcases h with h | h | h | h | h | h | h | h
        · have h8 : a % 8 = 1 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 3 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 5 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 7 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 1 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 3 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 5 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 7 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
      split_ifs at ha16 ⊢ <;> omega
    have hd_mod8 : (d % 8 = 1 ∨ d % 8 = 7) ↔ (a % 8 = 1 ∨ a % 8 = 7) := by
      simp only [d, b]
      split_ifs <;> omega
    have hd_cases : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
      have := Nat.odd_iff.mp hd_odd; omega
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd_odd
    rcases ha_mod8 with ha1 | ha3 | ha5 | ha7
    · have hq0 : (q - 1) / 8 % 2 = 0 := by rw [hq_parity]; simp [ha1]
      have hd17 : d % 8 = 1 ∨ d % 8 = 7 := hd_mod8.mpr (Or.inl ha1)
      have hev : Even ((q - 1) / 8) := Nat.even_iff.mpr hq0
      rw [hev.neg_one_pow]
      rcases hd17 with h | h <;> simp [h, hd2]
    · have hq1 : (q - 1) / 8 % 2 = 1 := by rw [hq_parity]; simp [ha3]
      have hd35 : d % 8 = 3 ∨ d % 8 = 5 := by
        have hnot : ¬ (d % 8 = 1 ∨ d % 8 = 7) := mt hd_mod8.mp (by omega)
        omega
      have hod : Odd ((q - 1) / 8) := Nat.odd_iff.mpr hq1
      rw [hod.neg_one_pow]
      rcases hd35 with h | h <;> simp [h, hd2]
    · have hq1 : (q - 1) / 8 % 2 = 1 := by rw [hq_parity]; simp [ha5]
      have hd35 : d % 8 = 3 ∨ d % 8 = 5 := by
        have hnot : ¬ (d % 8 = 1 ∨ d % 8 = 7) := mt hd_mod8.mp (by omega)
        omega
      have hod : Odd ((q - 1) / 8) := Nat.odd_iff.mpr hq1
      rw [hod.neg_one_pow]
      rcases hd35 with h | h <;> simp [h, hd2]
    · have hq0 : (q - 1) / 8 % 2 = 0 := by rw [hq_parity]; simp [ha7]
      have hd17 : d % 8 = 1 ∨ d % 8 = 7 := hd_mod8.mpr (Or.inr ha7)
      have hev : Even ((q - 1) / 8) := Nat.even_iff.mpr hq0
      rw [hev.neg_one_pow]
      rcases hd17 with h | h <;> simp [h, hd2]
  rw [hpow_split, hfac1, h1s, mul_pow, inv_pow, hleg_b, inv_one, mul_one, hleg_ba, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

lemma two_pow_add_one_gt_twentyfour_mul_add_three {p : ℕ} (hp11 : 11 ≤ p) :
    24 * p + 6 ≤ 2 ^ p + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp11
  clear hp11
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (11 + (m + 1)) = 2 * 2 ^ (11 + m) := by ring
    omega

end MersenneReciprocityH2

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R4.H2 := by
  intro p hp hp11 _hnsg h13 h17 h19 h31 hrec
  have hns : ¬ Mersenne.Nat.IsSpecialForm p :=
    not_isSpecialForm_of_mod48 hp hp11 h13 h17 h19 h31
  have hbound := MersenneReciprocityH2.two_pow_add_one_gt_twentyfour_mul_add_three hp11
  rcases hrec with ⟨hq, x, y, hrep⟩ | ⟨hq, a, c, hrep⟩
  · have hpow := MersenneReciprocityH2.two_pow_cubic_of_sq_add_27 hq (by omega) hrep
    have hdiv : (6 * p + 1 - 1) / 3 = 2 * p := by omega
    rw [hdiv] at hpow
    exact nmc_of_not_special_of_cunningham_factor hp hp11 hns hq (by omega) (by omega) hpow
  · have hpow := MersenneReciprocityH2.two_pow_quartic_of_sq_add_64 hq (by omega) hrep
    have hdiv : (8 * p + 1 - 1) / 4 = 2 * p := by omega
    rw [hdiv] at hpow
    exact nmc_of_not_special_of_cunningham_factor hp hp11 hns hq (by omega) (by omega) hpow
