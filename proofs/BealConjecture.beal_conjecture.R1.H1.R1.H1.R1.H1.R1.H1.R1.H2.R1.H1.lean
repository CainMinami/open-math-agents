import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace Sparks4SG2




set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma geom_sum2_mul_int (x y : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * (x - y) = x ^ n - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, add_mul]
      have h1 : ∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m + 1 - i) =
          (∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)) * y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
        rw [mul_assoc, ← pow_succ, show m - i + 1 = m + 1 - i by omega]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [h1, mul_right_comm, ih, Nat.sub_self, pow_zero, mul_one]
      ring

def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * powMod b e m) % m

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp [powMod, ih, pow_succ', Nat.mul_mod]

def hasOddDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasOddDivFrom n (d + 2) fuel

def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else !hasOddDivFrom n 3 90

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma hasOddDivFrom_false_imp {n d fuel : ℕ} (hd_odd : d % 2 = 1)
    (h : hasOddDivFrom n d fuel = false)
    (hfuel : ∀ k, d ≤ k → k * k ≤ n → k < d + 2 * fuel) :
    ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk _ hk2
    have := hfuel k hdk hk2
    omega
  | succ fuel ih =>
    unfold hasOddDivFrom at h
    split_ifs at h with h1 h2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hkodd hk2
      rcases eq_or_lt_of_le hdk with rfl | hlt
      · intro hdvd
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (by omega) h (fun j hj1 hj2 => by have := hfuel j (by omega) hj2; omega) k (by omega) hkodd hk2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma hasOddDivFrom_true_imp {n d fuel : ℕ} (hd : 2 ≤ d) (h : hasOddDivFrom n d fuel = true) :
    ∃ k, 2 ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [hasOddDivFrom] at h
  | succ fuel ih =>
    unfold hasOddDivFrom at h
    split_ifs at h with h1 h2
    · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero (by simpa using h2)⟩
    · exact ih (by omega) h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma isPrimeB_true_iff {n : ℕ} (hn : n < 30000) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  constructor
  · intro h
    by_cases hlt : n < 2
    · simp [hlt] at h
    · by_cases h2 : n = 2
      · subst h2; exact Nat.prime_two
      · by_cases hev : n % 2 = 0
        · simp [hlt, h2, hev] at h
        · simp only [hlt, ↓reduceIte, beq_iff_eq, h2, hev, Bool.not_eq_true'] at h
          rw [Nat.prime_def_lt']
          have hfuel : ∀ j, 3 ≤ j → j * j ≤ n → j < 3 + 2 * 90 := by
            intro j _ hj2; nlinarith
          have hnodvd : ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n := by
            intro k hk2 hksq hdvd
            by_cases hk2_ev : k % 2 = 0
            · have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hk2_ev) hdvd
              have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd this
              omega
            · exact hasOddDivFrom_false_imp (by omega) h hfuel k (by omega) (by omega) hksq hdvd
          refine ⟨by omega, fun k hk1 hk2 hdvd => ?_⟩
          by_cases hsq : k * k ≤ n
          · exact hnodvd k hk1 hsq hdvd
          · have hq : n / k * k = n := Nat.div_mul_cancel hdvd
            have hq2 : 2 ≤ n / k := by
              by_contra hlt2
              have : n / k ≤ 1 := by omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
              · rw [h0, zero_mul] at hq; omega
              · rw [h1, one_mul] at hq; omega
            have hqsq : (n / k) * (n / k) ≤ n := by nlinarith
            exact hnodvd (n / k) hq2 hqsq (Nat.div_dvd_of_dvd hdvd)
  · intro hp
    have hge : ¬ n < 2 := by have := hp.two_le; omega
    by_cases h2 : n = 2
    · subst h2; simp
    · have hev : n % 2 ≠ 0 := by
        intro h0
        have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hself <;> omega
      simp only [hge, ↓reduceIte, beq_iff_eq, h2, hev, Bool.not_eq_true']
      by_contra hne
      have ht : hasOddDivFrom n 3 90 = true := by
        cases h : hasOddDivFrom n 3 90 <;> simp_all
      obtain ⟨k, hk2, hksq, hdvd⟩ := hasOddDivFrom_true_imp (by omega) ht
      have hklt : k < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hself <;> omega

def checkSG (p k q g : ℕ) : Bool :=
  (q == 2 * k * p + 1) &&
  (q < 30000) &&
  isPrimeB q &&
  (0 < k) &&
  (powMod g (2 * k) q == 1) &&
  ((List.range' 1 (2 * k - 1)).all fun d => powMod g d q != 1) &&
  ((List.range (2 * k)).all fun i => powMod ((powMod g i q + 1) % q) (2 * k) q != 1) &&
  (powMod p (2 * k) q != 1)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma zmod_eq_one_of_powMod {q a e : ℕ} (h : powMod a e q = 1) :
    ((a : ZMod q) ^ e) = 1 := by
  rw [powMod_eq] at h
  have : ((a ^ e % q : ℕ) : ZMod q) = (1 : ZMod q) := by rw [h]; simp
  simpa [ZMod.natCast_mod] using this

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma zmod_ne_one_of_powMod {q a e : ℕ} (hq : 1 < q) (h : powMod a e q ≠ 1) :
    ((a : ZMod q) ^ e) ≠ 1 := by
  rw [powMod_eq] at h
  intro heq
  have hcast : ((a ^ e : ℕ) : ZMod q) = (1 : ZMod q) := by simpa using heq
  have h1 := congrArg ZMod.val hcast
  have : NeZero q := ⟨by omega⟩
  have h2 : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [ZMod.val_natCast, h2] at h1
  exact h h1

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sg1_of_gen {q m : ℕ} [Fact q.Prime] (hm : 0 < m) (g : ZMod q)
    (hg_pow : g ^ m = 1)
    (hg_ord : ∀ d : ℕ, 1 ≤ d → d < m → g ^ d ≠ 1)
    (hsg : ∀ i : ℕ, i < m → (g ^ i + 1) ^ m ≠ 1) :
    ∀ u : ZMod q, u ^ m = 1 → (u + 1) ^ m ≠ 1 := by
  intro u hu
  let P : Polynomial (ZMod q) := Polynomial.X ^ m - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff m = 0 := by rw [h0]; simp
    have hc1 : P.coeff m = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, Nat.ne_of_gt hm]
    rw [hc1] at hc
    exact one_ne_zero hc
  have hP_deg : P.natDegree ≤ m := by
    calc P.natDegree ≤ max (Polynomial.X ^ m : Polynomial (ZMod q)).natDegree (1 : Polynomial (ZMod q)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max m 0 := by simp
      _ = m := by simp
  have hcard_le : P.roots.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  let S : Finset (ZMod q) := (Finset.range m).image (fun i => g ^ i)
  have hS_inj : Set.InjOn (fun i => g ^ i) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hlt_contra : ∀ a b : ℕ, a < b → b < m → g ^ a = g ^ b → False := by
      intro a b hab hbm heq
      have hg_ne : g ≠ 0 := by
        intro h0
        rw [h0, zero_pow (Nat.ne_of_gt hm)] at hg_pow
        exact zero_ne_one hg_pow
      have hpow : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab), mul_one]
        exact heq.symm
      have h1 : g ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a hg_ne) hpow
      exact hg_ord (b - a) (by omega) (by omega) h1
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_contra i j hlt hj)
    · rfl
    · exact absurd hij.symm (hlt_contra j i hgt hi)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm i m, pow_mul, hg_pow, one_pow, sub_self]
  have hS_eq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; exact hcard_le)
  have hu_mem : u ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hu]
  rw [← hS_eq] at hu_mem
  rcases Finset.mem_image.mp hu_mem with ⟨i, hi, rfl⟩
  exact hsg i (Finset.mem_range.mp hi)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sg_xyz_zero {p k q : ℕ} [Fact q.Prime] (hp : Odd p) (hq : q = 2 * k * p + 1)
    (hsg1 : ∀ u : ZMod q, u ^ (2 * k) = 1 → (u + 1) ^ (2 * k) ≠ 1)
    {α β γ : ZMod q} (heq : α ^ p + β ^ p = γ ^ p) :
    α = 0 ∨ β = 0 ∨ γ = 0 := by
  by_contra h
  push Not at h
  obtain ⟨hα, hβ, hγ⟩ := h
  have hflt : ∀ z : ZMod q, z ≠ 0 → (z ^ p) ^ (2 * k) = 1 := by
    intro z hz
    rw [← pow_mul, mul_comm p (2 * k)]
    have hq1 : 2 * k * p = q - 1 := by omega
    rw [hq1]
    exact ZMod.pow_card_sub_one_eq_one hz
  let u : ZMod q := (-(α / γ)) ^ p
  have hu_ne : -(α / γ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα hγ)
  have hu1 : u ^ (2 * k) = 1 := hflt _ hu_ne
  have hu_add : u + 1 = (β / γ) ^ p := by
    have hodd : (-(α / γ)) ^ p = -((α / γ) ^ p) := hp.neg_pow _
    rw [show u = (-(α / γ)) ^ p from rfl, hodd, div_pow, div_pow]
    have hγp : γ ^ p ≠ 0 := pow_ne_zero p hγ
    field_simp [hγp]
    linear_combination -heq
  have hu2 : (u + 1) ^ (2 * k) = 1 := by
    rw [hu_add]
    exact hflt _ (div_ne_zero hβ hγ)
  exact hsg1 u hu1 hu2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sg_contra {p k q g a b c s t u x v y : ℕ}
    (hcheck : checkSG p k q g = true)
    (hp_odd : Odd p) (hp_pos : 0 < p)
    (hba : b < a) (hac : a < c)
    (hab_cop : a.Coprime b) (hac_cop : a.Coprime c) (hbc_cop : b.Coprime c)
    (hs : a + b = s ^ p) (hc : c = s * t)
    (hu : c - a = u ^ p) (hb_ux : b = u * x)
    (hv : c - b = v ^ p) (ha_vy : a = v * y)
    (heq : a ^ p + b ^ p = c ^ p) : False := by
  unfold checkSG at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨hq_eq, hq_lt⟩, hq_primeB⟩, hk_pos⟩, hg_pow⟩, hg_ord⟩, hsg⟩, hp_pow⟩ := hcheck
  have hq_prime : q.Prime := (isPrimeB_true_iff hq_lt).mp hq_primeB
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_gt1 : 1 < q := hq_prime.one_lt
  have hsg1 : ∀ z : ZMod q, z ^ (2 * k) = 1 → (z + 1) ^ (2 * k) ≠ 1 := by
    apply sg1_of_gen (by omega) (g : ZMod q)
    · exact zmod_eq_one_of_powMod hg_pow
    · intro d hd1 hd2
      have hmem : d ∈ List.range' 1 (2 * k - 1) := by
        rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩
      exact zmod_ne_one_of_powMod hq_gt1 (hg_ord d hmem)
    · intro i hi
      have hmem : i ∈ List.range (2 * k) := List.mem_range.mpr hi
      have hne := zmod_ne_one_of_powMod hq_gt1 (hsg i hmem)
      have hcast : (((powMod g i q + 1) % q : ℕ) : ZMod q) = (g : ZMod q) ^ i + 1 := by
        rw [ZMod.natCast_mod, Nat.cast_add, powMod_eq, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
      simpa [hcast] using hne
  have hp_not_pow : ∀ w : ZMod q, w ^ p ≠ (p : ZMod q) := by
    intro w hw
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have : q ≤ p := Nat.le_of_dvd hp_pos hdvd
      nlinarith
    have hw_ne0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hp_pos)] at hw
      exact hp_ne0 hw.symm
    have h1 : (p : ZMod q) ^ (2 * k) = 1 := by
      rw [← hw, ← pow_mul, mul_comm p (2 * k)]
      have hq1 : 2 * k * p = q - 1 := by omega
      rw [hq1]
      exact ZMod.pow_card_sub_one_eq_one hw_ne0
    exact zmod_ne_one_of_powMod hq_gt1 hp_pow h1
  have hcop_ne : ∀ {m n : ℕ}, m.Coprime n → (m : ZMod q) = 0 → (n : ZMod q) ≠ 0 := by
    intro m n hcop hm hn
    rw [ZMod.natCast_eq_zero_iff] at hm hn
    have : q ∣ Nat.gcd m n := Nat.dvd_gcd hm hn
    rw [hcop.gcd_eq_one] at this
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq_gt1 this
  have h_even_sub : Even (p - 1) := by
    rcases hp_odd with ⟨r, rfl⟩
    exact ⟨r, by omega⟩
  have hcast_eq : (a : ZMod q) ^ p + (b : ZMod q) ^ p = (c : ZMod q) ^ p := by
    simpa using congrArg (Nat.cast : ℕ → ZMod q) heq
  have hcast_s : (a : ZMod q) + (b : ZMod q) = (s : ZMod q) ^ p := by
    simpa using congrArg (Nat.cast : ℕ → ZMod q) hs
  have hcast_u : (c : ZMod q) - (a : ZMod q) = (u : ZMod q) ^ p := by
    have h1 : (c : ZMod q) = (a : ZMod q) + (u : ZMod q) ^ p := by
      simpa using congrArg (Nat.cast : ℕ → ZMod q) (show c = a + u ^ p by omega)
    linear_combination h1
  have hcast_v : (c : ZMod q) - (b : ZMod q) = (v : ZMod q) ^ p := by
    have h1 : (c : ZMod q) = (b : ZMod q) + (v : ZMod q) ^ p := by
      simpa using congrArg (Nat.cast : ℕ → ZMod q) (show c = b + v ^ p by omega)
    linear_combination h1
  rcases sg_xyz_zero hp_odd hq_eq hsg1 hcast_eq with ha0 | hb0 | hc0
  · -- Case a ≡ 0 (mod q)
    have hb_ne : (b : ZMod q) ≠ 0 := hcop_ne hab_cop ha0
    have hc_ne : (c : ZMod q) ≠ 0 := hcop_ne hac_cop ha0
    have hs_eq : (s : ZMod q) ^ p = (b : ZMod q) := by linear_combination -hcast_s + ha0
    have hu_eq : (u : ZMod q) ^ p = (c : ZMod q) := by linear_combination -hcast_u - ha0
    have hsum : (s : ZMod q) ^ p + (v : ZMod q) ^ p = (u : ZMod q) ^ p := by
      linear_combination hs_eq + (-hcast_v) - hu_eq
    have hv0 : (v : ZMod q) = 0 := by
      rcases sg_xyz_zero hp_odd hq_eq hsg1 hsum with h | h | h
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hs_eq; exact absurd hs_eq.symm hb_ne
      · exact h
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hu_eq; exact absurd hu_eq.symm hc_ne
    have hcb : (c : ZMod q) = (b : ZMod q) := by
      rw [hv0, zero_pow (Nat.ne_of_gt hp_pos)] at hcast_v
      exact sub_eq_zero.mp hcast_v
    have hZ : (y : ℤ) ^ p * ((c : ℤ) - (b : ℤ)) =
        (∑ i ∈ Finset.range p, (c : ℤ) ^ i * (b : ℤ) ^ (p - 1 - i)) * ((c : ℤ) - (b : ℤ)) := by
      have hvZ : (c : ℤ) - (b : ℤ) = (v : ℤ) ^ p := by
        have h1 : (c : ℤ) = (b : ℤ) + (v : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) (show c = b + v ^ p by omega)
        linarith
      have haZ : (a : ℤ) ^ p = (c : ℤ) ^ p - (b : ℤ) ^ p := by
        have h1 : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) heq
        linarith
      have hayZ : (a : ℤ) = (v : ℤ) * (y : ℤ) := by
        simpa using congrArg (Nat.cast : ℕ → ℤ) ha_vy
      rw [geom_sum2_mul_int, hvZ, mul_comm ((y : ℤ) ^ p), ← mul_pow, ← hayZ, haZ]
    have hcb_ne : (c : ℤ) - (b : ℤ) ≠ 0 := by omega
    have hyZ : (y : ℤ) ^ p = ∑ i ∈ Finset.range p, (c : ℤ) ^ i * (b : ℤ) ^ (p - 1 - i) :=
      mul_right_cancel₀ hcb_ne hZ
    have hyQ : (y : ZMod q) ^ p = (p : ZMod q) * (b : ZMod q) ^ (p - 1) := by
      have h1 := congrArg (Int.castRingHom (ZMod q)) hyZ
      simp only [map_pow, map_sum, map_mul, Int.cast_natCast, eq_intCast] at h1
      rw [h1]
      have hsum2 : ∑ i ∈ Finset.range p, (c : ZMod q) ^ i * (b : ZMod q) ^ (p - 1 - i) =
          ∑ _i ∈ Finset.range p, (b : ZMod q) ^ (p - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
        rw [hcb, ← pow_add, Nat.add_sub_cancel' hi']
      rw [hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs_ne : (s : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow (Nat.ne_of_gt hp_pos)] at hs_eq; exact hb_ne hs_eq.symm
    have hw : ((y : ZMod q) / (s : ZMod q) ^ (p - 1)) ^ p = (p : ZMod q) := by
      rw [div_pow, hyQ, ← hs_eq, ← pow_mul, mul_comm p (p - 1), pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero p (pow_ne_zero (p - 1) hs_ne))
    exact hp_not_pow _ hw
  · -- Case b ≡ 0 (mod q)
    have ha_ne : (a : ZMod q) ≠ 0 := hcop_ne hab_cop.symm hb0
    have hc_ne : (c : ZMod q) ≠ 0 := hcop_ne hbc_cop hb0
    have hs_eq : (s : ZMod q) ^ p = (a : ZMod q) := by linear_combination -hcast_s + hb0
    have hv_eq : (v : ZMod q) ^ p = (c : ZMod q) := by linear_combination -hcast_v - hb0
    have hsum : (s : ZMod q) ^ p + (u : ZMod q) ^ p = (v : ZMod q) ^ p := by
      linear_combination hs_eq + (-hcast_u) - hv_eq
    have hu0 : (u : ZMod q) = 0 := by
      rcases sg_xyz_zero hp_odd hq_eq hsg1 hsum with h | h | h
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hs_eq; exact absurd hs_eq.symm ha_ne
      · exact h
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hv_eq; exact absurd hv_eq.symm hc_ne
    have hca : (c : ZMod q) = (a : ZMod q) := by
      rw [hu0, zero_pow (Nat.ne_of_gt hp_pos)] at hcast_u
      exact sub_eq_zero.mp hcast_u
    have hZ : (x : ℤ) ^ p * ((c : ℤ) - (a : ℤ)) =
        (∑ i ∈ Finset.range p, (c : ℤ) ^ i * (a : ℤ) ^ (p - 1 - i)) * ((c : ℤ) - (a : ℤ)) := by
      have huZ : (c : ℤ) - (a : ℤ) = (u : ℤ) ^ p := by
        have h1 : (c : ℤ) = (a : ℤ) + (u : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) (show c = a + u ^ p by omega)
        linarith
      have hbZ : (b : ℤ) ^ p = (c : ℤ) ^ p - (a : ℤ) ^ p := by
        have h1 : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) heq
        linarith
      have hbxZ : (b : ℤ) = (u : ℤ) * (x : ℤ) := by
        simpa using congrArg (Nat.cast : ℕ → ℤ) hb_ux
      rw [geom_sum2_mul_int, huZ, mul_comm ((x : ℤ) ^ p), ← mul_pow, ← hbxZ, hbZ]
    have hca_ne : (c : ℤ) - (a : ℤ) ≠ 0 := by omega
    have hxZ : (x : ℤ) ^ p = ∑ i ∈ Finset.range p, (c : ℤ) ^ i * (a : ℤ) ^ (p - 1 - i) :=
      mul_right_cancel₀ hca_ne hZ
    have hxQ : (x : ZMod q) ^ p = (p : ZMod q) * (a : ZMod q) ^ (p - 1) := by
      have h1 := congrArg (Int.castRingHom (ZMod q)) hxZ
      simp only [map_pow, map_sum, map_mul, Int.cast_natCast, eq_intCast] at h1
      rw [h1]
      have hsum2 : ∑ i ∈ Finset.range p, (c : ZMod q) ^ i * (a : ZMod q) ^ (p - 1 - i) =
          ∑ _i ∈ Finset.range p, (a : ZMod q) ^ (p - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
        rw [hca, ← pow_add, Nat.add_sub_cancel' hi']
      rw [hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs_ne : (s : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow (Nat.ne_of_gt hp_pos)] at hs_eq; exact ha_ne hs_eq.symm
    have hw : ((x : ZMod q) / (s : ZMod q) ^ (p - 1)) ^ p = (p : ZMod q) := by
      rw [div_pow, hxQ, ← hs_eq, ← pow_mul, mul_comm p (p - 1), pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero p (pow_ne_zero (p - 1) hs_ne))
    exact hp_not_pow _ hw
  · -- Case c ≡ 0 (mod q)
    have ha_ne : (a : ZMod q) ≠ 0 := hcop_ne hac_cop.symm hc0
    have hb_ne : (b : ZMod q) ≠ 0 := hcop_ne hbc_cop.symm hc0
    have hu_eq : (u : ZMod q) ^ p = -(a : ZMod q) := by linear_combination -hcast_u + hc0
    have hv_eq : (v : ZMod q) ^ p = -(b : ZMod q) := by linear_combination -hcast_v + hc0
    have hsum : (u : ZMod q) ^ p + (v : ZMod q) ^ p = (-(s : ZMod q)) ^ p := by
      rw [hp_odd.neg_pow]
      linear_combination hu_eq + hv_eq - hcast_s
    have hs0 : (s : ZMod q) = 0 := by
      rcases sg_xyz_zero hp_odd hq_eq hsg1 hsum with h | h | h
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hu_eq
        exact absurd (neg_eq_zero.mp hu_eq.symm) ha_ne
      · rw [h, zero_pow (Nat.ne_of_gt hp_pos)] at hv_eq
        exact absurd (neg_eq_zero.mp hv_eq.symm) hb_ne
      · exact neg_eq_zero.mp h
    have hba_eq : (b : ZMod q) = -(a : ZMod q) := by
      rw [hs0, zero_pow (Nat.ne_of_gt hp_pos)] at hcast_s
      linear_combination hcast_s
    have hZ : (t : ℤ) ^ p * ((a : ℤ) - (-(b : ℤ))) =
        (∑ i ∈ Finset.range p, (a : ℤ) ^ i * (-(b : ℤ)) ^ (p - 1 - i)) * ((a : ℤ) - (-(b : ℤ))) := by
      have hsZ : (a : ℤ) - (-(b : ℤ)) = (s : ℤ) ^ p := by
        have h1 : (a : ℤ) + (b : ℤ) = (s : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) hs
        linarith
      have hcZ : (c : ℤ) ^ p = (a : ℤ) ^ p - (-(b : ℤ)) ^ p := by
        rw [hp_odd.neg_pow]
        have h1 : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) heq
        linarith
      have hstZ : (c : ℤ) = (s : ℤ) * (t : ℤ) := by
        simpa using congrArg (Nat.cast : ℕ → ℤ) hc
      rw [geom_sum2_mul_int, hsZ, mul_comm ((t : ℤ) ^ p), ← mul_pow, ← hstZ, hcZ]
    have hab_ne : (a : ℤ) - (-(b : ℤ)) ≠ 0 := by omega
    have htZ : (t : ℤ) ^ p = ∑ i ∈ Finset.range p, (a : ℤ) ^ i * (-(b : ℤ)) ^ (p - 1 - i) :=
      mul_right_cancel₀ hab_ne hZ
    have htQ : (t : ZMod q) ^ p = (p : ZMod q) * (a : ZMod q) ^ (p - 1) := by
      have h1 := congrArg (Int.castRingHom (ZMod q)) htZ
      simp only [map_pow, map_sum, map_mul, map_neg, Int.cast_natCast, eq_intCast] at h1
      rw [h1]
      have hsum2 : ∑ i ∈ Finset.range p, (a : ZMod q) ^ i * (-(b : ZMod q)) ^ (p - 1 - i) =
          ∑ _i ∈ Finset.range p, (a : ZMod q) ^ (p - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
        rw [hba_eq, neg_neg, ← pow_add, Nat.add_sub_cancel' hi']
      rw [hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hu_ne : (u : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow (Nat.ne_of_gt hp_pos)] at hu_eq
      exact ha_ne (neg_eq_zero.mp hu_eq.symm)
    have ha_pow : (a : ZMod q) ^ (p - 1) = ((u : ZMod q) ^ (p - 1)) ^ p := by
      rw [← h_even_sub.neg_pow, ← hu_eq, ← pow_mul, mul_comm p (p - 1), pow_mul]
    have hw : ((t : ZMod q) / (u : ZMod q) ^ (p - 1)) ^ p = (p : ZMod q) := by
      rw [div_pow, htQ, ha_pow]
      exact mul_div_cancel_right₀ _ (pow_ne_zero p (pow_ne_zero (p - 1) hu_ne))
    exact hp_not_pow _ hw



set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma filt_301_400 :
    (List.range' 301 100).all (fun p =>
      if isPrimeB p && !isPrimeB (2 * p + 1) && !isPrimeB (4 * p + 1) &&
         !isPrimeB (8 * p + 1) && !isPrimeB (10 * p + 1) &&
         !isPrimeB (14 * p + 1) && !isPrimeB (16 * p + 1)
      then [311, 317, 379, 383, 389].contains p
      else true) = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma filt_401_500 :
    (List.range' 401 100).all (fun p =>
      if isPrimeB p && !isPrimeB (2 * p + 1) && !isPrimeB (4 * p + 1) &&
         !isPrimeB (8 * p + 1) && !isPrimeB (10 * p + 1) &&
         !isPrimeB (14 * p + 1) && !isPrimeB (16 * p + 1)
      then [457, 461, 463, 467].contains p
      else true) = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma filt_501_600 :
    (List.range' 501 100).all (fun p =>
      if isPrimeB p && !isPrimeB (2 * p + 1) && !isPrimeB (4 * p + 1) &&
         !isPrimeB (8 * p + 1) && !isPrimeB (10 * p + 1) &&
         !isPrimeB (14 * p + 1) && !isPrimeB (16 * p + 1)
      then [521, 541, 569].contains p
      else true) = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_311 : checkSG 311 10 6221 4118 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_317 : checkSG 317 13 8243 6543 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_379 : checkSG 379 14 10613 5362 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_383 : checkSG 383 31 23747 6454 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_389 : checkSG 389 19 14783 12793 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_457 : checkSG 457 23 21023 4795 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_461 : checkSG 461 10 9221 5784 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_463 : checkSG 463 20 18521 1904 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_467 : checkSG 467 10 9341 2320 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_521 : checkSG 521 16 16673 4368 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_541 : checkSG 541 11 11903 4420 = true := by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma check_569 : checkSG 569 22 25037 6769 = true := by decide

end Sparks4SG2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p a b c s t u x v y hlo hhi hp _hp197 h2p h4p h8p h10p h14p h16p
    _hb hba hac hab hac_cop hbc_cop _hndvd _ha_odd _hb_odd _hc_ev
    _hs2 _ht_ge _ht_odd _ht_mod _hst_cop _ht_fac
    _hu0 _hx_ge _hx_odd _hx_mod _hux_cop _hx_fac
    _hv0 _hy_ge _hy_odd _hy_mod _hvy_cop _hy_fac
    _hs_ev _hu_odd _hv_odd _h2pow _ht_lt _hs_le
    hs hc hu hb_ux hv ha_vy heq
  have hpB : Sparks4SG2.isPrimeB p = true :=
    (Sparks4SG2.isPrimeB_true_iff (by omega)).mpr hp
  have hnotB : ∀ n : ℕ, n < 30000 → ¬ n.Prime → Sparks4SG2.isPrimeB n = false := by
    intro n hn hnp
    cases h : Sparks4SG2.isPrimeB n
    · rfl
    · exact absurd ((Sparks4SG2.isPrimeB_true_iff hn).mp h) hnp
  have h2B : Sparks4SG2.isPrimeB (2 * p + 1) = false := hnotB _ (by omega) h2p
  have h4B : Sparks4SG2.isPrimeB (4 * p + 1) = false := hnotB _ (by omega) h4p
  have h8B : Sparks4SG2.isPrimeB (8 * p + 1) = false := hnotB _ (by omega) h8p
  have h10B : Sparks4SG2.isPrimeB (10 * p + 1) = false := hnotB _ (by omega) h10p
  have h14B : Sparks4SG2.isPrimeB (14 * p + 1) = false := hnotB _ (by omega) h14p
  have h16B : Sparks4SG2.isPrimeB (16 * p + 1) = false := hnotB _ (by omega) h16p
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := by omega
  by_cases h400 : p ≤ 400
  · have hmem : p ∈ List.range' 301 100 := by
      rw [List.mem_range']; exact ⟨p - 301, by omega, by omega⟩
    have hfilt := List.all_eq_true.mp Sparks4SG2.filt_301_400 p hmem
    simp only [hpB, h2B, h4B, h8B, h10B, h14B, h16B, Bool.not_false, Bool.and_self, ↓reduceIte,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hfilt
    rcases hfilt with rfl | rfl | rfl | rfl | rfl
    · exact Sparks4SG2.sg_contra Sparks4SG2.check_311 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
    · exact Sparks4SG2.sg_contra Sparks4SG2.check_317 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
    · exact Sparks4SG2.sg_contra Sparks4SG2.check_379 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
    · exact Sparks4SG2.sg_contra Sparks4SG2.check_383 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
    · exact Sparks4SG2.sg_contra Sparks4SG2.check_389 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
  · by_cases h500 : p ≤ 500
    · have hmem : p ∈ List.range' 401 100 := by
        rw [List.mem_range']; exact ⟨p - 401, by omega, by omega⟩
      have hfilt := List.all_eq_true.mp Sparks4SG2.filt_401_500 p hmem
      simp only [hpB, h2B, h4B, h8B, h10B, h14B, h16B, Bool.not_false, Bool.and_self, ↓reduceIte,
        List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hfilt
      rcases hfilt with rfl | rfl | rfl | rfl
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_457 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_461 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_463 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_467 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
    · have hmem : p ∈ List.range' 501 100 := by
        rw [List.mem_range']; exact ⟨p - 501, by omega, by omega⟩
      have hfilt := List.all_eq_true.mp Sparks4SG2.filt_501_600 p hmem
      simp only [hpB, h2B, h4B, h8B, h10B, h14B, h16B, Bool.not_false, Bool.and_self, ↓reduceIte,
        List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hfilt
      rcases hfilt with rfl | rfl | rfl
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_521 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_541 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
      · exact Sparks4SG2.sg_contra Sparks4SG2.check_569 hp_odd hp_pos hba hac hab hac_cop hbc_cop hs hc hu hb_ux hv ha_vy heq
