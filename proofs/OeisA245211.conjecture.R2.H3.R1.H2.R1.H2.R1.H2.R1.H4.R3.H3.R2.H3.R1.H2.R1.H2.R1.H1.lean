import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea: if a(n) = n for a squarefree n with ω(n) = 3 l^a (l > 3 prime), then
∏ (2p+1) = (2^ω+1) ∏ p gives a single prime cycle whose multipliers d_p satisfy
∏ d_p = 2^ω+1.  Every prime q ≠ 3 dividing 2^ω+1 is 1 mod l (the order of 2 mod q is
divisible by l) and 3^2 ‖ 2^ω+1, so modulo l every multiplier is 3^e with Σ e = 2.
Along halving steps (e = 0) the value y = p+1 is halved; l−2 consecutive halvings
force y = 0, since otherwise the run meets 1 and some p is divisible by l, against
p > 2^(ω−1).  One multiplier 9 then gives 8 = 0 modulo l; two multipliers 3 at cyclic
distance g give g ≤ (l−1)/2 and 2^g = −3, colliding with the given d > (l−1)/2.
-/


open Finset

private lemma two_pow_odd {l a : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a) :
    Odd (3 * l ^ a) := by
  have hl2 : l ≠ 2 := by omega
  exact Odd.mul (by decide) ((hl.odd_of_ne_two hl2).pow (n := a))

/-- Every prime q ≠ 3 dividing 2^(3 l^a) + 1 is 1 modulo l. -/
private lemma prime_factor_mod {l : ℕ} (hl : l.Prime) (hl3 : 3 < l) {a : ℕ} (ha : 0 < a)
    {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hd : q ∣ 2 ^ (3 * l ^ a) + 1) : q % l = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  set r := 3 * l ^ a with hr
  have hrpos : 0 < r := by
    rw [hr]
    have h1 : 1 ≤ l ^ a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    nlinarith
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hd
    have h1 : (2 : ℕ) ∣ 2 ^ r := dvd_pow_self 2 hrpos.ne'
    obtain ⟨k, hk⟩ := h1
    omega
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have hneg : (2 : ZMod q) ^ r = -1 := by
    have h : ((2 ^ r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    linear_combination h
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2q h2
  set o := orderOf (2 : ZMod q) with ho
  have hopow : (2 : ZMod q) ^ o = 1 := by rw [ho]; exact pow_orderOf_eq_one _
  have hodvd : o ∣ 2 * r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (2 : ZMod q) ^ (2 * r) = ((2 : ZMod q) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
    rw [hneg]; ring
  have hndvd : ¬ o ∣ r := by
    intro h
    obtain ⟨m, hm⟩ := h
    have h1 : (2 : ZMod q) ^ r = 1 := by
      rw [hm, pow_mul, hopow, one_pow]
    rw [hneg] at h1
    exact hneg_ne h1
  have hl_dvd : l ∣ o := by
    by_contra hlno
    have hcop : Nat.Coprime o (l ^ a) :=
      Nat.Coprime.pow_right a ((hl.coprime_iff_not_dvd.mpr hlno).symm)
    have ho6 : o ∣ 6 := by
      have h2 : o ∣ 2 * (3 * l ^ a) := by rwa [hr] at hodvd
      have h3 : 2 * (3 * l ^ a) = 6 * l ^ a := by ring
      rw [h3] at h2
      exact hcop.dvd_of_dvd_mul_right h2
    have ho_le : o ≤ 6 := Nat.le_of_dvd (by norm_num) ho6
    have ho_pos : 0 < o := Nat.pos_of_dvd_of_pos hodvd (by positivity)
    interval_cases o
    · -- o = 1: then 2^r = 1
      have h1 : (2 : ZMod q) ^ r = 1 := by
        rw [show r = 1 * r by ring, pow_mul, hopow, one_pow]
      rw [hneg] at h1
      exact hneg_ne h1
    · -- o = 2: then 2 = -1 in ZMod q and q = 3
      obtain ⟨k, hk⟩ := two_pow_odd hl hl3 ha
      have h1 : (2 : ZMod q) ^ r = 2 := by
        conv_lhs => rw [show r = 2 * k + 1 by omega]
        rw [pow_add, pow_mul, hopow, one_pow, one_mul, pow_one]
      rw [hneg] at h1
      have h3 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination -h1
      have h3d := (ZMod.natCast_eq_zero_iff 3 q).mp h3
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3d)
    · -- o = 3: then 3 divides r, so 2^r = 1
      obtain ⟨k, hk⟩ : ∃ k, r = 3 * k := ⟨l ^ a, by rw [hr]⟩
      have h1 : (2 : ZMod q) ^ r = 1 := by
        rw [hk, pow_mul, hopow, one_pow]
      rw [hneg] at h1
      exact hneg_ne h1
    · exfalso; obtain ⟨c, hc⟩ := ho6; omega
    · exfalso; obtain ⟨c, hc⟩ := ho6; omega
    · -- o = 6: then 2^3 has order 2, so 2^3 = -1 and q divides 9
      have hy2 : ((2 : ZMod q) ^ 3) ^ 2 = 1 := by
        rw [← pow_mul, show 3 * 2 = 6 by norm_num, hopow]
      have hy1 : (2 : ZMod q) ^ 3 ≠ 1 := by
        intro h
        have ho3 : o ∣ 3 := orderOf_dvd_of_pow_eq_one h
        have hle := Nat.le_of_dvd (by norm_num) ho3
        omega
      have hy : (2 : ZMod q) ^ 3 = -1 := by
        have hz : ((2 : ZMod q) ^ 3 - 1) * ((2 : ZMod q) ^ 3 + 1) = 0 := by
          linear_combination hy2
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd (by linear_combination h) hy1
        · linear_combination h
      have h9 : ((9 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination hy
      have hdvd9 : q ∣ 9 := (ZMod.natCast_eq_zero_iff 9 q).mp h9
      have h3dvd : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ (3 : ℕ) ^ 2 by simpa using hdvd9)
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3dvd)
  have hq1 : o ∣ q - 1 := by rw [ho]; exact ZMod.orderOf_dvd_card_sub_one h2q
  have hlm := hl_dvd.trans hq1
  obtain ⟨m, hm⟩ := hlm
  have hqm : q = l * m + 1 := by have := hq.two_le; omega
  rw [hqm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hl.one_lt

/-- 3^2 exactly divides 2^(3 l^a) + 1. -/
private lemma three_sq_dvd {l a : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a) :
    (9 : ℕ) ∣ 2 ^ (3 * l ^ a) + 1 ∧ ¬ (27 : ℕ) ∣ 2 ^ (3 * l ^ a) + 1 := by
  constructor
  · have h9 : (2 : ZMod 9) ^ 3 = -1 := by decide
    have hm : Odd (l ^ a) := (hl.odd_of_ne_two (by omega)).pow (n := a)
    have h1 : (2 : ZMod 9) ^ (3 * l ^ a) = -1 := by
      rw [pow_mul, h9, hm.neg_one_pow]
    have h : ((2 ^ (3 * l ^ a) + 1 : ℕ) : ZMod 9) = 0 := by
      push_cast; linear_combination h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  · intro h27
    have hzero : (2 ^ (3 * l ^ a) + 1) % 27 = 0 := Nat.dvd_iff_mod_eq_zero.mp h27
    -- reduce exponent mod 18
    have h18 : (2 : ℕ) ^ 18 % 27 = 1 := by decide
    have hpow18 : ∀ k : ℕ, (2 : ℕ) ^ (18 * k) % 27 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, h18, one_mul]
    set t := (3 * l ^ a) % 18 with ht
    have htlt : t < 18 := Nat.mod_lt _ (by norm_num)
    have hsplit : 3 * l ^ a = 18 * ((3 * l ^ a) / 18) + t := by
      rw [ht]; exact (Nat.div_add_mod (3 * l ^ a) 18).symm
    have hmod : (2 : ℕ) ^ (3 * l ^ a) % 27 = (2 : ℕ) ^ t % 27 := by
      conv_lhs => rw [hsplit]
      rw [pow_add, Nat.mul_mod, hpow18, one_mul, Nat.mod_mod]
    rw [Nat.add_mod, hmod, ← Nat.add_mod] at hzero
    have ht9 : t = 9 := by
      have hcert : ∀ s : Fin 18, (2 ^ s.val + 1) % 27 = 0 → s.val = 9 := by decide +kernel
      exact hcert ⟨t, htlt⟩ hzero
    -- t = (3*l^a) % 18 = 9 gives 3 | l
    have hla : l ≤ l ^ a := by
      have h := Nat.pow_le_pow_right (by omega : 0 < l) (by omega : 1 ≤ a)
      simpa using h
    have ht' : (3 * l ^ a) % 18 = 9 := by rw [← ht]; exact ht9
    have hdiv : 18 ∣ 3 * l ^ a - 9 := by
      refine ⟨(3 * l ^ a) / 18, ?_⟩
      have h1 := Nat.div_add_mod (3 * l ^ a) 18
      omega
    obtain ⟨q, hq⟩ := hdiv
    have h3l : 3 * l ^ a = 18 * q + 9 := by omega
    have hl3dvd : 3 ∣ l ^ a := ⟨2 * q + 1, by omega⟩
    have hl3dvd' : 3 ∣ l := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow hl3dvd
    have : 3 = l := (Nat.prime_dvd_prime_iff_eq (by norm_num) hl).mp hl3dvd'
    omega

private lemma three_fac {l a : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a) :
    (2 ^ (3 * l ^ a) + 1).factorization 3 = 2 := by
  obtain ⟨h9, h27⟩ := three_sq_dvd hl hl3 ha
  have h3 : Nat.Prime 3 := by norm_num
  have hpos : 0 < 2 ^ (3 * l ^ a) + 1 := by positivity
  have hle : 2 ≤ (2 ^ (3 * l ^ a) + 1).factorization 3 :=
    (h3.pow_dvd_iff_le_factorization (by omega)).mp h9
  have hlt : (2 ^ (3 * l ^ a) + 1).factorization 3 < 3 := by
    by_contra hcon
    have h27dvd : 3 ^ 3 ∣ 2 ^ (3 * l ^ a) + 1 :=
      (h3.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    exact h27 (by simpa using h27dvd)
  omega

/-- A number all of whose prime factors are 1 mod l is 1 mod l. -/
private lemma mod_one_of_primeFactors {l : ℕ} (hl : l.Prime) {u : ℕ}
    (hu : ∀ q, q.Prime → q ∣ u → q % l = 1) : u % l = 1 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases eq_or_ne u 1 with h1 | hne
    · subst h1
      exact Nat.mod_eq_of_lt hl.one_lt
    · have hu0 : 0 < u := by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · exfalso
          have h2 := hu 2 (by norm_num) (by rw [h0]; exact dvd_zero 2)
          rcases lt_or_ge l 2 with hl2 | hl2
          · have := hl.two_le; omega
          · rcases eq_or_lt_of_le hl2 with hl2' | hl2'
            · subst hl2'; norm_num at h2
            · have : 2 % l = 2 := Nat.mod_eq_of_lt (by omega)
              omega
        · exact h0
      have hpr : u.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨v, hv⟩ := Nat.minFac_dvd u
      have hv0 : 0 < v := by
        rcases Nat.eq_zero_or_pos v with h0 | h0
        · rw [h0, mul_zero] at hv; omega
        · exact h0
      have hvlt : v < u := by
        have := hpr.two_le
        nlinarith
      have hq1 : u.minFac % l = 1 := hu _ hpr ⟨v, hv⟩
      have hv1 : v % l = 1 := by
        apply ih v hvlt
        intro q hq hqv
        refine hu q hq ?_
        obtain ⟨c, hc⟩ := hqv
        refine ⟨c * u.minFac, ?_⟩
        conv_lhs => rw [hv]
        rw [hc]; ring
      rw [hv, Nat.mul_mod, hq1, hv1, mul_one]
      exact Nat.mod_eq_of_lt hl.one_lt

/-- For d ∣ 2^r+1 (r = 3 l^a), d is 3^(v_3 d) modulo l. -/
private lemma d_congr {l : ℕ} (hl : l.Prime) (hl3 : 3 < l) {a : ℕ} (ha : 0 < a)
    {r : ℕ} (hr : r = 3 * l ^ a)
    (hpf : ∀ q, q.Prime → q ∣ 2 ^ r + 1 → q ≠ 3 → q % l = 1)
    {d : ℕ} (hd0 : d ≠ 0) (hdd : d ∣ 2 ^ r + 1) :
    ((d : ℕ) : ZMod l) = (3 : ZMod l) ^ d.factorization 3 := by
  have h3 : Nat.Prime 3 := by norm_num
  set u := ordCompl[3] d with hu
  have hsplit : ordProj[3] d * u = d := Nat.ordProj_mul_ordCompl_eq_self d 3
  have hproj : ordProj[3] d = 3 ^ d.factorization 3 := rfl
  have hnd : ¬ 3 ∣ u := Nat.not_dvd_ordCompl h3 hd0
  have hu1 : u % l = 1 := by
    apply mod_one_of_primeFactors hl
    intro q hq hqu
    have hq3 : q ≠ 3 := by
      rintro rfl; exact hnd hqu
    exact hpf q hq ((dvd_mul_of_dvd_right hqu _).trans (hsplit ▸ hdd)) hq3
  have hcast : ((u : ℕ) : ZMod l) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' u 1 l).mpr (by rw [hu1, Nat.mod_eq_of_lt hl.one_lt])
    simpa using h
  have hd : d = 3 ^ d.factorization 3 * u := by rw [← hproj, hsplit]
  conv_lhs => rw [hd]
  push_cast
  rw [hcast, mul_one]




open Finset Function

open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1 (orbit_length large_prime)

set_option maxHeartbeats 600000 in
theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hsq hf ha
  classical
  obtain ⟨l, a, hl, hl3, ha0, hcard, hprim, d0, hdlo, hdhi, hdval⟩ := hf
  haveI : Fact l.Prime := ⟨hl⟩
  set P := n.primeFactors with hPdef
  have hPcard : P.card = 3 * l ^ a := hcard
  have hPpos : 0 < P.card := by rw [hPcard]; have := hl.two_le; positivity
  have hp : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hPdef ▸ hq)
  have hprod := OMA.R_OeisA245211_conjecture_R2.squarefree_fixed_point_product hsq ha
  have hprodP : (∏ q ∈ P, (2 * q + 1)) = (2 ^ P.card + 1) * ∏ q ∈ P, q := by
    rw [hPdef]; exact hprod
  have hlpow : l ≤ l ^ a := by
    have h := Nat.pow_le_pow_right (by omega : 0 < l) (by omega : 1 ≤ a)
    simpa using h
  have hlpow1 : 1 ≤ l ^ a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hPcard3 : 3 ≤ P.card := by rw [hPcard]; nlinarith
  have hPl : l ≤ P.card := by omega
  have hPcard5 : 5 ≤ P.card := by
    rw [hPcard]
    have hlodd : Odd l := hl.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hlodd
    nlinarith
  have hne : P.Nonempty := Finset.card_pos.mp hPpos
  haveI : Nonempty P := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let p : P → ℕ := fun i => i.1
  have hpP : ∀ i : P, (p i).Prime := fun i => hp i.1 i.2
  have hinj : Function.Injective p := fun x y h => Subtype.ext h
  have hcardF : Fintype.card P = P.card := by simp
  have hprodi : (∏ i : P, (2 * p i + 1)) = (2 ^ Fintype.card P + 1) * ∏ i : P, p i := by
    have h1 : (∏ i : P, (2 * p i + 1)) = ∏ q ∈ P, (2 * q + 1) :=
      Finset.prod_coe_sort P (fun q => 2 * q + 1)
    have h2 : (∏ i : P, p i) = ∏ q ∈ P, q := Finset.prod_coe_sort P (fun q => q)
    rw [h1, h2, hcardF]
    exact hprodP
  have hpf : ∀ q, q.Prime → q ∣ 2 ^ P.card + 1 → q ≠ 3 → q % l = 1 := by
    intro q hq hd hq3
    rw [hPcard] at hd
    exact prime_factor_mod hl hl3 ha0 hq hq3 hd
  have h3fac : (2 ^ P.card + 1).factorization 3 = 2 := by
    rw [hPcard]; exact three_fac hl hl3 ha0
  have hex : ∀ i : P, ∃ j : P, p i ∣ 2 * p j + 1 ∧
      ((∃ k : P, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    intro i
    by_cases h : ∃ k : P, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hd : p i ∣ ∏ j : P, p j := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have hL : p i ∣ ∏ j : P, (2 * p j + 1) := by
        rw [hprodi]; exact dvd_mul_of_dvd_right hd _
      obtain ⟨j, _, hj⟩ := ((hpP i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
      exact ⟨j, hj, fun h' => absurd h' h⟩
  let f : P → P := fun i => Classical.choose (hex i)
  have hfdvd : ∀ i, p i ∣ 2 * p (f i) + 1 := fun i => (Classical.choose_spec (hex i)).1
  have hfprop : ∀ i, (∃ k : P, p i = 2 * p k + 1) → p i = 2 * p (f i) + 1 :=
    fun i => (Classical.choose_spec (hex i)).2
  let dm : P → ℕ := fun i => Classical.choose (hfdvd i)
  have hdm : ∀ i, 2 * p (f i) + 1 = p i * dm i := fun i => Classical.choose_spec (hfdvd i)
  have hbij : Function.Bijective f :=
    (orbit_length p hpP hinj f hfdvd hprodi).1
  have hper_f : ∀ x : P, minimalPeriod f x = P.card := by
    intro x
    have h := (orbit_length p hpP hinj f hfdvd hprodi).2 x
    rwa [hcardF] at h
  have hdm0 : ∀ i : P, dm i ≠ 0 := by
    intro i h0
    have h := hdm i
    rw [h0, mul_zero] at h
    omega
  have hdprod : ∏ i : P, dm i = 2 ^ P.card + 1 := by
    have h1 : ∏ i : P, (dm i * p i) = ∏ i : P, (2 * p (f i) + 1) :=
      Finset.prod_congr rfl (fun i _ => by rw [mul_comm, hdm])
    rw [Finset.prod_mul_distrib] at h1
    have h2 : ∏ i : P, (2 * p (f i) + 1) = ∏ i : P, (2 * p i + 1) := by
      let e : P ≃ P := Equiv.ofBijective f hbij
      calc ∏ i : P, (2 * p (f i) + 1) = ∏ i : P, (2 * p (e i) + 1) := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              rfl
        _ = ∏ i : P, (2 * p i + 1) := Equiv.prod_comp e (fun j => 2 * p j + 1)
    rw [h2] at h1
    have h3 : (∏ i : P, (2 * p i + 1)) = (2 ^ P.card + 1) * ∏ i : P, p i := by
      rw [hprodi, hcardF]
    rw [h3] at h1
    have hpos : 0 < ∏ i : P, p i := Finset.prod_pos (fun i _ => (hpP i).pos)
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  have hdvd_all : ∀ i : P, dm i ∣ 2 ^ P.card + 1 := by
    intro i
    rw [← hdprod]
    exact Finset.dvd_prod_of_mem (fun j => dm j) (Finset.mem_univ i)
  have hcongr : ∀ i : P, ((dm i : ℕ) : ZMod l) = (3 : ZMod l) ^ (dm i).factorization 3 :=
    fun i => d_congr hl hl3 ha0 hPcard hpf (hdm0 i) (hdvd_all i)
  have hsumP : ∑ i : P, (dm i).factorization 3 = 2 := by
    have h2 := congrArg (fun e : ℕ →₀ ℕ => e 3)
      (Nat.factorization_prod (S := Finset.univ) (g := dm) (fun i _ => hdm0 i))
    rw [hdprod, h3fac] at h2
    simpa using h2.symm
  let x0 : P := ⟨hne.choose, hne.choose_spec⟩
  let seq : ℕ → P := fun i => f^[i] x0
  have hseq_succ : ∀ i, seq (i + 1) = f (seq i) := fun i => Function.iterate_succ_apply' f i x0
  have hseq_period : ∀ i, seq (i + P.card) = seq i := by
    intro i
    have hfix : f^[P.card] x0 = x0 := by
      have h := Function.isPeriodicPt_minimalPeriod f x0
      rw [hper_f x0] at h
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using h
    show f^[i + P.card] x0 = f^[i] x0
    rw [Function.iterate_add_apply, hfix]
  have hseq_inj : ∀ i j, i < P.card → j < P.card → seq i = seq j → i = j := by
    intro i j hi hj h
    have hmin : minimalPeriod f x0 = P.card := hper_f x0
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hmin]; exact hi)
      (by rw [hmin]; exact hj)).mp h
  let pi_ : ℕ → ℕ := fun i => p (seq i)
  let di : ℕ → ℕ := fun i => dm (seq i)
  let ei : ℕ → ℕ := fun i => (dm (seq i)).factorization 3
  have hstep : ∀ i, 2 * pi_ (i + 1) + 1 = pi_ i * di i := by
    intro i
    have h := hdm (seq i)
    rw [← hseq_succ] at h
    exact h
  have hper_d : ∀ i, di (i + P.card) = di i := by
    intro i; dsimp only [di]; rw [hseq_period]
  have hper_p : ∀ i, pi_ (i + P.card) = pi_ i := by
    intro i; dsimp only [pi_]; rw [hseq_period]
  have hper_e : ∀ i, ei (i + P.card) = ei i := by
    intro i; dsimp only [ei]; rw [hseq_period]
  have hsum_e : ∑ i ∈ Finset.range P.card, ei i = 2 := by
    have hbij2 : Function.Bijective (fun i : Fin P.card => seq i.val) := by
      constructor
      · intro i j hij
        exact Fin.ext (hseq_inj i.val j.val i.isLt j.isLt hij)
      · intro x
        have hinj' : ∀ i j : Fin P.card, seq i.val = seq j.val → i = j := by
          intro i j hij
          exact Fin.ext (hseq_inj i.val j.val i.isLt j.isLt hij)
        have hc : (Finset.univ.image (fun i : Fin P.card => seq i.val)).card = Fintype.card P := by
          rw [Finset.card_image_of_injective _ hinj']
          simp [hcardF]
        have hall := Finset.eq_univ_of_card (Finset.univ.image (fun i : Fin P.card => seq i.val)) hc
        have hx : x ∈ Finset.univ.image (fun i : Fin P.card => seq i.val) := by
          rw [hall]; exact Finset.mem_univ x
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        exact ⟨i, hi⟩
    let e : Fin P.card ≃ P := Equiv.ofBijective _ hbij2
    calc ∑ i ∈ Finset.range P.card, ei i
        = ∑ i : Fin P.card, ei i.val := (Fin.sum_univ_eq_sum_range ei P.card).symm
      _ = ∑ i : P, (dm i).factorization 3 := by
            refine Fintype.sum_equiv e (fun i : Fin P.card => ei i.val)
              (fun j : P => (dm j).factorization 3) (fun i => ?_)
            rfl
      _ = 2 := hsumP
  have hmod_e : ∀ m : ℕ, ei m = ei (m % P.card) := by
    intro m
    have h1 : ∀ q : ℕ, ei (P.card * q + m % P.card) = ei (m % P.card) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show P.card * (q + 1) + m % P.card = (P.card * q + m % P.card) + P.card by ring]
        rw [hper_e]
        exact ih
    have h := h1 (m / P.card)
    rw [Nat.div_add_mod] at h
    exact h
  have hei_le : ∀ i, ei i ≤ 2 := by
    intro i
    have h1 : ei i ≤ ∑ j ∈ Finset.range P.card, ei j := by
      have h3 : ei (i % P.card) = ei i := (hmod_e i).symm
      rw [← h3]
      exact Finset.single_le_sum (f := ei) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.mod_lt _ hPpos))
    omega
  let y : ℕ → ZMod l := fun i => ((pi_ i + 1 : ℕ) : ZMod l)
  have hdi3 : ∀ i, (di i : ZMod l) = (3 : ZMod l) ^ ei i := fun i => hcongr (seq i)
  have hy_step : ∀ i, 2 * y (i + 1) = (di i : ZMod l) * y i - (di i : ZMod l) + 1 := by
    intro i
    have h := hstep i
    have hc : ((2 * pi_ (i + 1) + 1 : ℕ) : ZMod l) = ((pi_ i * di i : ℕ) : ZMod l) := by rw [h]
    push_cast at hc
    have hy1 : y (i + 1) = ((pi_ (i + 1) : ℕ) : ZMod l) + 1 := by
      dsimp [y]; push_cast; ring
    have hy0 : y i = ((pi_ i : ℕ) : ZMod l) + 1 := by
      dsimp [y]; push_cast; ring
    rw [hy1, hy0]
    linear_combination hc
  have htwo : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h'
    omega
  have hlarge : ∀ i : P, 2 ^ (P.card - 1) < p i := by
    intro i
    have h := large_prime p hpP (by rw [hcardF]; omega) hprodi i
    rwa [hcardF] at h
  have hge : l ≤ 2 ^ (P.card - 1) := by
    have h1 : l ≤ P.card - 1 := by
      rw [hPcard]
      omega
    calc l ≤ 2 ^ l := by
          have h2 : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ 2 ^ k := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              rcases Nat.lt_or_ge k 2 with hk2 | hk2
              · interval_cases k <;> norm_num
              · have := ih hk2
                rw [pow_succ]
                omega
          have h3 := h2 l (by omega)
          omega
      _ ≤ 2 ^ (P.card - 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hno_l : ∀ i, y i ≠ 1 := by
    intro i h
    have h1 : ((pi_ i + 1 : ℕ) : ZMod l) = 1 := by simpa [y] using h
    have h2 : ((pi_ i : ℕ) : ZMod l) = 0 := by
      push_cast at h1; linear_combination h1
    have hpl : l ∣ pi_ i := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hpe : pi_ i = l := ((Nat.prime_dvd_prime_iff_eq hl (hpP (seq i))).mp hpl).symm
    have hlt := hlarge (seq i)
    have h2' : l < pi_ i := by
      calc l ≤ 2 ^ (P.card - 1) := hge
        _ < p (seq i) := hlt
    omega
  have hhalf : ∀ i, ei i = 0 → 2 * y (i + 1) = y i := by
    intro i h
    rw [hy_step i, hdi3 i, h, pow_zero]
    ring
  have hshift : ∀ i k : ℕ, (∀ j < k, ei (i + j) = 0) → (2 : ZMod l) ^ k * y (i + k) = y i := by
    intro i k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have hk : 2 * y (i + k + 1) = y (i + k) := hhalf (i + k) (h k (by omega))
      have hprev := ih (fun j hj => h j (by omega))
      calc (2 : ZMod l) ^ (k + 1) * y (i + (k + 1))
          = (2 : ZMod l) ^ k * (2 * y (i + k + 1)) := by
              rw [pow_succ, show i + (k + 1) = i + k + 1 by omega]; ring
        _ = (2 : ZMod l) ^ k * y (i + k) := by rw [hk]
        _ = y i := hprev
  have hprim_neg : (2 : ZMod l) ^ ((l - 1) / 2) = -1 := by
    have hlodd : Odd l := hl.odd_of_ne_two (by omega)
    have h2t : (l - 1) / 2 * 2 = l - 1 := by
      obtain ⟨k, hk⟩ := hlodd
      omega
    have hsq : ((2 : ZMod l) ^ ((l - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, h2t, hprim.pow_eq_one]
    rcases mul_eq_zero.mp (show ((2 : ZMod l) ^ ((l - 1) / 2) - 1) *
        ((2 : ZMod l) ^ ((l - 1) / 2) + 1) = 0 by linear_combination hsq) with h | h
    · exfalso
      have h1 : (2 : ZMod l) ^ ((l - 1) / 2) = 1 := by linear_combination h
      have hd := hprim.dvd_of_pow_eq_one ((l - 1) / 2) h1
      have hpos : 0 < (l - 1) / 2 := by omega
      have hlt : (l - 1) / 2 < l - 1 := by omega
      have := Nat.le_of_dvd hpos hd
      omega
    · linear_combination h
  have hrun : ∀ i, (∀ j < l - 2, ei (i + j) = 0) → y i = 0 := by
    intro i h
    by_contra hy0
    let A := (Finset.range (l - 1)).image (fun k => (2 : ZMod l) ^ k)
    have hinjA : Set.InjOn (fun k => (2 : ZMod l) ^ k) (Finset.range (l - 1)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      change (2 : ZMod l) ^ a = (2 : ZMod l) ^ b at hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have h1 : (2 : ZMod l) ^ b = (2 : ZMod l) ^ a * (2 : ZMod l) ^ (b - a) := by
          rw [← pow_add]; congr 1; omega
        rw [← hab] at h1
        have h2 : (2 : ZMod l) ^ (b - a) = 1 := by
          have h3 : (2 : ZMod l) ^ a * 1 = (2 : ZMod l) ^ a * (2 : ZMod l) ^ (b - a) := by
            rw [mul_one]; exact h1
          exact (mul_left_cancel₀ (pow_ne_zero _ htwo) h3).symm
        have hd := hprim.dvd_of_pow_eq_one _ h2
        have := Nat.le_of_dvd (by omega) hd
        omega
      · rfl
      · exfalso
        have h1 : (2 : ZMod l) ^ a = (2 : ZMod l) ^ b * (2 : ZMod l) ^ (a - b) := by
          rw [← pow_add]; congr 1; omega
        rw [hab] at h1
        have h2 : (2 : ZMod l) ^ (a - b) = 1 := by
          have h3 : (2 : ZMod l) ^ b * 1 = (2 : ZMod l) ^ b * (2 : ZMod l) ^ (a - b) := by
            rw [mul_one]; exact h1
          exact (mul_left_cancel₀ (pow_ne_zero _ htwo) h3).symm
        have hd := hprim.dvd_of_pow_eq_one _ h2
        have := Nat.le_of_dvd (by omega) hd
        omega
    have hAcard : A.card = l - 1 := by
      rw [Finset.card_image_of_injOn hinjA, Finset.card_range]
    have hAsub : A ⊆ Finset.univ \ {(0 : ZMod l)} := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using pow_ne_zero k htwo⟩
    have hucard : (Finset.univ \ {(0 : ZMod l)}).card = l - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ _))]
      simp [ZMod.card]
    have hAeq : A = Finset.univ \ {(0 : ZMod l)} :=
      Finset.eq_of_subset_of_card_le hAsub (by rw [hAcard, hucard])
    have hyin : y i ∈ A := by
      rw [hAeq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hy0⟩
    obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hyin
    simp only [Finset.mem_range] at hk
    have h1 := hshift i k (fun j hj => h j (by omega))
    rw [← hk2] at h1
    have h2 : y (i + k) = 1 := by
      have h3 : (2 : ZMod l) ^ k * y (i + k) = (2 : ZMod l) ^ k * 1 := by
        rw [mul_one]; exact h1
      exact mul_left_cancel₀ (pow_ne_zero _ htwo) h3
    exact hno_l (i + k) h2
  let T := (Finset.range P.card).filter (fun i => ei i ≠ 0)
  have hTsum : ∑ i ∈ T, ei i = 2 := by
    rw [← hsum_e]
    refine Finset.sum_subset ?_ (fun i hir hi => ?_)
    · intro x hx
      exact (Finset.mem_filter.mp hx).1
    · by_contra hne0
      exact hi (Finset.mem_filter.mpr ⟨hir, hne0⟩)
  have hTle : T.card ≤ 2 := by
    have h1 : T.card ≤ ∑ i ∈ T, ei i := by
      calc T.card = ∑ i ∈ T, 1 := by simp
        _ ≤ ∑ i ∈ T, ei i := Finset.sum_le_sum (fun i hi => by
            have := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
            omega)
    omega
  have hTpos : 0 < T.card := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · exfalso
      rw [Finset.card_eq_zero.mp h] at hTsum
      simp at hTsum
    · exact h
  rcases (show T.card = 1 ∨ T.card = 2 by omega) with hTc | hTc
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hTc
    have hjmem : j ∈ T := by rw [hj]; exact Finset.mem_singleton_self j
    have hjr : j < P.card := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
    have hje : ei j = 2 := by
      have h1 : ∑ i ∈ T, ei i = ei j := by rw [hj, Finset.sum_singleton]
      omega
    have hzero : ∀ i, i < P.card → i ≠ j → ei i = 0 := by
      intro i hir hij
      by_contra h
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, h⟩
      rw [hj] at hiT
      exact hij (Finset.mem_singleton.mp hiT)
    have hzero' : ∀ k, 1 ≤ k → k < P.card → ei (j + k) = 0 := by
      intro k hk1 hk2
      rw [hmod_e (j + k)]
      have hmlt := Nat.mod_lt (j + k) hPpos
      apply hzero _ hmlt
      intro heq
      have hm : j + k ≡ j + 0 [MOD P.card] := by
        rw [Nat.ModEq]
        have h1 : (j + k) % P.card = j := heq
        rw [h1, add_zero]; exact (Nat.mod_eq_of_lt hjr).symm
      have hkmod : k ≡ 0 [MOD P.card] := Nat.ModEq.add_left_cancel' j (by simpa using hm)
      have hkdvd : P.card ∣ k := by
        have h := hkmod
        rw [Nat.ModEq, Nat.zero_mod] at h
        exact Nat.dvd_of_mod_eq_zero h
      have := Nat.le_of_dvd (by omega) hkdvd
      omega
    have hz2 : ∀ t, t < P.card - 1 → ei (j + 1 + t) = 0 := by
      intro t ht
      have h1 := hzero' (1 + t) (by omega) (by omega)
      rwa [← Nat.add_assoc j 1 t] at h1
    have hy1 : y (j + 1) = 0 := hrun (j + 1) (fun t ht => hz2 t (by omega))
    have hshift1 : (2 : ZMod l) ^ (P.card - 1) * y (j + P.card) = y (j + 1) := by
      have h := hshift (j + 1) (P.card - 1) hz2
      rwa [show j + 1 + (P.card - 1) = j + P.card by omega] at h
    have hyjr : y (j + P.card) = 0 := by
      rw [hy1] at hshift1
      rcases mul_eq_zero.mp hshift1 with h | h
      · exact absurd h (pow_ne_zero _ htwo)
      · exact h
    have hyj : y j = 0 := by
      have hp := hper_p j
      have hy : y (j + P.card) = y j := by
        dsimp only [y]; rw [hp]
      rw [← hy]; exact hyjr
    have hstepj := hy_step j
    rw [hy1, hyj, hdi3 j, hje] at hstepj
    have h8 : ((8 : ℕ) : ZMod l) = 0 := by
      push_cast
      linear_combination hstepj
    have h8d : l ∣ 8 := (ZMod.natCast_eq_zero_iff 8 l).mp h8
    have hl2 : l = 2 := by
      have hd : l ∣ 2 ^ 3 := by simpa using h8d
      exact (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hd)
    omega
  · obtain ⟨j1, j2, hjne, hT2⟩ := Finset.card_eq_two.mp hTc
    have hj1T : j1 ∈ T := by rw [hT2]; simp
    have hj2T : j2 ∈ T := by rw [hT2]; simp
    have hj1r : j1 < P.card := Finset.mem_range.mp (Finset.mem_filter.mp hj1T).1
    have hj2r : j2 < P.card := Finset.mem_range.mp (Finset.mem_filter.mp hj2T).1
    have he1 : ei j1 ≠ 0 := (Finset.mem_filter.mp hj1T).2
    have he2 : ei j2 ≠ 0 := (Finset.mem_filter.mp hj2T).2
    have hsum2 : ei j1 + ei j2 = 2 := by
      have h1 : ∑ i ∈ T, ei i = ei j1 + ei j2 := by
        rw [hT2, Finset.sum_pair hjne]
      omega
    have hj1e : ei j1 = 1 := by
      have h1 : 0 < ei j1 := Nat.pos_of_ne_zero he1
      have h2 : 0 < ei j2 := Nat.pos_of_ne_zero he2
      have h3 := hei_le j1
      have h4 := hei_le j2
      omega
    have hj2e : ei j2 = 1 := by
      have h1 : 0 < ei j1 := Nat.pos_of_ne_zero he1
      have h2 : 0 < ei j2 := Nat.pos_of_ne_zero he2
      have h3 := hei_le j1
      omega
    obtain ⟨jl, jh, hjlr, hjhr, hjlne, hjlh, hjle, hjhe, hjl12, hjh12⟩ :
        ∃ jl jh, jl < P.card ∧ jh < P.card ∧ jl ≠ jh ∧ jl < jh ∧ ei jl = 1 ∧ ei jh = 1 ∧
          (jl = j1 ∨ jl = j2) ∧ (jh = j1 ∨ jh = j2) := by
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · exact ⟨j1, j2, hj1r, hj2r, hjne, hlt, hj1e, hj2e, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨j2, j1, hj2r, hj1r, hjne.symm, hgt, hj2e, hj1e, Or.inr rfl, Or.inl rfl⟩
    have hpairs : ({jl, jh} : Finset ℕ) = {j1, j2} := by
      rcases hjl12 with h | h <;> rcases hjh12 with h' | h'
      · exact absurd (h.trans h'.symm) hjlne
      · simp [h, h']
      · rw [h, h']
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · exact absurd (h.trans h'.symm) hjlne
    have hzero_lh : ∀ i, i < P.card → i ≠ jl → i ≠ jh → ei i = 0 := by
      intro i hir h1 h2
      by_contra h
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, h⟩
      rw [hT2] at hiT
      have hmem : i ∈ ({jl, jh} : Finset ℕ) := by
        rw [hpairs]; exact hiT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact h1 h'
      · exact h2 h'
    set g0 := jh - jl with hg0
    let A := if l ≤ P.card - g0 then jl else jh
    let g := if l ≤ P.card - g0 then g0 else P.card - g0
    have hA_e : ei A = 1 := by
      dsimp only [A]; split_ifs <;> assumption
    have hg_ge : 1 ≤ g := by
      dsimp only [g]; split_ifs with h
      · omega
      · omega
    have hg_lt : g < P.card := by
      dsimp only [g]; split_ifs with h
      · omega
      · omega
    have hAg_e : ei (A + g) = 1 := by
      dsimp only [A, g]
      split_ifs with h
      · have h1 : jl + g0 = jh := by omega
        rw [h1]; exact hjhe
      · have h1 : jh + (P.card - g0) = jl + P.card := by omega
        rw [h1, hper_e]; exact hjle
    have hgap : l ≤ P.card - g := by
      have h3l : 3 * l ≤ P.card := by omega
      dsimp only [g]; split_ifs with h
      · exact h
      · have h2 : P.card - l < g0 := by omega
        omega
    have hjinj : ∀ k k', k < P.card → k' < P.card →
        (A + k) % P.card = (A + k') % P.card → k = k' := by
      intro k k' hk hk' heq
      have hm : (A + k) ≡ (A + k') [MOD P.card] := by rw [Nat.ModEq, heq]
      have hm2 : k ≡ k' [MOD P.card] := Nat.ModEq.add_left_cancel' A hm
      exact Nat.ModEq.eq_of_lt_of_lt hm2 hk hk'
    have hAmod : (A + 0) % P.card = A := by
      rw [add_zero]
      apply Nat.mod_eq_of_lt
      dsimp only [A]; split_ifs <;> omega
    have hA_jl_or : A = jl ∨ A = jh := by
      dsimp only [A]; split_ifs <;> simp
    have hAgmod : (A + g) % P.card = if A = jl then jh else jl := by
      by_cases hc : l ≤ P.card - g0
      · have hA : A = jl := by dsimp only [A]; rw [if_pos hc]
        have hg : g = g0 := by dsimp only [g]; rw [if_pos hc]
        have h1 : jl + g0 = jh := by omega
        rw [if_pos hA, hA, hg, ← h1]
        apply Nat.mod_eq_of_lt
        omega
      · have hA : A = jh := by dsimp only [A]; rw [if_neg hc]
        have hg : g = P.card - g0 := by dsimp only [g]; rw [if_neg hc]
        rw [if_neg (by omega : ¬ A = jl), hA, hg]
        have h1 : jh + (P.card - g0) = jl + P.card := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt hjlr, Nat.mod_self, add_zero,
          Nat.mod_eq_of_lt hjlr]
    have hoth : ∀ k, 1 ≤ k → k < P.card → k ≠ g → ei (A + k) = 0 := by
      intro k hk1 hk2 hkne
      rw [hmod_e (A + k)]
      have hmlt := Nat.mod_lt (A + k) hPpos
      apply hzero_lh _ hmlt
      · intro heq
        by_cases hA : A = jl
        · have h1 : (A + k) % P.card = (A + 0) % P.card := by rw [heq, hAmod, hA]
          have := hjinj k 0 hk2 hPpos h1
          omega
        · have h1 : (A + k) % P.card = (A + g) % P.card := by rw [heq, hAgmod, if_neg hA]
          exact hkne (hjinj k g hk2 hg_lt h1)
      · intro heq
        by_cases hA : A = jl
        · have h1 : (A + k) % P.card = (A + g) % P.card := by rw [heq, hAgmod, if_pos hA]
          exact hkne (hjinj k g hk2 hg_lt h1)
        · have hAjh : A = jh := hA_jl_or.resolve_left hA
          have h1 : (A + k) % P.card = (A + 0) % P.card := by rw [heq, hAmod, hAjh]
          have := hjinj k 0 hk2 hPpos h1
          omega
    have hcong : ∀ k : ℕ, ei (A + k) = 0 ↔ (k % P.card ≠ 0 ∧ k % P.card ≠ g) := by
      intro k
      have hadd : (A + k) % P.card = (A + k % P.card) % P.card := by
        rw [Nat.add_mod A k P.card, Nat.add_mod A (k % P.card), Nat.mod_mod]
      have e1 : ei (A + k) = ei ((A + k % P.card) % P.card) := by
        rw [hmod_e (A + k), hadd]
      rw [e1]
      constructor
      · intro h0
        constructor
        · intro hk0
          rw [hk0, hAmod] at h0
          rw [hA_e] at h0
          omega
        · intro hkg
          rw [hkg] at h0
          have h1 : ei ((A + g) % P.card) = ei (A + g) := (hmod_e (A + g)).symm
          rw [h1, hAg_e] at h0
          omega
      · rintro ⟨h1, h2⟩
        apply hzero_lh
        · exact Nat.mod_lt _ hPpos
        · intro hm
          rcases hA_jl_or with hAjl | hAjh
          · rw [hAjl] at hm
            have h1' : (A + k % P.card) % P.card = (A + 0) % P.card := by
              rw [hAjl, hm, add_zero, Nat.mod_eq_of_lt hjlr]
            exact h1 (hjinj (k % P.card) 0 (Nat.mod_lt _ hPpos) hPpos h1')
          · have h1' : (A + k % P.card) % P.card = (A + g) % P.card := by
              rw [hm, hAgmod, if_neg (by omega : ¬ A = jl)]
            exact h2 (hjinj (k % P.card) g (Nat.mod_lt _ hPpos) hg_lt h1')
        · intro hm
          rcases hA_jl_or with hAjl | hAjh
          · have h1' : (A + k % P.card) % P.card = (A + g) % P.card := by
              rw [hm, hAgmod, if_pos hAjl]
            exact h2 (hjinj (k % P.card) g (Nat.mod_lt _ hPpos) hg_lt h1')
          · have h1' : (A + k % P.card) % P.card = (A + 0) % P.card := by
              rw [hm, hAmod, hAjh]
            have := hjinj (k % P.card) 0 (Nat.mod_lt _ hPpos) hPpos h1'
            omega
    have hg_le : g ≤ P.card - l := by omega
    have hrun2 : ∀ t, t < l - 2 → ei (A + g + 1 + t) = 0 := by
      intro t ht
      rw [show A + g + 1 + t = A + (g + 1 + t) by ring]
      apply (hcong (g + 1 + t)).mpr
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hy3 : y (A + g + 1) = 0 := hrun (A + g + 1) hrun2
    have hshift3 : (2 : ZMod l) ^ (P.card - g - 1) * y (A + P.card) = y (A + g + 1) := by
      have h := hshift (A + g + 1) (P.card - g - 1) (fun j hj => by
        rw [show A + g + 1 + j = A + (g + 1 + j) by ring]
        apply (hcong (g + 1 + j)).mpr
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      rwa [show A + g + 1 + (P.card - g - 1) = A + P.card by omega] at h
    have hyAr : y (A + P.card) = 0 := by
      rw [hy3] at hshift3
      rcases mul_eq_zero.mp hshift3 with h | h
      · exact absurd h (pow_ne_zero _ htwo)
      · exact h
    have hyA : y A = 0 := by
      have hy : y (A + P.card) = y A := by dsimp only [y]; rw [hper_p]
      rw [← hy]; exact hyAr
    have hyA1 : y (A + 1) = -1 := by
      have h := hy_step A
      rw [hyA, hdi3 A, hA_e, pow_one] at h
      have h2 : (2 : ZMod l) * y (A + 1) = -(2 : ZMod l) := by linear_combination h
      have h3 : (2 : ZMod l) * y (A + 1) = 2 * (-1) := by linear_combination h2
      exact mul_left_cancel₀ htwo h3
    have hyAg : 3 * y (A + g) = 2 := by
      have h := hy_step (A + g)
      rw [hy3, hdi3 (A + g), hAg_e, pow_one] at h
      linear_combination -h
    have hshift4 : (2 : ZMod l) ^ (g - 1) * y (A + g) = y (A + 1) := by
      have h := hshift (A + 1) (g - 1) (fun j hj => by
        rw [show A + 1 + j = A + (1 + j) by ring]
        apply (hcong (1 + j)).mpr
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      rwa [show A + 1 + (g - 1) = A + g by omega] at h
    have hX : (2 : ZMod l) ^ (g - 1) * y (A + g) = -1 := by
      rw [hshift4, hyA1]
    have h2g : (2 : ZMod l) ^ g = -3 := by
      have hcalc : (3 : ZMod l) * ((2 : ZMod l) ^ (g - 1) * y (A + g)) = (2 : ZMod l) ^ g := by
        calc (3 : ZMod l) * ((2 : ZMod l) ^ (g - 1) * y (A + g))
            = (2 : ZMod l) ^ (g - 1) * (3 * y (A + g)) := by ring
          _ = (2 : ZMod l) ^ (g - 1) * 2 := by rw [hyAg]
          _ = (2 : ZMod l) ^ g := by
                conv_rhs => rw [show g = (g - 1) + 1 by omega]
                rw [pow_succ]
      rw [hX] at hcalc
      rw [← hcalc]; ring
    have hgle : g ≤ (l - 1) / 2 := by
      by_contra hcon
      have hk : (l - 1) / 2 ≤ g - 1 := by omega
      have hs := hshift (A + 1) ((l - 1) / 2) (fun j hj => by
        rw [show A + 1 + j = A + (1 + j) by ring]
        apply (hcong (1 + j)).mpr
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [hprim_neg, hyA1] at hs
      have hyeq : y (A + 1 + (l - 1) / 2) = 1 := by
        have h3 : (-1 : ZMod l) * y (A + 1 + (l - 1) / 2) = (-1) * 1 := by
          rw [hs, mul_one]
        exact mul_left_cancel₀ (neg_ne_zero.mpr one_ne_zero) h3
      exact hno_l _ hyeq
    have hgt : g < d0 := by omega
    have hdg : (2 : ZMod l) ^ (d0 - g) = 1 := by
      have h1 : (2 : ZMod l) ^ d0 = (2 : ZMod l) ^ g * (2 : ZMod l) ^ (d0 - g) := by
        rw [← pow_add]; congr 1; omega
      rw [hdval, h2g] at h1
      have hne3 : (-3 : ZMod l) ≠ 0 := by
        have h3 : (3 : ZMod l) ≠ 0 := by
          intro h
          have h' := (ZMod.natCast_eq_zero_iff 3 l).mp h
          have := (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h'
          omega
        intro h0
        have : (3 : ZMod l) = 0 := by linear_combination -h0
        exact h3 this
      have h3' : (-3 : ZMod l) * 1 = (-3 : ZMod l) * (2 : ZMod l) ^ (d0 - g) := by
        rw [mul_one]; exact h1
      exact (mul_left_cancel₀ hne3 h3').symm
    have hdvd := hprim.dvd_of_pow_eq_one _ hdg
    have hlt1 : 0 < d0 - g := by omega
    have hlt2 : d0 - g < l - 1 := by omega
    have := Nat.le_of_dvd hlt1 hdvd
    omega


