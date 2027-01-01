import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
A squarefree fixed point with `r = 3 * l ^ a` prime factors (`l > 3` prime, `2` a primitive
root mod `l`, `2 ^ d = -3` with `(l - 1) / 2 < d < l - 1`) is impossible.

The prime cycle `2 * p (f i) + 1 = dd i * p i` has `prod dd = 2 ^ r + 1`.  We have
`v_3 (2 ^ r + 1) = 2` and every prime `q != 3` dividing `2 ^ r + 1` is `1 mod l`, so
`dd i = 3 ^ e i mod l` with `sum e i = 2`.  Put `Y i = p i + 1` in `ZMod l`; then
`Y i != 1` (no `p i` is divisible by `l`) and `2 * Y (f i) = dd i * (Y i - 1) + 1`, so a
unit step (`e i = 0`) halves `Y`.  Because `2` is a primitive root, a run of `l - 2` unit
steps starting at `Y != 0` runs through `Y / 2 ^ t` and hits `1`, impossible.  So every long
run of unit steps has `Y = 0` everywhere: with one multiplier `9` that contradicts the
special step itself, with two multipliers `3` it forces `2 ^ (b + 1) = -3` for the short run
`b`, hence `b + 1 = d` and the run hits `1` at `t = (l - 1) / 2` because `2 ^ ((l - 1)/2) = -1`.
-/

namespace Aux

theorem pow_two_mod27 {m : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    (2 : ZMod 27) ^ (3 * m) = 8 ∨ (2 : ZMod 27) ^ (3 * m) = 17 := by
  obtain ⟨k, rfl⟩ := hm
  have h3' : (2 * k + 1) % 3 ≠ 0 := by
    intro h; exact h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hm6 : (2 * k + 1) % 6 = 1 ∨ (2 * k + 1) % 6 = 5 := by omega
  have hsmall : 3 * ((2 * k + 1) % 6) < 18 := by omega
  have hdiv : 3 * (2 * k + 1) = 18 * ((2 * k + 1) / 6) + 3 * ((2 * k + 1) % 6) := by
    have := Nat.div_add_mod (2 * k + 1) 6
    omega
  have hmod : 3 * (2 * k + 1) % 18 = 3 * ((2 * k + 1) % 6) := by
    have h := Nat.mul_mod_mul_left 3 (2 * k + 1) 6
    simpa using h
  have hsplit : 3 * (2 * k + 1) = 18 * (3 * (2 * k + 1) / 18) + 3 * (2 * k + 1) % 18 := by
    have := Nat.div_add_mod (3 * (2 * k + 1)) 18
    omega
  have hpow18 : (2 : ZMod 27) ^ 18 = 1 := by decide
  have hred : (2 : ZMod 27) ^ (3 * (2 * k + 1)) = (2 : ZMod 27) ^ (3 * (2 * k + 1) % 18) := by
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul, hpow18, one_pow, one_mul]
  rw [hred, hmod]
  rcases hm6 with h | h
  · rw [h]; left; decide
  · rw [h]; right; decide

/-- `v_3 (2 ^ (3 * l ^ a) + 1) = 2`: divisible by `9`, not by `27`. -/
theorem nine_dvd_and_not_27 {l a r : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a)
    (hr : r = 3 * l ^ a) : 9 ∣ 2 ^ r + 1 ∧ ¬ 27 ∣ 2 ^ r + 1 := by
  have hlodd : Odd l := hl.odd_of_ne_two (by omega)
  have hm3 : ¬ 3 ∣ l ^ a := by
    intro h
    have h3l : 3 ∣ l := (show Nat.Prime 3 by decide).dvd_of_dvd_pow h
    have h3' : 3 = l := (Nat.prime_dvd_prime_iff_eq (by decide) hl).mp h3l
    omega
  have h := pow_two_mod27 hlodd.pow hm3
  have hcast : ((2 ^ (3 * l ^ a) + 1 : ℕ) : ZMod 27) = 9 ∨
      ((2 ^ (3 * l ^ a) + 1 : ℕ) : ZMod 27) = 18 := by
    rcases h with h | h
    · left; push_cast; rw [h]; norm_num
    · right; push_cast; rw [h]; norm_num
  rw [hr]
  have key : ∀ n : ℕ, (n : ZMod 27) = 9 ∨ (n : ZMod 27) = 18 → 9 ∣ n ∧ ¬ 27 ∣ n := by
    intro n hn
    rcases hn with h | h
    · have hv : (n : ZMod 27).val = (9 : ZMod 27).val := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at hv
      have h9 : (9 : ZMod 27).val = 9 := ZMod.val_natCast_of_lt (by norm_num : 9 < 27)
      have hmod : n % 27 = 9 := by omega
      refine ⟨?_, ?_⟩
      · have hq := Nat.div_add_mod n 27
        exact ⟨3 * (n / 27) + 1, by omega⟩
      · intro hd
        have := Nat.dvd_iff_mod_eq_zero.mp hd
        omega
    · have hv : (n : ZMod 27).val = (18 : ZMod 27).val := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at hv
      have h18 : (18 : ZMod 27).val = 18 := ZMod.val_natCast_of_lt (by norm_num : 18 < 27)
      have hmod : n % 27 = 18 := by omega
      refine ⟨?_, ?_⟩
      · have hq := Nat.div_add_mod n 27
        exact ⟨3 * (n / 27) + 2, by omega⟩
      · intro hd
        have := Nat.dvd_iff_mod_eq_zero.mp hd
        omega
  exact key _ hcast

/-- Every prime `q != 3` dividing `2 ^ r + 1` is `1 mod l`. -/
theorem prime_dvd_mod {l a r q : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a)
    (hr : r = 3 * l ^ a) (hq : q.Prime) (hq3 : q ≠ 3) (hd : q ∣ 2 ^ r + 1) :
    l ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hqa1 : 1 ≤ l ^ a := by have h := pow_ne_zero a hl.ne_zero; omega
  have hq2 : q ≠ 2 := by
    intro h; subst h
    obtain ⟨c, hc⟩ := hd
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    omega
  have hsum : (2 : ZMod q) ^ r + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ r + 1) q).mpr hd
  have hneg : (2 : ZMod q) ^ r = -1 := by linear_combination hsum
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hone : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact htwo h2
  set o := orderOf (2 : ZMod q) with ho
  have hodvd : o ∣ 2 * r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (2 : ZMod q) ^ (2 * r) = ((2 : ZMod q) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
    rw [hneg]; ring
  have hnotdvd : ¬ o ∣ r := by
    intro h
    obtain ⟨k, hk⟩ := h
    have h1 : (2 : ZMod q) ^ r = 1 := by
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hneg] at h1
    exact hone h1
  have hl_o : l ∣ o := by
    by_contra hlnot
    have hcop : Nat.Coprime o (l ^ a) := hl.coprime_pow_of_not_dvd hlnot
    have h1 : o ∣ 6 * l ^ a := by
      have h2 := hodvd
      rw [hr, show 2 * (3 * l ^ a) = 6 * l ^ a by ring] at h2
      exact h2
    have h1' : o ∣ l ^ a * 6 := by rwa [mul_comm] at h1
    have ho6 : o ∣ 6 := hcop.dvd_of_dvd_mul_left h1'
    have h2o : (2 : ZMod q) ^ 6 = 1 := by
      obtain ⟨k, hk⟩ := ho6
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    have hq63 : q ∣ 63 := by
      have h64 : ((64 : ℕ) : ZMod q) = 1 := by
        have h64' : ((64 : ℕ) : ZMod q) = (2 : ZMod q) ^ 6 := by
          push_cast
          ring
        rw [h64']; exact h2o
      have h63 : ((63 : ℕ) : ZMod q) = 0 := by
        have h' : ((63 : ℕ) : ZMod q) + 1 = ((64 : ℕ) : ZMod q) := by
          push_cast
          ring
        rw [h64] at h'
        linear_combination h'
      rwa [ZMod.natCast_eq_zero_iff] at h63
    have hq7 : q = 7 := by
      have h1 : q ∣ 3 * 21 := by
        have h63' : (3 * 21 : ℕ) = 63 := by norm_num
        rwa [h63']
      rcases hq.dvd_mul.mp h1 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h) hq3
      · have h2 : q ∣ 3 * 7 := by
          have h21' : (3 * 7 : ℕ) = 21 := by norm_num
          rwa [← h21'] at h
        rcases hq.dvd_mul.mp h2 with h' | h'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h') hq3
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h'
    subst hq7
    have h3r : 3 ∣ r := ⟨l ^ a, by rw [hr]⟩
    obtain ⟨k, hk⟩ := h3r
    have h1 : (2 : ZMod 7) ^ r = 1 := by
      rw [hk, pow_mul]
      have h27 : (2 : ZMod 7) ^ 3 = 1 := by
        have h8 : (2 : ZMod 7) ^ 3 = ((8 : ℕ) : ZMod 7) := by push_cast; ring
        rw [h8]
        have h81 : ((8 : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) :=
          (ZMod.natCast_eq_natCast_iff' 8 1 7).mpr (by norm_num)
        simpa using h81
      rw [h27, one_pow]
    rw [hneg] at h1
    exact hone h1
  have hoq : o ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  exact hl_o.trans hoq

/-- The multiplier `D` is `3 ^ (factorization 3)` modulo `l`. -/
theorem cast_dd {l a r : ℕ} (hl : l.Prime) (hl3 : 3 < l) (ha : 0 < a)
    (hr : r = 3 * l ^ a) {D : ℕ} (hD0 : D ≠ 0) (hD : D ∣ 2 ^ r + 1) :
    (D : ZMod l) = (3 : ZMod l) ^ (D.factorization 3) := by
  have hpe : D = ∏ q ∈ D.primeFactors, q ^ (D.factorization q) :=
    Nat.prod_primeFactors_pow_factorization hD0
  have hcast : (D : ZMod l) = ∏ q ∈ D.primeFactors, (q : ZMod l) ^ (D.factorization q) := by
    conv_lhs => rw [hpe]
    simp only [Nat.cast_prod, Nat.cast_pow]
  rw [hcast]
  have hq1 : ∀ q ∈ D.primeFactors, q ≠ 3 → (q : ZMod l) = 1 := by
    intro q hq hq3
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ 2 ^ r + 1 := (Nat.dvd_of_mem_primeFactors hq).trans hD
    have hlq : l ∣ q - 1 := prime_dvd_mod hl hl3 ha hr hqprime hq3 hqdvd
    obtain ⟨t, ht⟩ := hlq
    have hqeq : q = l * t + 1 := by
      have hq2 : 2 ≤ q := hqprime.two_le
      omega
    rw [hqeq]
    push_cast
    simp [ZMod.natCast_self]
  by_cases h3mem : 3 ∈ D.primeFactors
  · rw [← Finset.mul_prod_erase D.primeFactors (fun q => (q : ZMod l) ^ (D.factorization q)) h3mem]
    have hrest : ∏ q ∈ D.primeFactors.erase 3, (q : ZMod l) ^ (D.factorization q) = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      have hq' : q ∈ D.primeFactors := Finset.mem_of_mem_erase hq
      have hqne : q ≠ 3 := Finset.ne_of_mem_erase hq
      rw [hq1 q hq' hqne, one_pow]
    rw [hrest, mul_one]
    push_cast
    rfl
  · have hfac0 : D.factorization 3 = 0 := by
      have hnd : ¬ 3 ∣ D := fun h =>
        h3mem ((show Nat.Prime 3 by decide).mem_primeFactors h hD0)
      rw [Nat.factorization_eq_zero_iff]
      exact Or.inr (Or.inl hnd)
    rw [hfac0, pow_zero]
    apply Finset.prod_eq_one
    intro q hq
    have hqne : q ≠ 3 := fun h => h3mem (h ▸ hq)
    rw [hq1 q hq hqne, one_pow]

end Aux

open Finset Function
open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hs hex hfix
  rcases hex with ⟨l, a, hl, hl3, ha, hcard, hprim, d, hdlo, hdhi, hdval⟩
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  have hlodd : Odd l := hl.odd_of_ne_two (by omega)
  have hl2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have h2 : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2
    omega
  have hneg1 : (-1 : ZMod l) ≠ 0 := by
    intro h
    exact hl2 (by linear_combination -2 * h)
  have hqa1 : 1 ≤ l ^ a := by have h := pow_ne_zero a hl.ne_zero; omega
  have hla : l ≤ l ^ a := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ (a' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- the prime set
  have hcardP : n.primeFactors.card = 3 * l ^ a := hcard
  have hcard_pos : 0 < n.primeFactors.card := by omega
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hcardP; simp at hcardP; omega
  haveI : Nonempty n.primeFactors := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨⟨x, hx⟩⟩
  let p : n.primeFactors → ℕ := fun i => (i : ℕ)
  have hpP : ∀ i : n.primeFactors, (p i).Prime := fun i => Nat.prime_of_mem_primeFactors i.2
  have hinj : Injective p := Subtype.val_injective
  have hprod : (∏ i : n.primeFactors, (2 * p i + 1)) =
      (2 ^ Fintype.card n.primeFactors + 1) * ∏ i : n.primeFactors, p i := by
    have h1 : (∏ i : n.primeFactors, (2 * p i + 1)) =
        ∏ q ∈ n.primeFactors, (2 * q + 1) :=
      Finset.prod_coe_sort n.primeFactors (fun q => 2 * q + 1)
    have h2 : (∏ i : n.primeFactors, p i) = ∏ q ∈ n.primeFactors, q :=
      Finset.prod_coe_sort n.primeFactors (fun q => q)
    rw [h1, h2]
    have hc : Fintype.card n.primeFactors = n.primeFactors.card := by simp
    rw [hc]
    exact OMA.R_OeisA245211_conjecture_R2.squarefree_fixed_point_product hs hfix
  set r := Fintype.card n.primeFactors with hrdef
  have hr : r = 3 * l ^ a := by rw [hrdef]; simpa using hcardP
  have hodd : Odd r := by
    rw [hr]
    exact Odd.mul (by decide : Odd 3) hlodd.pow
  have hr3 : 3 ≤ r := by rw [hr]; omega
  -- build the cycle
  have hexf : ∀ i : n.primeFactors, ∃ j : n.primeFactors, p i ∣ 2 * p j + 1 ∧
      ((∃ k : n.primeFactors, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    intro i
    by_cases h : ∃ k : n.primeFactors, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hd : p i ∣ ∏ j : n.primeFactors, p j := dvd_prod_of_mem p (mem_univ i)
      have hL : p i ∣ ∏ j : n.primeFactors, (2 * p j + 1) := by
        rw [hprod]; exact dvd_mul_of_dvd_right hd _
      obtain ⟨j, _, hj⟩ := ((hpP i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose f hf hf2 using hexf
  choose dd hdd using hf
  have hdvd : ∀ i, p i ∣ 2 * p (f i) + 1 := fun i => ⟨dd i, hdd i⟩
  obtain ⟨hbij, hperiod⟩ := orbit_length p hpP hinj f hdvd hprod
  have hlarge (i : n.primeFactors) : 2 ^ (r - 1) < p i :=
    large_prime p hpP (by omega) hprod i
  have hprod_d : (∏ i, dd i) = 2 ^ r + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hpP i).pos)
    calc
      (∏ i, p i) * (∏ i, dd i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by rw [hdd i]
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ r + 1) := by rw [hprod, mul_comm]
  have hd_dvd (i : n.primeFactors) : dd i ∣ 2 ^ r + 1 := by
    rw [← hprod_d]; exact dvd_prod_of_mem dd (mem_univ i)
  have hdd_ne0 (i : n.primeFactors) : dd i ≠ 0 := by
    intro h
    have h1 := hdd i
    rw [h, mul_zero] at h1
    have := (hpP (f i)).pos
    omega
  have hpgt (i : n.primeFactors) : l < p i := by
    have h1 := hlarge i
    have hl_le : l ≤ 2 ^ (r - 1) := by
      calc l ≤ 2 ^ l := (Nat.lt_two_pow_self (n := l)).le
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Y and the dynamics
  set Y : n.primeFactors → ZMod l := fun i => (p i : ZMod l) + 1 with hYdef
  set e : n.primeFactors → ℕ := fun i => (dd i).factorization 3 with hedef
  set S : Finset n.primeFactors := Finset.univ.filter (fun i => 1 ≤ e i) with hSdef
  have hcast_dd : ∀ i, (dd i : ZMod l) = (3 : ZMod l) ^ e i := fun i => by
    simp only [hedef]
    exact Aux.cast_dd hl hl3 ha hr (hdd_ne0 i) (hd_dvd i)
  have hY_ne_one : ∀ i, Y i ≠ 1 := by
    intro i h
    have h0 : (p i : ZMod l) = 0 := by
      simp only [hYdef] at h
      linear_combination h
    have hd : l ∣ p i := (ZMod.natCast_eq_zero_iff (p i) l).mp h0
    have hpeq : p i = l := ((Nat.prime_dvd_prime_iff_eq hl (hpP i)).mp hd).symm
    have := hpgt i
    omega
  have hstep : ∀ i : n.primeFactors, 2 * Y (f i) = (dd i : ZMod l) * (Y i - 1) + 1 := by
    intro i
    have hc := congrArg (fun x : ℕ => (x : ZMod l)) (hdd i)
    push_cast at hc
    simp only [hYdef]
    linear_combination hc
  have hsum_e : ∑ i, e i = 2 := by
    have hfac : (∏ i : n.primeFactors, dd i).factorization 3 = ∑ i, e i := by
      have h := Nat.factorization_prod (S := Finset.univ) (g := dd) (fun i _ => hdd_ne0 i)
      have h3 := congrArg (fun f : ℕ →₀ ℕ => f 3) h
      simp only [Finsupp.finsetSum_apply] at h3
      simpa [hedef] using h3
    rw [← hfac, hprod_d]
    have hv := Aux.nine_dvd_and_not_27 hl hl3 ha hr
    have hpos : 2 ^ r + 1 ≠ 0 := by positivity
    have h1 : 3 ^ 2 ∣ 2 ^ r + 1 := by simpa using hv.1
    have h2 : 2 ≤ (2 ^ r + 1).factorization 3 :=
      ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization hpos).mp h1
    have h3 : ¬ 3 ≤ (2 ^ r + 1).factorization 3 := by
      intro hle
      have hh : 3 ^ 3 ∣ 2 ^ r + 1 :=
        ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization hpos).mpr hle
      exact hv.2 (by simpa using hh)
    omega
  have hS_card : S.card ≤ 2 := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, e i := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [hSdef, mem_filter, mem_univ, true_and] at hi
        exact hi
      _ ≤ ∑ i, e i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro i _ _; exact Nat.zero_le _
      _ = 2 := hsum_e
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ i, e i = 0 := by
      intro i
      have : i ∉ S := by rw [h]; simp
      simp only [hSdef, mem_filter, mem_univ, true_and, not_le] at this
      omega
    have h0 : ∑ i, e i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
    rw [h0] at hsum_e
    simp at hsum_e
  -- chain lemma
  have hchain : ∀ (i : n.primeFactors) (m : ℕ), (∀ t < m, f^[t] i ∉ S) →
      ∀ j ≤ m, Y (f^[j] i) * (2 : ZMod l) ^ j = Y i := by
    intro i m hm j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjt : j < m := by omega
      have h1 := ih (by omega)
      have hns : f^[j] i ∉ S := hm j hjt
      have he0 : e (f^[j] i) = 0 := by
        simp only [hSdef, mem_filter, mem_univ, true_and, not_le] at hns
        omega
      have hdd1 : (dd (f^[j] i) : ZMod l) = 1 := by
        rw [hcast_dd (f^[j] i), he0]; norm_num
      have hs' := hstep (f^[j] i)
      rw [hdd1, one_mul, sub_add_cancel] at hs'
      have h2 : Y (f^[j+1] i) * 2 = Y (f^[j] i) := by
        rw [iterate_succ_apply'] 
        rw [mul_comm]
        exact hs'
      calc Y (f^[j+1] i) * (2 : ZMod l) ^ (j+1)
          = (Y (f^[j+1] i) * 2) * (2 : ZMod l) ^ j := by rw [pow_succ]; ring
        _ = Y (f^[j] i) * (2 : ZMod l) ^ j := by rw [h2]
        _ = Y i := h1
  -- sweep lemma
  have sweep : ∀ (i : n.primeFactors) (m : ℕ), l - 2 ≤ m → Y i ≠ 0 →
      (∀ t < m, f^[t] i ∉ S) → False := by
    intro i m hm hY hnot
    haveI : NeZero (l - 1) := ⟨by omega⟩
    obtain ⟨t, ht, htY⟩ :=
      hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hY)
    have htm : t ≤ m := by omega
    have h1 := hchain i m hnot t htm
    rw [← htY] at h1
    have h2 : Y (f^[t] i) = 1 := by
      have h3 : Y (f^[t] i) * (2 : ZMod l) ^ t = 1 * (2 : ZMod l) ^ t := by
        rw [h1, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero t hl2) h3
    exact hY_ne_one (f^[t] i) h2
  have hhalf : (2 : ZMod l) ^ ((l - 1) / 2) = -1 := by
    have hsq : ((2 : ZMod l) ^ ((l - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2 : (l - 1) / 2 * 2 = l - 1 := by
        obtain ⟨k, hk⟩ := hlodd; omega
      rw [h2, ZMod.pow_card_sub_one_eq_one hl2]
    rcases sq_eq_one_iff.mp hsq with h | h
    · exfalso
      have hdvd := (hprim.pow_eq_one_iff_dvd ((l - 1) / 2)).mp h
      have hpos : 1 ≤ (l - 1) / 2 := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · exact h
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hS12 : S.card = 1 ∨ S.card = 2 := by
    by_contra h
    push_neg at h
    omega
  rcases hS12 with hS1 | hS2
  · -- one special step
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hS1
    have hi0S : i0 ∈ S := by rw [hi0]; simp
    have hoth : ∀ i, i ≠ i0 → e i = 0 := by
      intro i hi
      have hni : i ∉ S := by rw [hi0]; simp [hi]
      simp only [hSdef, mem_filter, mem_univ, true_and, not_le] at hni
      omega
    have hei0 : e i0 = 2 := by
      have hsum1 : ∑ i, e i = e i0 :=
        Finset.sum_eq_single i0 (fun i _ hi => hoth i hi)
          (fun h => absurd (Finset.mem_univ i0) h)
      omega
    have hunit : ∀ t, 1 ≤ t → t < r → f^[t] i0 ∉ S := by
      intro t ht1 htr hmem
      rw [hi0, mem_singleton] at hmem
      have hlt : t < minimalPeriod f i0 := by rw [hperiod i0]; exact htr
      have h0 : 0 < minimalPeriod f i0 := by rw [hperiod i0]; omega
      have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hlt h0).mp
        (by rw [iterate_zero_apply]; exact hmem)
      omega
    have hx_unit : ∀ t < r - 1, f^[t] (f i0) ∉ S := by
      intro t ht
      rw [← iterate_succ_apply f t i0]
      exact hunit (t + 1) (by omega) (by omega)
    have hfr : f^[r - 1] (f i0) = i0 := by
      rw [← iterate_succ_apply f (r - 1) i0]
      rw [show (r - 1).succ = r by omega]
      have := iterate_minimalPeriod (f := f) (x := i0)
      rwa [hperiod i0] at this
    have hYeq : Y i0 * (2 : ZMod l) ^ (r - 1) = Y (f i0) := by
      have h := hchain (f i0) (r - 1) hx_unit (r - 1) (le_refl _)
      rwa [hfr] at h
    by_cases hYx : Y (f i0) = 0
    · have hYi0 : Y i0 = 0 := by
        rw [hYx] at hYeq
        exact (mul_eq_zero.mp hYeq).resolve_right (pow_ne_zero _ hl2)
      have hdd9 : (dd i0 : ZMod l) = 9 := by
        rw [hcast_dd i0, hei0]; norm_num
      have hs0 := hstep i0
      rw [hdd9, hYi0, hYx] at hs0
      have h8 : ((8 : ℕ) : ZMod l) = 0 := by
        push_cast
        linear_combination hs0
      have hl8 : l ∣ 8 := (ZMod.natCast_eq_zero_iff 8 l).mp h8
      have h23 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h23] at hl8
      have hl2d : l ∣ 2 := hl.dvd_of_dvd_pow hl8
      have hl2' : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2d
      omega
    · exact sweep (f i0) (r - 1) (by omega) hYx hx_unit
  · -- two special steps
    obtain ⟨i0, i1, hne01, hS2eq⟩ := Finset.card_eq_two.mp hS2
    have hi0S : i0 ∈ S := by rw [hS2eq]; simp
    have hi1S : i1 ∈ S := by rw [hS2eq]; simp
    have hpair : e i0 + e i1 ≤ ∑ i, e i := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := e)
        (show ({i0, i1} : Finset n.primeFactors) ⊆ Finset.univ from Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne01] at h
    have he_i0 : e i0 = 1 := by
      have h1 : 1 ≤ e i0 := by
        simpa only [hSdef, mem_filter, mem_univ, true_and] using hi0S
      have h2 : 1 ≤ e i1 := by
        simpa only [hSdef, mem_filter, mem_univ, true_and] using hi1S
      omega
    have he_i1 : e i1 = 1 := by
      have h1 : 1 ≤ e i0 := by
        simpa only [hSdef, mem_filter, mem_univ, true_and] using hi0S
      have h2 : 1 ≤ e i1 := by
        simpa only [hSdef, mem_filter, mem_univ, true_and] using hi1S
      omega
    have hdd0 : (dd i0 : ZMod l) = 3 := by rw [hcast_dd i0, he_i0]; norm_num
    have hdd1 : (dd i1 : ZMod l) = 3 := by rw [hcast_dd i1, he_i1]; norm_num
    -- covering and position of i1
    have hcover : ∀ y : n.primeFactors, ∃ j, j < r ∧ f^[j] i0 = y := by
      intro y
      have himg : ((Finset.range r).image (fun j => f^[j] i0)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hinjon : Set.InjOn (fun j => f^[j] i0) ↑(Finset.range r) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          have ha' : a < minimalPeriod f i0 := by rw [hperiod i0]; exact ha
          have hb' : b < minimalPeriod f i0 := by rw [hperiod i0]; exact hb
          exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').mp hab
        rw [Finset.card_image_of_injOn hinjon, Finset.card_range]
      have : y ∈ ((Finset.range r).image (fun j => f^[j] i0)) := by
        rw [himg]; exact mem_univ y
      obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp this
      exact ⟨j, Finset.mem_range.mp hj, hj'⟩
    obtain ⟨g, hgr, hg⟩ := hcover i1
    have hgpos : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with h0 | h
      · rw [h0, iterate_zero_apply] at hg
        exact absurd hg hne01
      · exact h
    have hperiod0 := hperiod i0
    have hunit1 : ∀ t, 1 ≤ t → t < g → f^[t] i0 ∉ S := by
      intro t ht1 htg hmem
      rw [hS2eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · have hlt : t < minimalPeriod f i0 := by rw [hperiod0]; omega
        have h0 : 0 < minimalPeriod f i0 := by rw [hperiod0]; omega
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hlt h0).mp
          (by rw [iterate_zero_apply]; exact h)
        omega
      · have ht' : t < minimalPeriod f i0 := by rw [hperiod0]; omega
        have hg' : g < minimalPeriod f i0 := by rw [hperiod0]; omega
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod ht' hg').mp (h.trans hg.symm)
        omega
    have hunit2 : ∀ t, g < t → t < r → f^[t] i0 ∉ S := by
      intro t htg htr hmem
      rw [hS2eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · have hlt : t < minimalPeriod f i0 := by rw [hperiod0]; omega
        have h0 : 0 < minimalPeriod f i0 := by rw [hperiod0]; omega
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hlt h0).mp
          (by rw [iterate_zero_apply]; exact h)
        omega
      · have ht' : t < minimalPeriod f i0 := by rw [hperiod0]; omega
        have hg' : g < minimalPeriod f i0 := by rw [hperiod0]; omega
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod ht' hg').mp (h.trans hg.symm)
        omega
    -- the two arcs
    have hx_unit : ∀ t < g - 1, f^[t] (f i0) ∉ S := by
      intro t ht
      rw [← iterate_succ_apply f t i0]
      exact hunit1 (t + 1) (by omega) (by omega)
    have hy_unit : ∀ t < r - 1 - g, f^[t] (f i1) ∉ S := by
      intro t ht
      have hy' : f^[t] (f i1) = f^[t + 1] i1 := by rw [← iterate_succ_apply f t i1]
      have hg' : i1 = f^[g] i0 := hg.symm
      have h3 : f^[t + 1] i1 = f^[t + 1] (f^[g] i0) := by rw [hg']
      have h4 : f^[t + 1] (f^[g] i0) = f^[(t + 1) + g] i0 := by
        rw [← iterate_add_apply]
      have h5 : (t + 1) + g = t + g + 1 := by omega
      rw [hy', h3, h4, h5]
      exact hunit2 (t + g + 1) (by omega) (by omega)
    have hfx : f^[g - 1] (f i0) = i1 := by
      rw [← iterate_succ_apply f (g - 1) i0]
      rw [show (g - 1).succ = g by omega]
      exact hg
    have hfy : f^[r - 1 - g] (f i1) = i0 := by
      have h1 : r - 1 - g + 1 = r - g := by omega
      have h2 : f^[r - 1 - g] (f i1) = f^[r - 1 - g + 1] i1 := by
        rw [← iterate_succ_apply f (r - 1 - g) i1]
      have h3 : f^[r - g] i1 = f^[r - g] (f^[g] i0) := by rw [hg]
      have h4 : f^[r - g] (f^[g] i0) = f^[(r - g) + g] i0 := by
        rw [← iterate_add_apply]
      have h5 : (r - g) + g = r := by omega
      rw [h2, h1, h3, h4, h5]
      have := iterate_minimalPeriod (f := f) (x := i0)
      rwa [hperiod0] at this
    have hA : Y i1 * (2 : ZMod l) ^ (g - 1) = Y (f i0) := by
      have h := hchain (f i0) (g - 1) hx_unit (g - 1) (le_refl _)
      rwa [hfx] at h
    have hB : Y i0 * (2 : ZMod l) ^ (r - 1 - g) = Y (f i1) := by
      have h := hchain (f i1) (r - 1 - g) hy_unit (r - 1 - g) (le_refl _)
      rwa [hfy] at h
    -- arithmetic: one arc is long
    have hsum_arcs : (g - 1) + (r - 1 - g) = r - 2 := by omega
    have hr_ge : 3 * l ≤ r := by rw [hr]; omega
    -- the multiplier-3 relations
    have hst0 := hstep i0
    rw [hdd0] at hst0
    have hst1 := hstep i1
    rw [hdd1] at hst1
    have harc_or : l - 2 ≤ g - 1 ∨ l - 2 ≤ r - 1 - g := by
      by_contra h
      push_neg at h
      omega
    rcases harc_or with hAarc | hBarc
    · -- first arc is long
      by_cases hYx0 : Y (f i0) = 0
      · have hYi1 : Y i1 = 0 := by
          rw [hYx0] at hA
          exact (mul_eq_zero.mp hA).resolve_right (pow_ne_zero _ hl2)
        have hYy : Y (f i1) = -1 := by
          rw [hYi1] at hst1
          have h2 : (2 : ZMod l) * Y (f i1) = 2 * (-1) := by rw [hst1]; ring
          exact mul_left_cancel₀ hl2 h2
        by_cases hBarc' : l - 2 ≤ r - 1 - g
        · exact sweep (f i1) (r - 1 - g) hBarc' (by rw [hYy]; exact hneg1) hy_unit
        · -- second arc short: b = r-1-g, 3*Y i0 = 2, Y i0 * 2^b = -1 -> 2^(b+1) = -3
          push_neg at hBarc'
          have h3Y0 : (3 : ZMod l) * Y i0 = 2 := by
            rw [hYx0] at hst0
            linear_combination -hst0
          have hY0b : Y i0 * (2 : ZMod l) ^ (r - 1 - g) = -1 := by
            rw [hB, hYy]
          have h2b : (2 : ZMod l) ^ (r - 1 - g + 1) = -3 := by
            calc (2 : ZMod l) ^ (r - 1 - g + 1)
                = (2 : ZMod l) * (2 : ZMod l) ^ (r - 1 - g) := by rw [pow_succ']
              _ = ((3 : ZMod l) * Y i0) * (2 : ZMod l) ^ (r - 1 - g) := by rw [h3Y0]
              _ = 3 * (Y i0 * (2 : ZMod l) ^ (r - 1 - g)) := by ring
              _ = 3 * (-1) := by rw [hY0b]
              _ = -3 := by ring
          have hbd : r - 1 - g + 1 = d := by
            have h1 : (2 : ZMod l) ^ (r - 1 - g + 1) = (2 : ZMod l) ^ d := by
              rw [h2b, hdval]
            exact hprim.pow_inj (by omega) hdhi h1
          have hbge : (l - 1) / 2 ≤ r - 1 - g := by omega
          have hch := hchain (f i1) (r - 1 - g) hy_unit ((l - 1) / 2) hbge
          rw [hYy, hhalf] at hch
          have hY1 : Y (f^[(l - 1) / 2] (f i1)) = 1 := by linear_combination -hch
          exact hY_ne_one _ hY1
      · exact sweep (f i0) (g - 1) hAarc hYx0 hx_unit
    · -- second arc is long
      by_cases hYy0 : Y (f i1) = 0
      · have hYi0 : Y i0 = 0 := by
          rw [hYy0] at hB
          exact (mul_eq_zero.mp hB).resolve_right (pow_ne_zero _ hl2)
        have hYx : Y (f i0) = -1 := by
          rw [hYi0] at hst0
          have h2 : (2 : ZMod l) * Y (f i0) = 2 * (-1) := by rw [hst0]; ring
          exact mul_left_cancel₀ hl2 h2
        by_cases hAarc' : l - 2 ≤ g - 1
        · exact sweep (f i0) (g - 1) hAarc' (by rw [hYx]; exact hneg1) hx_unit
        · push_neg at hAarc'
          have h3Y1 : (3 : ZMod l) * Y i1 = 2 := by
            rw [hYy0] at hst1
            linear_combination -hst1
          have hY1a : Y i1 * (2 : ZMod l) ^ (g - 1) = -1 := by
            rw [hA, hYx]
          have h2a : (2 : ZMod l) ^ (g - 1 + 1) = -3 := by
            calc (2 : ZMod l) ^ (g - 1 + 1)
                = (2 : ZMod l) * (2 : ZMod l) ^ (g - 1) := by rw [pow_succ']
              _ = ((3 : ZMod l) * Y i1) * (2 : ZMod l) ^ (g - 1) := by rw [h3Y1]
              _ = 3 * (Y i1 * (2 : ZMod l) ^ (g - 1)) := by ring
              _ = 3 * (-1) := by rw [hY1a]
              _ = -3 := by ring
          have hgd : g - 1 + 1 = d := by
            have h1 : (2 : ZMod l) ^ (g - 1 + 1) = (2 : ZMod l) ^ d := by
              rw [h2a, hdval]
            exact hprim.pow_inj (by omega) hdhi h1
          have hage : (l - 1) / 2 ≤ g - 1 := by omega
          have hch := hchain (f i0) (g - 1) hx_unit ((l - 1) / 2) hage
          rw [hYx, hhalf] at hch
          have hY1 : Y (f^[(l - 1) / 2] (f i0)) = 1 := by linear_combination -hch
          exact hY_ne_one _ hY1
      · exact sweep (f i1) (r - 1 - g) hBarc hYy0 hy_unit
