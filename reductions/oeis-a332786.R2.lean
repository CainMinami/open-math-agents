import OMAStatements.S_oeis_a332786

-- Reduction oeis-a332786.R2 of A332786: a(n) = numerator(-1/n + Sum_{k=1..n} 2^(k-1)/k).
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a332786_R2

open OMA.S_oeis_a332786
open Finset

-- The prefix method is related to the counting argument of @Deldor14
-- https://github.com/Deldor14/open-math-agents/tree/c8fdd36eb028c7f17f2e3a3da993477faf33754d/supplements/2026-12-12/A332786-pseudoprime-count
-- We prove only the congruence needed for descent, directly from LTE.
-- We work with twice the weighted harmonic sum throughout.
private theorem padic_small_quotient_of_lt_val {p x y : ℕ} [hp : Fact p.Prime] (hx : x ≠ 0) (hy : y ≠ 0)
    (h : padicValNat p y < padicValNat p x) : padicNorm p ((x:ℚ)/y) < 1 := by
  rw [padicNorm.div, div_lt_one (lt_of_le_of_ne (padicNorm.nonneg _)
    (padicNorm.nonzero (Nat.cast_ne_zero.mpr hy)).symm)]
  rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr hx),
      padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr hy),
      padicValRat.of_nat, padicValRat.of_nat]
  exact zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)

private theorem diff_term {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p) (j : ℕ) (hj : 0 < j) :
    padicNorm p (((2:ℚ)^(p*j)-2^j)/j) < 1 := by
  have hodd := hp.out.odd_of_ne_two (by omega)
  have hn : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc : Nat.Coprime 2 p := (hp.out.coprime_iff_not_dvd.mpr hn).symm
  have hm := (Nat.ModEq.pow_card_sub_one_eq_one hp.out hc).mul_right 2
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), one_mul] at hm
  have hlt : 2 < 2^p := by have := Nat.lt_two_pow_self (n := p); omega
  have hd : p ∣ 2^p-2 := (Nat.modEq_iff_dvd' hlt.le).mp hm.symm
  have hl : (1:ℕ) ≤ padicValNat p (2^p-2) :=
    (padicValNat_dvd_iff_le (by omega : 2^p-2 ≠ 0)).mp (by simpa using hd)
  have hlt' : 2^j < (2^p)^j := Nat.pow_lt_pow_left hlt hj.ne'
  have ht := padicValNat.pow_sub_pow hodd hlt hd
    (show ¬ p ∣ 2^p from fun h => hn (hp.out.dvd_of_dvd_pow h)) hj.ne'
  have hu : padicValNat p j < padicValNat p ((2^p)^j - 2^j) := by omega
  have hf := padic_small_quotient_of_lt_val (by omega : (2^p)^j-2^j ≠ 0) hj.ne' hu
  rw [Nat.cast_sub hlt'.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul] at hf
  exact hf

private theorem even_term (j : ℕ) (hj : 0 < j) : padicNorm 2 ((2:ℚ)^j/j) < 1 := by
  have hn : ¬ 2^j ∣ j := Nat.not_dvd_of_pos_of_lt hj Nat.lt_two_pow_self
  have ht : padicValNat 2 j < j := lt_of_not_ge fun h =>
    hn ((padicValNat_dvd_iff_le hj.ne').mpr h)
  have hu : padicValNat 2 j < padicValNat 2 (2^j) := by
    rwa [padicValNat.pow, padicValNat.self (by decide : 1 < 2), mul_one]
  simpa using padic_small_quotient_of_lt_val (by positivity : (2:ℕ)^j ≠ 0) hj.ne' hu

private theorem step_descent {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p)
    (T : ℕ → ℚ) (h0 : T 0 = 0) (ht : ∀ n, T (n+1) = T n + 2^(n+1) / (n+1 : ℕ)) (n : ℕ) :
    padicNorm p (p * T n - T (n/p)) < 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : 0 < p := hp.out.pos
    rw [ht n, Nat.succ_div]
    by_cases he : p ∣ n+1
    · rw [if_pos he,ht]
      let j := n / p + 1
      have heq : n+1 = p*j := by
        have hf := Nat.mul_div_cancel' he
        rw [Nat.succ_div, if_pos he] at hf
        exact hf.symm
      have hg : 0 < j := Nat.succ_pos _
      have hs : (p:ℚ)*(2^(n+1)/(n+1 : ℕ)) - 2^j/j = ((2:ℚ)^(p*j)-2^j)/j := by
        rw [heq, Nat.cast_mul]
        have hx : (p:ℚ) ≠ 0 := by positivity
        have hy : (j:ℚ) ≠ 0 := by positivity
        field_simp
      have hsum := lt_of_le_of_lt (padicNorm.nonarchimedean (p := p))
        (max_lt ih (diff_term h3 j hg))
      rw [← hs] at hsum
      change padicNorm p (_ - (T (n/p) + 2^j / j)) < 1
      refine lt_of_eq_of_lt ?_ hsum
      congr 1
      ring
    · rw [if_neg he, add_zero]
      have hsmall : padicNorm p ((p:ℚ) * (2^(n+1)/(n+1 : ℕ))) < 1 := by
        rw [padicNorm.mul, padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr he, div_one]
        have hle : padicNorm p ((2:ℚ)^(n+1)) ≤ 1 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (padicNorm.of_nat (p := p) (2^(n+1)))
        exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) hle)
          (padicNorm.padicNorm_p_lt_one hp.out.one_lt)
      have hsum := lt_of_le_of_lt (padicNorm.nonarchimedean (p := p)) (max_lt ih hsmall)
      refine lt_of_eq_of_lt ?_ hsum
      congr 1
      ring

-- The quotient E(k) = T(k) - 2/k inherits small norm under exact
-- division by p. For p-free r, small E(r) forces small T(floor(r/p)).
private theorem small_scaled {p : ℕ} [Fact p.Prime] {x : ℚ} (c : ℕ)
    (h : padicNorm p x < 1) : padicNorm p ((c:ℚ)*x) < 1 := by
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)) h

private theorem strip_power {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p)
    (T : ℕ → ℚ) (h0 : T 0 = 0) (ht : ∀ n, T (n+1) = T n + 2^(n+1) / (n+1 : ℕ))
    (e r : ℕ) (hr : 0 < r)
    (h : padicNorm p (T (p^e*r) - 2/(p^e*r : ℕ)) < 1) :
    padicNorm p (T r - 2/r) < 1 := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    have hd := step_descent h3 T h0 ht (p*(p^e*r))
    rw [Nat.mul_div_cancel_left _ hp.out.pos] at hd
    have hsub := lt_of_le_of_lt (padicNorm.sub (p := p)) (max_lt (small_scaled p h) hd)
    refine lt_of_eq_of_lt ?_ hsub
    congr 1
    have hn : 0 < p := hp.out.pos
    rw [Nat.cast_mul p (p^e*r)]
    field_simp
    ring

private theorem short_part {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p)
    (T : ℕ → ℚ) (h0 : T 0 = 0) (ht : ∀ n, T (n+1) = T n + 2^(n+1) / (n+1 : ℕ))
    (B : ℕ) (hB : 0 < B) (hNZ : ∀ i, B ≤ i → i < p*B → ¬ padicNorm p (T i) < 1)
    (r : ℕ) (hr : ¬ p ∣ r) (h : padicNorm p (T r - 2/r) < 1) : r < p*B := by
  have below (n : ℕ) (hsmall : padicNorm p (T n) < 1) : n < B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra! hn
      have hn' := lt_of_lt_of_le hB hn
      have hl : p*B ≤ n := le_of_not_gt (fun hlt => hNZ _ hn hlt hsmall)
      have hd := step_descent h3 T h0 ht n
      have hh := lt_of_le_of_lt (padicNorm.sub (p := p)) (max_lt (small_scaled p hsmall) hd)
      rw [sub_sub_cancel] at hh
      exact (ih _ (Nat.div_lt_self hn' hp.out.one_lt) hh).not_ge
        ((Nat.le_div_iff_mul_le hp.out.pos).mpr (by rwa [mul_comm]))
  have hratio : padicNorm p (2/(r:ℚ)) ≤ 1 := by
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr hr, div_one]
    exact_mod_cast padicNorm.of_nat (p := p) 2
  have hl : padicNorm p (T r) ≤ 1 := by
    have hn := (padicNorm.nonarchimedean (p := p)).trans (max_le h.le hratio)
    rwa [sub_add_cancel] at hn
  have hmul : padicNorm p (p*T r) < 1 := by
    rw [padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) hl)
      (padicNorm.padicNorm_p_lt_one hp.out.one_lt)
  have hd := step_descent h3 T h0 ht r
  have hh := lt_of_le_of_lt (padicNorm.sub (p := p)) (max_lt hmul hd)
  rw [sub_sub_cancel] at hh
  exact lt_of_not_ge fun hle => (below _ hh).not_ge
    ((Nat.le_div_iff_mul_le hp.out.pos).mpr (by rwa [mul_comm]))

private theorem twice_weight (m : ℕ) :
    2 * ((-1/m : ℚ) + ∑ i ∈ Icc 1 m, (2:ℚ)^(i-1)/i) =
      (∑ i ∈ Icc 1 m, (2:ℚ)^i/i) - 2/m := by
  rw [mul_add, Finset.mul_sum]
  have he : (∑ i ∈ Icc 1 m, 2 * ((2:ℚ)^(i-1)/i)) = ∑ i ∈ Icc 1 m, (2:ℚ)^i/i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  rw [he]; ring

private theorem to_numerator {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p) (m : ℕ)
    (h : padicNorm p ((∑ i ∈ Icc 1 m, (2:ℚ)^i/i) - 2/m) < 1) : (p:ℤ) ∣ a m := by
  let v := (-1/m : ℚ) + ∑ i ∈ Icc 1 m, (2:ℚ)^(i-1)/i
  rw [← twice_weight, padicNorm.mul] at h
  have h2 : padicNorm p 2 = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (p := p) 2).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [h2, one_mul] at h
  have hx := small_scaled v.den h
  change padicNorm p ((v.den:ℚ)*v) < 1 at hx
  rw [mul_comm, Rat.mul_den_eq_num] at hx
  exact (padicNorm.int_lt_one_iff _).mp hx

private theorem from_numerator {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (hm : (p:ℤ) ∣ a m) :
    padicNorm p ((∑ i ∈ Icc 1 m, (2:ℚ)^i/i) - 2/m) < 1 := by
  let v := (-1/m : ℚ) + ∑ i ∈ Icc 1 m, (2:ℚ)^(i-1)/i
  change (p:ℤ) ∣ v.num at hm
  have hc := Nat.Coprime.coprime_dvd_left (Int.natCast_dvd.mp hm) v.reduced
  have hden := (padicNorm.nat_eq_one_iff (p := p) v.den).mpr (hp.out.coprime_iff_not_dvd.mp hc)
  have hv : padicNorm p v < 1 := by
    have hu := (padicNorm.int_lt_one_iff (p := p) v.num).mpr hm
    have hd : padicNorm p ((v.num:ℚ)/v.den) < 1 := by
      rw [padicNorm.div, hden, div_one]
      exact hu
    rwa [Rat.num_div_den] at hd
  rw [← twice_weight]
  simpa only [Nat.cast_ofNat] using small_scaled 2 hv

private theorem even_out (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) : ¬ (2:ℤ) ∣ a m := by
  intro h
  have hd := from_numerator (p := 2) m h
  have hs : padicNorm 2 (∑ i ∈ Icc 1 m, (2:ℚ)^i/i) < 1 :=
    padicNorm.sum_lt' (fun i hi => even_term i (Finset.mem_Icc.mp hi).1) zero_lt_one
  have ht := lt_of_le_of_lt (padicNorm.sub (p := 2)) (max_lt hs hd)
  rw [sub_sub_cancel] at ht
  obtain ⟨k,hk⟩ := he
  have hk' : 0 < k := by omega
  have heq : 2/(m:ℚ) * k = 1 := by
    rw [hk]; push_cast; field_simp
  have hu := small_scaled k ht
  rw [mul_comm, heq, padicNorm.one] at hu
  exact (lt_irrefl _) hu

private theorem cleared_prefix :
    let T := fun n : ℕ => ∑ i ∈ Icc 1 n, (2:ℚ)^i/i
    let recPair : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0,1)
      (fun i t => ((i+1)*t.1 + 2^(i+1)*t.2, (i+1)*t.2))
    let num := fun n : ℕ =>
      let t := recPair n
      (((n*t.1:ℕ) - (2:ℚ)*t.2) / (2*n*t.2)).num
    (∀ n, ((recPair n).1:ℚ)/(recPair n).2 = T n) ∧ (∀ n, 0 < n → num n = a n) := by
  intro T recPair num
  have ht (j : ℕ) : T (j+1) = T j + 2^(j+1)/(j+1 : ℕ) :=
    Finset.sum_Icc_succ_top (by omega : 1 ≤ j+1) (fun i => (2:ℚ)^i/i)
  have hpair (j : ℕ) : (Nat.cast (recPair j).1 : ℚ) = j.factorial*T j ∧
      (recPair j).2 = j.factorial := by
    induction j with
    | zero => simp [recPair,T]
    | succ j ih =>
      change (Nat.cast ((j+1)*(recPair j).1 + 2^(j+1)*(recPair j).2) : ℚ) =
        (j+1).factorial*T (j+1) ∧ (j+1)*(recPair j).2 = (j+1).factorial
      rw [ht,Nat.factorial_succ,ih.2]
      push_cast
      rw [ih.1]
      refine ⟨?_,rfl⟩
      field_simp
  have hnum (n : ℕ) (hn : 0 < n) : num n = a n := by
    unfold num a
    have hw := twice_weight n
    change 2 * _ = T n - 2/n at hw
    dsimp only
    rw [(hpair n).2, Nat.cast_mul, (hpair n).1]
    apply congrArg Rat.num
    have hf := Nat.factorial_pos n
    apply mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
    rw [hw]
    field_simp


  refine ⟨?_, hnum⟩
  intro n
  rw [(hpair n).1,(hpair n).2]
  have h := Nat.factorial_pos n
  field_simp

private theorem descent_num {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    {e r : ℕ} (hr : 0 < r) (h : (p:ℤ) ∣ a (p^e*r)) : (p:ℤ) ∣ a r := by
  let : Fact p.Prime := ⟨hp⟩
  let T := fun n : ℕ => ∑ i ∈ Icc 1 n, (2:ℚ)^i/i
  have h0 : T 0 = 0 := by simp [T]
  have ht (j : ℕ) : T (j+1) = T j + 2^(j+1)/(j+1 : ℕ) :=
    Finset.sum_Icc_succ_top (by omega : 1 ≤ j+1) (fun i => (2:ℚ)^i/i)
  exact to_numerator h3 r (strip_power h3 T h0 ht e r hr (from_numerator _ h))

-- A single nonzero residue at the cutoff suffices for every higher
-- exponent. The exceptional base 7 needs the fourth power.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem powers_below_24 {p e : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hu : p < 24)
    (he : 2 ≤ e) : ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e)) := by
  let recPair : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0,1)
    (fun i t => ((i+1)*t.1 + 2^(i+1)*t.2, (i+1)*t.2))
  let num := fun n : ℕ =>
    let t := recPair n
    (((n*t.1:ℕ) - (2:ℚ)*t.2) / (2*n*t.2)).num
  have verify : ∀ p : Fin 24, p.val.Prime → 3 ≤ p.val →
      ¬ (p.val:ℤ) ∣ num (p.val^(if p.val = 7 then 4 else 3)) ∧
      (¬ ((p.val:ℤ)^4 ∣ num (p.val^2))) ∧
      (p.val = 7 → ¬ ((p.val:ℤ)^6 ∣ num (p.val^3))) := by
    unfold num recPair
    decide +kernel
  have hnum : ∀ n, 0 < n → num n = a n := cleared_prefix.2
  have hh := verify ⟨p,hu⟩ hp h3
  let b := if p = 7 then 4 else 3
  change ¬ (p:ℤ) ∣ num (p^b) ∧ (¬ ((p:ℤ)^4 ∣ num (p^2))) ∧
    (p = 7 → ¬ ((p:ℤ)^6 ∣ num (p^3))) at hh
  rw [hnum _ (by positivity), hnum _ (by positivity), hnum _ (by positivity)] at hh
  intro h
  by_cases hbe : b ≤ e
  · have hd : (p:ℤ) ∣ a (p^e) :=
      dvd_trans (dvd_trans (by rw [Nat.cast_pow]; exact dvd_pow_self _ (by omega) :
        (p:ℤ) ∣ ((p^e : ℕ) : ℤ)) (dvd_pow_self _ (by decide : 2 ≠ 0))) h
    apply hh.1
    apply descent_num hp h3 (e := e-b) (by positivity)
    rw [← pow_add, Nat.sub_add_cancel hbe]
    exact hd
  · unfold b at hbe
    split at hbe
    · rename_i h7
      rcases (show e = 2 ∨ e = 3 by omega) with rfl|rfl
      · apply hh.2.1; simpa only [Nat.cast_pow, ← pow_mul] using h
      · apply hh.2.2 h7; simpa only [Nat.cast_pow, ← pow_mul] using h
    · have : e = 2 := by omega
      subst e
      apply hh.2.1
      simpa only [Nat.cast_pow, ← pow_mul] using h

-- For 13 the sixth prefix vanishes modulo 13. Testing the extended
-- interval [7,91) handles it. All other odd primes use [1,p).
-- Every exceptional cofactor > 1 has a smaller listed prime divisor.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem mixed_exclusion (m : ℕ) (hm : 1 < m) (hn : ¬ ∃ p e : ℕ, p.Prime ∧ m = p^e)
    (hs : ∃ p ∈ ([2, 3, 7, 11, 13, 17, 37, 43, 61, 67, 71, 97, 101, 107, 109, 127, 139, 149, 191, 223, 227, 229, 233, 251, 263, 277, 281, 283, 347, 353, 359] : List ℕ), p ∣ m) :
    ∃ p : ℕ, p ∣ m ∧ ¬ (p:ℤ) ∣ a m := by
  let L : List ℕ := [2, 3, 7, 11, 13, 17, 37, 43, 61, 67, 71, 97, 101, 107, 109, 127, 139, 149, 191, 223, 227, 229, 233, 251, 263, 277, 281, 283, 347, 353, 359]
  let recPair : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0,1)
    (fun i t => ((i+1)*t.1 + 2^(i+1)*t.2, (i+1)*t.2))
  let num := fun n : ℕ =>
    let t := recPair n
    (((n*t.1:ℕ) - (2:ℚ)*t.2) / (2*n*t.2)).num
  let B := fun p : ℕ => if p = 13 then 7 else 1
  let prefixNum := fun n : ℕ =>
    let t := recPair n
    ((t.1:ℚ)/t.2).num
  let ok := fun p : ℕ => decide (p.Prime ∧ 2 < p) &&
    (List.range (p*B p-1)).all fun t =>
      let j := t+1
      decide (B p ≤ j → ¬ (p:ℤ) ∣ prefixNum j) &&
        (decide (j = 1) || decide (p ∣ j) || decide (¬ (p:ℤ) ∣ num j) ||
         L.any (fun q => decide (q < p ∧ q ∣ j)))
  have cert : L.tail.all ok = true := by
    unfold ok L prefixNum num recPair B
    decide +kernel
  let P := fun p : ℕ => p ∈ L ∧ p ∣ m
  have hex : ∃ p, P p := hs
  let p := Nat.find hex
  have hp : P p := Nat.find_spec hex
  refine ⟨p,hp.2,?_⟩
  by_cases h2 : p = 2
  · rw [h2]
    exact even_out m (by omega) (h2 ▸ hp.2)
  have hmem : p ∈ L.tail := by
    have h : p ∈ L := hp.1
    exact (List.mem_cons.mp h).resolve_left h2
  have hgood := List.all_eq_true.mp cert p hmem
  unfold ok at hgood
  rw [Bool.and_eq_true] at hgood
  obtain ⟨hp',htest⟩ := hgood
  obtain ⟨hprime,h3⟩ := of_decide_eq_true hp'
  let : Fact p.Prime := ⟨hprime⟩
  have check (j : ℕ) (hj : 0 < j) (hjp : j < p*B p) :
      (B p ≤ j → ¬ (p:ℤ) ∣ prefixNum j) ∧
      ((j = 1 ∨ p ∣ j) ∨ ¬ (p:ℤ) ∣ num j ∨ ∃ q ∈ L, q < p ∧ q ∣ j) := by
    have hc := List.all_eq_true.mp htest (j-1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hj, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true] at hc
    exact ⟨hc.1, or_assoc.mp hc.2⟩
  let T := fun n : ℕ => ∑ i ∈ Icc 1 n, (2:ℚ)^i/i
  have ht (j : ℕ) : T (j+1) = T j + 2^(j+1)/(j+1 : ℕ) :=
    Finset.sum_Icc_succ_top (by omega : 1 ≤ j+1) (fun i => (2:ℚ)^i/i)
  have h0 : T 0 = 0 := by simp [T]
  have hB : 0 < B p := by unfold B; split <;> decide
  have hNZ (j : ℕ) (hj : B p ≤ j) (hjp : j < p*B p) : ¬ padicNorm p (T j) < 1 := by
    intro h
    have hh := small_scaled (T j).den h
    rw [mul_comm, Rat.mul_den_eq_num] at hh
    apply (check j (hB.trans_le hj) hjp).1 hj
    have he : prefixNum j = (T j).num := congrArg Rat.num (cleared_prefix.1 j)
    rw [he]
    exact (padicNorm.int_lt_one_iff _).mp hh
  intro h
  obtain ⟨e,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hprime.ne_one
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hr (by simp [h]))
  have hr1 : r ≠ 1 := fun h => hn ⟨p,e,hprime,by simpa [h] using he⟩
  have him : padicNorm p (T m - 2/m) < 1 := from_numerator m h
  rw [he] at him
  have hnext := strip_power h3 T h0 ht e r hr0 him
  have hsmall := short_part h3 T h0 ht (B p) hB hNZ r hr hnext
  have hrem : (p:ℤ) ∣ num r := by
    rw [show num r = a r from cleared_prefix.2 r hr0]
    exact to_numerator h3 r hnext
  obtain ⟨q,hq,hqp,hqr⟩ := ((check r hr0 hsmall).2.resolve_left
    (not_or.mpr ⟨hr1,hr⟩)).resolve_left (not_not.mpr hrem)
  have hqm : q ∣ m := by rw [he]; exact dvd_mul_of_dvd_right hqr _
  exact Nat.find_min hex hqp ⟨hq,hqm⟩

-- Prime powers surviving all earlier numerator tests at the same prime.
def H1 : Prop := ∀ p e : ℕ, p.Prime → 24 ≤ p → 2 ≤ e →
    (∀ j : ℕ, 1 ≤ j → j < e → (p:ℤ) ∣ a (p^j)) →
    ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e))

-- The surviving mixed composites have a simultaneous restriction for
-- every prime power removed, in addition to the explicit excluded list.
def H2 : Prop := ∀ m : ℕ, 1 < m → (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) →
    (∀ p ∈ ([2, 3, 7, 11, 13, 17, 37, 43, 61, 67, 71, 97, 101, 107, 109, 127, 139, 149, 191, 223, 227, 229, 233, 251, 263, 277, 281, 283, 347, 353, 359] : List ℕ), ¬ p ∣ m) →
    (∀ p e r : ℕ, p.Prime → 1 ≤ e → 1 < r → m = p^e*r → (p:ℤ) ∣ a r) →
    ¬ ((m:ℤ)^2 ∣ a m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332786.main := by
  intro powers mixed m hm hc hd
  have hdiv (p : ℕ) (hp : p ∣ m) : (p:ℤ) ∣ a m :=
    dvd_trans (dvd_trans (Int.natCast_dvd_natCast.mpr hp) (dvd_pow_self _ (by decide : 2 ≠ 0))) hd
  have ho : ¬ 2 ∣ m := fun h => even_out m (by omega) h (hdiv 2 h)
  have back (p e r : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hr : 0 < r)
      (heq : m = p^e*r) : (p:ℤ) ∣ a r := by
    have hpm : p ∣ m := by
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have h3 : 3 ≤ p := by
      have hu := hp.two_le
      have hn : p ≠ 2 := by rintro rfl; exact ho hpm
      omega
    apply descent_num hp h3 (e := e) hr
    rw [← heq]
    exact hdiv p hpm
  by_cases h : ∃ p e : ℕ, p.Prime ∧ m = p^e
  · obtain ⟨p,e,hp,rfl⟩ := h
    have he : 2 ≤ e := by
      by_contra! hh
      interval_cases e
      · simp at hm
      · exact hc (by simpa using hp)
    have h3 : 3 ≤ p := by
      have hu := hp.two_le
      have hn : p ≠ 2 := by
        rintro rfl
        exact ho (dvd_pow_self _ (by omega))
      omega
    by_cases hu : p < 24
    · exact powers_below_24 hp h3 hu he hd
    refine powers p e hp (by omega) he ?_ hd
    intro j _ hj
    exact back p (e-j) (p^j) hp (by omega) (by positivity)
      (by rw [← pow_add, Nat.sub_add_cancel hj.le])
  · refine mixed m hm h ?_ (fun p e r hp he hr => back p e r hp he (by omega)) hd
    intro p hmem hpm
    obtain ⟨q,hq,hnq⟩ := mixed_exclusion m hm h ⟨p,hmem,hpm⟩
    exact hnq (hdiv q hq)

end OMA.R_oeis_a332786_R2
