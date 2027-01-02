import OMAReductions.R_oeis_a275687_c2_R1

-- Reduction oeis-a275687-c2.R1.H2.R1 of step oeis-a275687-c2.R1.H2
-- Credit: @MonMothma1ABY

/-!
The least start in any nonempty window is enough. The remaining questions
separate the appearance of four primes from the exclusion of five primes.

For n = 1 the gcd sieve below certifies the lower bound 1000009561. Trial
division certifies the four primes there. The two extra positions left by
2, 3, 5 are blocked by 11 and 7.

For larger n write L = 10^(10^n-1), B = n^2 * 10^(4*n). H1 asks for any
ordinary quadruple in [L,L+B] conditional on a nonempty digit window.
H2 and H3 exclude explicit five-prime patterns only in that short interval.
They need no minimality or prime-gap computation. The cutoff is conjectural.
The fourth and fifth powers of the digit length suggest the two scales.
These hypotheses suffice and may be stronger than necessary.

The residue idea comes from @kkvirani's R1. We also use 7 and the fixed
residue of L modulo 210 to restrict the four extra offsets to two classes
each. In particular the proof never assumes all starts are consecutive.
-/

namespace OMA.R_oeis_a275687_c2_R1_H2_R1

open OMA.S_oeis_a275687_c2

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ p : ℕ, 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsQuadrupleStart p) →
    ∃ d : ℕ, d ≤ n^2 * 10^(4*n) ∧ IsQuadrupleStart (10 ^ (10 ^ n - 1) + d)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, d ≤ n^2 * 10^(4*n) →
    let p := 10 ^ (10 ^ n - 1) + d
    IsQuadrupleStart p →
    ((d % 210 = 61 ∨ d % 210 = 91) → ¬ (p+2).Prime) ∧
    ((d % 210 = 61 ∨ d % 210 = 181) → ¬ (p+8).Prime)

def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, d ≤ n^2 * 10^(4*n) →
    let p := 10 ^ (10 ^ n - 1) + d
    IsQuadrupleStart p →
    ((d % 210 = 21 ∨ d % 210 = 111) → ¬ (p+10).Prime) ∧
    ((d % 210 = 21 ∨ d % 210 = 201) → ¬ (p+16).Prime)

lemma firstStart (L q : ℕ) (h : L ≤ q) (hq : IsQuadrupleStart q) :
    ∃ p, L ≤ p ∧ p ≤ q ∧ IsQuadrupleStart p ∧
      ∀ t, L ≤ t → IsQuadrupleStart t → p ≤ t := by
  let S := {p : ℕ | L ≤ p ∧ IsQuadrupleStart p}
  have hqS : q ∈ S := ⟨h, hq⟩
  obtain ⟨hlo, hstart⟩ := Nat.sInf_mem (show S.Nonempty from ⟨q, hqS⟩)
  exact ⟨sInf S, hlo, Nat.sInf_le hqS, hstart, fun t ht hs =>
    Nat.sInf_le (show t ∈ S from ⟨ht, hs⟩)⟩

lemma avoidSmall {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 1 < d) (h : d < p) :
    p % d ≠ 0 := by
  intro he
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega

lemma startResidue {p : ℕ} (hp : 7 < p) (hq : IsQuadrupleStart p) :
    (p % 30 = 1 ∨ p % 30 = 11) ∧ (p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6) := by
  have h0 : p.Prime := hq 0 (by decide)
  have h1 : (p + 6).Prime := hq 1 (by decide)
  have h2 : (p + 12).Prime := hq 2 (by decide)
  have h3 : (p + 18).Prime := hq 3 (by decide)
  constructor
  · have e := avoidSmall h0 2 (by decide) (by omega)
    have t := avoidSmall h0 3 (by decide) (by omega)
    have a := avoidSmall h0 5 (by decide) (by omega)
    have b := avoidSmall h1 5 (by decide) (by omega)
    have c := avoidSmall h2 5 (by decide) (by omega)
    have d := avoidSmall h3 5 (by decide) (by omega)
    have hm : p % 5 = 1 := by omega
    have check : ∀ i : Fin 30, i.val % 2 ≠ 0 → i.val % 3 ≠ 0 → i.val % 5 = 1 →
        i.val = 1 ∨ i.val = 11 := by decide
    exact check ⟨p % 30, Nat.mod_lt p (by decide)⟩
      (by simpa only [Fin.val_mk, Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)] using e)
      (by simpa only [Fin.val_mk, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)] using t)
      (by simpa only [Fin.val_mk, Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)] using hm)
  · have a := avoidSmall h0 7 (by decide) (by omega)
    have b := avoidSmall h1 7 (by decide) (by omega)
    have c := avoidSmall h2 7 (by decide) (by omega)
    have d := avoidSmall h3 7 (by decide) (by omega)
    omega

-- The constant c is the lcm of one small factor per rejected start.
-- Only proper gcds matter, so its factorization is not needed.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma q10Lower {p : ℕ} (h : 1000000000 ≤ p) (hq : IsQuadrupleStart p) :
    1000009561 ≤ p := by
  let c : ℕ := 440672094446605883693352254633942667727276577572818781587610213096065117090
  have sieve : ((List.range 956).all fun k =>
      (List.range 4).any fun i =>
        let q := 1000000001 + 10*k + 6*i
        let d := Nat.gcd q c
        decide (1 < d ∧ d < q)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq] at sieve
  by_contra! hlt
  have hr := (startResidue (by omega : 7 < p) hq).1
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 956 ∧ p = 1000000001 + 10*k :=
    ⟨(p-1000000001)/10, by omega, by omega⟩
  obtain ⟨i, hi, hd, hlt'⟩ := sieve k hk
  rcases (Nat.dvd_prime (hq i hi)).mp (Nat.gcd_dvd_left _ c) with e | e <;> omega

-- Check all possible divisors from 2 to 32769 in blocks of 256.
set_option maxHeartbeats 4000000 in
lemma primeBlock (p : ℕ) (lo : 2 ≤ p) (hi : p < 32770 ^ 2)
    (ht : ((List.range 128).all fun i =>
      (List.range 256).all fun j => p % (2 + 256 * i + j) != 0) = true) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hds hdvd
  have hbound : d < 32770 := lt_of_le_of_lt hds (Nat.sqrt_lt.mpr hi)
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne] at ht
  have h := ht ((d-2)/256) (by omega) ((d-2)%256) (by omega)
  rw [show 2 + 256 * ((d - 2) / 256) + (d - 2) % 256 = d by omega] at h
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxHeartbeats 4000000 in
lemma q10Start : IsQuadrupleStart 1000009561 := by
  intro i hi
  interval_cases i <;> apply primeBlock <;> decide +kernel

lemma extraSlot {p q : ℕ} (h : 7 < p) (hs : IsQuadrupleStart p)
    (lo : p < q) (hi : q < p + 18) (hq : q.Prime) (h6 : q ≠ p + 6) (h12 : q ≠ p + 12) :
    (p % 30 = 1 ∧ ((q = p + 10 ∧ p % 7 ≠ 4) ∨ (q = p + 16 ∧ p % 7 ≠ 5))) ∨
    (p % 30 = 11 ∧ ((q = p + 2 ∧ p % 7 ≠ 5) ∨ (q = p + 8 ∧ p % 7 ≠ 6))) := by
  have e := avoidSmall hq 2 (by decide) (by omega)
  have t := avoidSmall hq 3 (by decide) (by omega)
  have a := avoidSmall hq 5 (by decide) (by omega)
  have b := avoidSmall hq 7 (by decide) (by omega)
  have hh : ∀ m : ℕ, m ∣ 30 → q % m = (p % 30 + (q-p)) % m := by
    intro m hm
    conv_lhs => rw [show q = p + (q - p) by omega]
    rw [Nat.add_mod p, Nat.add_mod (p%30), Nat.mod_mod_of_dvd p hm]
  rw [hh 2 (by decide)] at e
  rw [hh 3 (by decide)] at t
  rw [hh 5 (by decide)] at a
  rcases (startResidue h hs).1 with hr | hr
  · left
    refine ⟨hr, ?_⟩
    rw [hr] at e t a
    have test : ∀ i : Fin 18, 0 < i.val → i.val ≠ 6 → i.val ≠ 12 →
        (1 + i.val) % 2 ≠ 0 → (1 + i.val) % 3 ≠ 0 → (1 + i.val) % 5 ≠ 0 →
        i.val = 10 ∨ i.val = 16 := by decide
    have hit : q-p = 10 ∨ q-p = 16 := test ⟨q-p, by omega⟩
      (show 0 < q-p by omega) (show q-p ≠ 6 by omega) (show q-p ≠ 12 by omega) e t a
    have : q = p + 10 ∨ q = p + 16 := by omega
    rcases this with rfl | rfl <;> omega
  · right
    refine ⟨hr, ?_⟩
    rw [hr] at e t a
    have test : ∀ i : Fin 18, 0 < i.val → i.val ≠ 6 → i.val ≠ 12 →
        (11 + i.val) % 2 ≠ 0 → (11 + i.val) % 3 ≠ 0 → (11 + i.val) % 5 ≠ 0 →
        i.val = 2 ∨ i.val = 8 := by decide
    have hit : q-p = 2 ∨ q-p = 8 := test ⟨q-p, by omega⟩
      (show 0 < q-p by omega) (show q-p ≠ 6 by omega) (show q-p ≠ 12 by omega) e t a
    have : q = p + 2 ∨ q = p + 8 := by omega
    rcases this with rfl | rfl <;> omega

lemma consecutiveTen : IsConsecutiveQuadrupleStart 1000009561 := by
  refine ⟨q10Start, ?_⟩
  intro q lo hi hq
  by_contra! h
  have h' := extraSlot (by decide) q10Start lo hi hq h.1 h.2
  have hm := avoidSmall hq 11 (by decide) (by omega)
  omega

lemma tenCase (q : ℕ) (hl : 10 ^ (10 ^ 1 - 1) ≤ q) (hs : IsQuadrupleStart q) :
    ∃ r : ℕ, 10 ^ (10 ^ 1 - 1) ≤ r ∧ r < 10 ^ (10 ^ 1) ∧ r ≤ q ∧
      IsConsecutiveQuadrupleStart r :=
  ⟨1000009561, by decide, by decide, q10Lower hl hs, consecutiveTen⟩

lemma boundaryResidue (n : ℕ) (hn : 0 < n) : (10 ^ (10 ^ n - 1) : ℕ) % 210 = 160 := by
  change (10 ^ (10 ^ n - 1) : ℕ) ≡ 160 [MOD 210]
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have h : 1 ≤ (10 : ℕ) ^ n := Nat.one_le_pow n 10 (by decide)
    rw [show 10 ^ (n+1) - 1 = (10^n - 1) * 10 + 9 by rw [pow_succ]; omega,
      pow_add, pow_mul]
    exact ((ih.pow 10).mul (Nat.ModEq.refl (10^9))).trans (by decide)

lemma wheelRem {L : ℕ} (h : L % 210 = 160) (d m : ℕ) (hm : m ∣ 210) :
    (L + d) % m = (160 + d % 210) % m := by
  rw [Nat.add_mod L, Nat.add_mod 160, Nat.mod_mod_of_dvd d hm,
    ← Nat.mod_mod_of_dvd L hm, h]

set_option maxHeartbeats 1000000 in
lemma wheelSlots {L d q : ℕ} (h : 7 < L) (hr : L % 210 = 160)
    (hs : IsQuadrupleStart (L+d)) (lo : L+d < q) (hi : q < L+d+18)
    (hq : q.Prime) (h6 : q ≠ L+d+6) (h12 : q ≠ L+d+12) :
    ((d % 210 = 61 ∨ d % 210 = 91) ∧ q = L+d+2) ∨
    ((d % 210 = 61 ∨ d % 210 = 181) ∧ q = L+d+8) ∨
    ((d % 210 = 21 ∨ d % 210 = 111) ∧ q = L+d+10) ∨
    ((d % 210 = 21 ∨ d % 210 = 201) ∧ q = L+d+16) := by
  have hp : 7 < L+d := by omega
  have hv := (startResidue hp hs).2
  have he := extraSlot hp hs lo hi hq h6 h12
  rw [wheelRem hr d 30 (by decide)] at he
  rw [wheelRem hr d 7 (by decide)] at hv he
  let r : Fin 210 := ⟨d % 210, Nat.mod_lt _ (by decide)⟩
  rcases he with ⟨e, ⟨f, g⟩ | ⟨f, g⟩⟩ | ⟨e, ⟨f, g⟩ | ⟨f, g⟩⟩
  · right; right; left
    have test : ∀ i : Fin 210, (160+i.val) % 30 = 1 →
        ((160+i.val) % 7 = 4 ∨ (160+i.val) % 7 = 5 ∨ (160+i.val) % 7 = 6) →
        (160+i.val) % 7 ≠ 4 → i.val = 21 ∨ i.val = 111 := by decide +kernel
    exact ⟨test r e hv g, f⟩
  · right; right; right
    have test : ∀ i : Fin 210, (160+i.val) % 30 = 1 →
        ((160+i.val) % 7 = 4 ∨ (160+i.val) % 7 = 5 ∨ (160+i.val) % 7 = 6) →
        (160+i.val) % 7 ≠ 5 → i.val = 21 ∨ i.val = 201 := by decide +kernel
    exact ⟨test r e hv g, f⟩
  · left
    have test : ∀ i : Fin 210, (160+i.val) % 30 = 11 →
        ((160+i.val) % 7 = 4 ∨ (160+i.val) % 7 = 5 ∨ (160+i.val) % 7 = 6) →
        (160+i.val) % 7 ≠ 5 → i.val = 61 ∨ i.val = 91 := by decide +kernel
    exact ⟨test r e hv g, f⟩
  · right; left
    have test : ∀ i : Fin 210, (160+i.val) % 30 = 11 →
        ((160+i.val) % 7 = 4 ∨ (160+i.val) % 7 = 5 ∨ (160+i.val) % 7 = 6) →
        (160+i.val) % 7 ≠ 6 → i.val = 61 ∨ i.val = 181 := by decide +kernel
    exact ⟨test r e hv g, f⟩

lemma shortConsecutive (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 2 ≤ n) (d : ℕ)
    (hd : d ≤ n^2 * 10^(4*n)) (hs : IsQuadrupleStart (10 ^ (10 ^ n - 1) + d)) :
    IsConsecutiveQuadrupleStart (10 ^ (10 ^ n - 1) + d) := by
  refine ⟨hs, ?_⟩
  intro q lo hi hq
  by_contra! he
  have hr := boundaryResidue n (by omega)
  have hl : 7 < (10 : ℕ) ^ (10 ^ n - 1) :=
    lt_of_lt_of_le (by decide : 7 < 160) (hr ▸ Nat.mod_le _ 210)
  obtain ⟨h2, h8⟩ := h₂ n hn d hd hs
  obtain ⟨h10, h16⟩ := h₃ n hn d hd hs
  rcases wheelSlots hl hr hs lo hi hq he.1 he.2 with
    ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact h2 h hq
  · exact h8 h hq
  · exact h10 h hq
  · exact h16 h hq

lemma fromBounds (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 0 < n)
    (q : ℕ) (lo : 10 ^ (10 ^ n - 1) ≤ q) (hi : q < 10 ^ (10 ^ n))
    (hs : IsQuadrupleStart q) :
    ∃ r : ℕ, 10 ^ (10 ^ n - 1) ≤ r ∧ r < 10 ^ (10 ^ n) ∧ r ≤ q ∧
      IsConsecutiveQuadrupleStart r := by
  by_cases hn1 : n = 1
  · subst n
    exact tenCase q lo hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp, hpq, hstart, hmin⟩ := firstStart _ q lo hs
  obtain ⟨d, hd, hshort⟩ := h₁ n hn2 ⟨q, lo, hi, hs⟩
  have hle := hmin _ (Nat.le_add_right _ d) hshort
  refine ⟨p, hp, lt_of_le_of_lt hpq hi, hpq, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  exact shortConsecutive h₂ h₃ n hn2 k (le_trans (Nat.le_of_add_le_add_left hle) hd) hstart

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275687_c2_R1.H2 := by
  exact fromBounds

end OMA.R_oeis_a275687_c2_R1_H2_R1
