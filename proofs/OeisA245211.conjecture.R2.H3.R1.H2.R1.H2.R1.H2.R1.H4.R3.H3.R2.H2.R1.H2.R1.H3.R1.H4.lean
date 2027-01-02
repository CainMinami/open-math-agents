import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex
-- Source: @TheLittleOne1234's cycle argument and factor selection in #403865, split in #413871.

/-
For 297 primes and three non-unit multipliers, rotate to A, B, b unit
steps, C, c unit steps, with 3 dividing A and b + c = 294. The two
factorizations 594 = 22 * 27 = 54 * 11 turn long runs into congruences
on their leading multipliers. First b ≤ 20. The much longer run then
forces C ≡ 1 modulo 11 and both endpoints ≡ -1. This would require B ≡ 5,
which is impossible for a divisor of 2^297 + 1 coprime to 3.
-/

namespace OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H4

theorem consecutive (s t a : ℕ) (ha : 3 ∣ 2*s+1)
    (h : 2*t+1 = s*a) (ht : ¬ 3 ∣ t) : a ≠ 1 := by
  intro e
  rw [e, mul_one] at h
  omega

theorem telescope (p : ℕ → ℕ) (d n : ℕ) (start : 2*p 1+1 = p 0*d)
    (step : ∀ j, j < n → 2*p (j+2)+1 = p (j+1)) :
    2^(n+1)*(p (n+1)+1) = p 0*d+1 := by
  induction n with
  | zero => norm_num; omega
  | succ n ih =>
    have h : 2*(p (n+2)+1) = p (n+1)+1 := by
      have := step n (by omega)
      omega
    rw [pow_succ, mul_assoc, h]
    exact ih (fun j hj => step j (by omega))

/-- Remove the full q-part of 594 when the order is prime to q. -/
theorem multiplier_mod {q e r : ℕ} (hq : q.Prime) (hs : r * q^e = 297 * 2)
    (d : ℕ) (hd : d ∣ 2^297+1)
    (avoid : ∀ l : ℕ, l.Prime → l ∣ d → ¬ l ∣ 2^r-1) : d % q = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    by_cases h1 : d = 1
    · rw [h1, Nat.mod_eq_of_lt hq.one_lt]
    obtain ⟨l,hl,hlD⟩ := Nat.exists_prime_and_dvd h1
    have hm : l % q = 1 := by
      by_contra bad
      have hl2 : l ≠ 2 := by
        intro e
        have ht := hlD.trans hd
        rw [e] at ht
        have hEven : 2 ∣ (2:ℕ)^297 := dvd_pow_self 2 (by decide)
        omega
      have : Fact l.Prime := ⟨hl⟩
      have hz : (2 : ZMod l) ≠ 0 := by
        intro hh
        have hh' := (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast hh)
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hh')
      have hsum : (2 : ZMod l) ^ 297 + 1 = 0 := by
        have hh := (ZMod.natCast_eq_zero_iff (2 ^ 297 + 1) l).mpr (hlD.trans hd)
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hh
        exact hh
      have hneg : (2 : ZMod l)^297 = -1 := eq_neg_of_add_eq_zero_left hsum
      have h594 : orderOf (2 : ZMod l) ∣ r * q^e := by
        apply orderOf_dvd_of_pow_eq_one
        rw [hs, pow_mul, hneg]
        norm_num
      have hlord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
      have hcop : Nat.Coprime (l-1) q := by
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
        intro h
        apply bad
        rw [show l = l-1+1 by have := hl.two_le; omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd h,
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq.one_lt]
      have hdiv : orderOf (2 : ZMod l) ∣ r :=
        ((hcop.of_dvd_left hlord).pow_right e).dvd_of_dvd_mul_right h594
      have hpow : (2 : ZMod l)^r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
      apply avoid l hl hlD
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide) _) : 1 ≤ (2:ℕ)^r), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hpow, sub_self]
    obtain ⟨b, eb⟩ := hlD
    have hb : b ∣ d := ⟨l, by rw [eb, mul_comm]⟩
    have hlt : b < d := by
      have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hpos
      have := hl.two_le
      nlinarith
    have hbmod := ih b hlt (hb.trans hd) (fun q hq hqb => avoid q hq (hqb.trans hb))
    rw [eb, Nat.mul_mod, hm, hbmod, one_mul, Nat.mod_eq_of_lt hq.one_lt]

/-- Inside the run a divisor of d cannot see a complete period:
the telescope would make it divide the prime at the endpoint as well. -/
theorem after_run {q e n : ℕ} (hq : q.Prime) (hs : (n+1) * q^e = 297 * 2)
    (p : ℕ → ℕ) (d : ℕ) (hd : d ∣ 2^297+1)
    (start : 2*p 1+1 = p 0*d) (hp : Nat.Coprime d (p (n+1)))
    (step : ∀ j, j < n → 2*p (j+2)+1 = p (j+1)) : d % q = 1 := by
  have ht := telescope p d n start step
  refine multiplier_mod hq hs d hd ?_
  intro l hl hld hper
  have hA := dvd_mul_of_dvd_right hld (p 0)
  have hB := dvd_mul_of_dvd_left hper (p (n+1)+1)
  have hid : p 0*d = (2^(n+1)-1)*(p (n+1)+1)+p (n+1) := by
    have h1 : 1 ≤ (2:ℕ)^(n+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have h2 := Nat.mul_le_mul_right (p (n+1)+1) h1
    rw [one_mul] at h2
    rw [Nat.sub_mul, one_mul, ht]
    rw [ht] at h2
    omega
  rw [hid] at hA
  have hg := Nat.dvd_gcd hld ((Nat.dvd_add_right hB).mp hA)
  rw [hp.gcd_eq_one] at hg
  exact hl.not_dvd_one hg

/-- In a 297-cycle, the second special step after choosing one divisible by
three as the first can have at most 20 ordinary successors before step three. -/
theorem short_run (p : ℕ → ℕ) (d : ℕ) (hd : d ∣ 2^297+1)
    (prior : 3 ∣ 2*p 0+1) (start : 2*p 1+1 = p 0*d)
    (hp : Nat.Coprime d (p 22)) (hn : ¬ 3 ∣ p 1)
    (step : ∀ j, j < 21 → 2*p (j+2)+1 = p (j+1)) : False := by
  have hm := after_run (n := 21) (e := 3) Nat.prime_three (by decide) p d hd start hp step
  have hmul : (2*p 1+1) % 3 = 1 := by
    rw [start, Nat.mul_mod, hm, mul_one, Nat.mod_mod]
    omega
  clear * - hn hmul
  omega

/-- After rotating so that the step divisible by three comes immediately
before p 0, write the rest as B, b ordinary steps, C, c ordinary steps.
No closure assumption is needed for this local obstruction. -/
theorem cut (p : ℕ → ℕ) (B C b c : ℕ)
    (hp : ∀ i, Nat.Coprime (2^297+1) (p i))
    (hB : B ∣ 2^297+1) (hC : C ∣ 2^297+1)
    (prior : 3 ∣ 2*p 0+1) (start : 2*p 1+1 = p 0*B)
    (sB : ∀ j, j < b → 2*p (j+2)+1 = p (j+1))
    (mid : 2*p (b+2)+1 = p (b+1)*C)
    (sC : ∀ j, j < c → 2*p (b+1+(j+2))+1 = p (b+1+(j+1)))
    (total : b+c = 294) : b ≤ 20 ∧ 274 ≤ c ∧ ¬3 ∣ B := by
  have hnot : ∀ i, ¬3 ∣ p i := by
    intro i h
    have hh := Nat.dvd_gcd (by decide +kernel : 3 ∣ (2:ℕ)^297+1) h
    rw [(hp i).gcd_eq_one] at hh
    exact Nat.prime_three.not_dvd_one hh
  have hb : b ≤ 20 := by
    by_contra bad
    exact short_run p B hB prior start ((hp _).of_dvd_left hB) (hnot 1)
      (fun j hj => sB j (by omega))
  have hn : ¬3 ∣ B := by
    intro hh
    have hx : 3 ∣ 2*p 1+1 := by rw [start]; exact dvd_mul_of_dvd_right hh _
    by_cases hzero : b = 0
    · subst b
      exact short_run (fun i => p (1+i)) C hC hx mid ((hp _).of_dvd_left hC) (hnot _)
        (fun j hj => sC j (by omega))
    · have he := sB 0 (by omega)
      norm_num at he
      have := hnot 2
      omega
  exact ⟨hb, by omega, hn⟩

theorem split_prime {q n d : ℕ} (hq : q.Prime) (hd : d ∣ q * n) :
    d ∣ n ∨ ∃ t, d = q * t ∧ t ∣ n := by
  by_cases h : q ∣ d
  · obtain ⟨t, rfl⟩ := h
    exact Or.inr ⟨t, rfl, (Nat.mul_dvd_mul_iff_left hq.pos).mp hd⟩
  · exact Or.inl ((hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

theorem bad_five {d : ℕ} (hd : d ∣ 2^297+1) (h3 : ¬ 3 ∣ d) : d % 11 ≠ 5 := by
  let F : ℕ := (2^297+1)/(2^27+1)
  have hs : ∀ t, t ∣ F → t % 11 = 1 := by
    intro t ht
    apply multiplier_mod (r := 54) (e := 1) (by norm_num : Nat.Prime 11) (by decide) t (ht.trans (by unfold F; decide +kernel))
    intro l hl hlt he
    have hx := Nat.dvd_gcd (hlt.trans ht) he
    rw [show Nat.gcd F (2^54-1) = 1 by unfold F; decide +kernel] at hx
    exact hl.not_dvd_one hx
  have h : d ∣ 19 * (87211 * F) := by
    rw [show (2:ℕ)^297+1 = 3^4 * (19 * (87211 * F)) by unfold F; decide +kernel] at hd
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 4).dvd_of_dvd_mul_left hd
  have hq : Nat.Prime 87211 := by norm_num
  rcases split_prime (by norm_num : Nat.Prime 19) h with h | ⟨s,rfl,hsf⟩
  · rcases split_prime hq h with hh | ⟨t,rfl,ht⟩
    · rw [hs _ hh]; decide
    · rw [Nat.mul_mod, hs t ht]; decide
  · rcases split_prime hq hsf with hh | ⟨t,rfl,ht⟩
    · rw [Nat.mul_mod, hs _ hh]; decide
    · rw [Nat.mul_mod, Nat.mul_mod 87211, hs t ht]; decide

theorem chain (p : ℕ → ℕ) (n : ℕ) (step : ∀ i, i < n → 2*p (i+1)+1 = p i) :
    ∀ j, j ≤ n → (2 : ZMod 11)^j * (p n+1) = p (n-j)+1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have he := step (n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega] at he
    rw [pow_succ', mul_assoc, ih (by omega)]
    have hu : 2 * (p (n-j) + 1) = p (n-(j+1))+1 := by omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ZMod 11)) hu

theorem forced_neg (p : ℕ → ℕ) (n : ℕ) (hn : 9 ≤ n)
    (step : ∀ i, i < n → 2*p (i+1)+1 = p i) (hp : ∀ i, ¬11 ∣ p i) :
    (p n : ZMod 11) = -1 ∧ (p 0 : ZMod 11) = -1 := by
  have key : ∀ x : ZMod 11, (∀ j : Fin 10, 2^(j.val)*(x+1) ≠ 1) → x = -1 := by decide
  have h := chain p n step
  have e : (p n : ZMod 11) = -1 := by
    apply key
    intro j he
    rw [h _ (by omega)] at he
    exact hp _ ((ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel (he.trans (zero_add _).symm)))
  specialize h n le_rfl
  rw [e, neg_add_cancel, mul_zero, Nat.sub_self] at h
  exact ⟨e, eq_neg_of_add_eq_zero_left h.symm⟩

theorem no_rotated_cycle (p : ℕ → ℕ) (A B C b c : ℕ)
    (hp : ∀ i, Nat.Coprime (2^297+1) (p i)) (hne : ∀ i, ¬11 ∣ p i)
    (prod : A*B*C = 2^297+1) (hA : 3 ∣ A)
    (prev : 2*p 0+1 = p (b+2+c)*A) (start : 2*p 1+1 = p 0*B)
    (sB : ∀ j, j < b → 2*p (j+2)+1 = p (j+1))
    (mid : 2*p (b+2)+1 = p (b+1)*C)
    (sC : ∀ j, j < c → 2*p (b+1+(j+2))+1 = p (b+1+(j+1)))
    (total : b+c = 294) : False := by
  have hB : B ∣ 2^297+1 := by rw [← prod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hC : C ∣ 2^297+1 := by rw [← prod]; exact dvd_mul_left _ _
  have prior : 3 ∣ 2*p 0+1 := by rw [prev]; exact dvd_mul_of_dvd_right hA _
  obtain ⟨_,hc,h3⟩ := cut p B C b c hp hB hC prior start sB mid sC total
  have hm := after_run (n := 53) (e := 1) (by norm_num : Nat.Prime 11) (by decide)
    (fun i => p (b+1+i)) C hC mid ((hp _).of_dvd_left hC)
    (fun j hj => sC j (by omega))
  have hstep : ∀ i, i < c → 2*p (b+2+(i+1))+1 = p (b+2+i) := by
    intro i hi
    rw [show b+2+(i+1)=b+1+(i+2) by omega, show b+2+i=b+1+(i+1) by omega]
    exact sC i hi
  obtain ⟨hEnd,hFirst⟩ := forced_neg (fun i => p (b+2+i)) c (by omega) hstep (fun _ => hne _)
  change (p (b+2+c) : ZMod 11) = -1 at hEnd
  change (p (b+2) : ZMod 11) = -1 at hFirst
  have cm : (C : ZMod 11) = 1 := by
    rw [← ZMod.natCast_mod C 11, hm, Nat.cast_one]
  have dp : (A : ZMod 11)*B*C = 8 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, prod, ← ZMod.natCast_mod _ 11,
      show ((2:ℕ)^297+1)%11=8 by decide +kernel]
    norm_num
  rw [cm, mul_one] at dp
  have m1 := congrArg (fun x : ℕ => (x : ZMod 11)) mid
  have m2 := congrArg (fun x : ℕ => (x : ZMod 11)) start
  have m3 := congrArg (fun x : ℕ => (x : ZMod 11)) prev
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    hFirst, hEnd, cm, mul_one] at m1 m2 m3
  have hlast : (p (b+1) : ZMod 11) = -1 := by linear_combination -m1
  have hback : ∀ j, j ≤ b → (p (b+1-j) : ZMod 11) = -1 := by
    intro j
    induction j with
    | zero => exact fun _ => hlast
    | succ j ih =>
      intro hj
      have ht := congrArg (fun x : ℕ => (x : ZMod 11)) (sB (b-1-j) (by omega))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show b-1-j+2 = b+1-j by omega, show b-1-j+1 = b+1-(j+1) by omega,
        ih (by omega)] at ht
      linear_combination -ht
  have hfirst := hback b le_rfl
  rw [show b+1-b=1 by omega] at hfirst
  rw [hfirst] at m2
  have hh : (B : ZMod 11) = 2-8 := by
    linear_combination (B : ZMod 11) * m3 + 2 * m2 - dp
  rw [show (2:ZMod 11)-8=5 by decide] at hh
  apply bad_five hB h3
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast] at hval
  exact hval

open Finset Function
open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1

/-- Number the orbit starting just after an edge whose multiplier contains 3. -/
theorem three_steps {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hcard : Fintype.card ι = 297)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (d : ι → ℕ) (he : ∀ i, 2 * p (f i) + 1 = p i * d i)
    (hK : (univ.filter fun i => d i ≠ 1).card = 3) : False := by
  have hdvd : ∀ i, p i ∣ 2 * p (f i) + 1 := fun i => ⟨d i, he i⟩
  obtain ⟨hbij, hperiod⟩ := orbit_length p hp hinj f hdvd hprod
  have hlarge (i : ι) : 2 ^ (297 - 1) < p i := by
    rw [← hcard]
    exact large_prime p hp (by omega) hprod i
  have hcop (i : ι) : Nat.Coprime (2 ^ 297 + 1) (p i) :=
    ((hp i).coprime_iff_not_dvd.mpr
      (large_not_dvd (by decide : Odd 297) (by decide) (hp i) (hlarge i))).symm
  have havoid (i : ι) (q : ℕ) (hq : q.Prime) (hl : q ≤ 11) : ¬q ∣ p i := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hd
    have hx := hlarge i
    have hy : 11 ≤ (2:ℕ)^(297-1) := by decide +kernel
    omega
  have hprod_d : (∏ i, d i) = 2 ^ 297 + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, d i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (he i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ 297 + 1) := by rw [hprod, hcard, mul_comm]
  obtain ⟨x, _, hx⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff d).mp
    (show 3 ∣ ∏ i, d i by rw [hprod_d]; decide +kernel)
  let y := f x
  have hxy : x ≠ y := by
    intro h
    have hfix : IsFixedPt f x := h.symm
    have hm := hperiod x
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at hm
    omega
  let S := univ.filter fun i => d i ≠ 1
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, fun h => by rw [h] at hx; omega⟩
  have hyS : y ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, consecutive (p y) (p (f y)) (d y) ?_ (he y)
      (havoid _ 3 Nat.prime_three (by decide))⟩
    change 3 ∣ 2 * p (f x) + 1
    rw [he]
    exact dvd_mul_of_dvd_right hx _
  have hy' := mem_erase.mpr ⟨Ne.symm hxy, hyS⟩
  have hsingle : ((S.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hxS]
    exact congrArg (fun n : ℕ => n - 1 - 1) hK
  obtain ⟨z,hz⟩ := card_eq_one.mp hsingle
  have hzmem : z ∈ (S.erase x).erase y := hz.symm ▸ mem_singleton_self z
  obtain ⟨hzy, hzxS⟩ := mem_erase.mp hzmem
  have hzx := (mem_erase.mp hzxS).1
  have hABC : d x * d y * d z = 2^297+1 := by
    have hfull : ∏ i ∈ S, d i = ∏ i, d i := by
      apply prod_subset (subset_univ _)
      intro i hi h
      by_contra hn
      exact h (mem_filter.mpr ⟨hi, hn⟩)
    rw [← hprod_d, ← hfull, ← mul_prod_erase S d hxS,
      ← mul_prod_erase (S.erase x) d hy', hz, prod_singleton, mul_assoc]
  let g := fun j : ℕ => f^[j] y
  have loop : g 296 = x := by
    change f^[296] (f x) = x
    rw [← iterate_succ_apply, show Nat.succ 296 = minimalPeriod f x by rw [hperiod, hcard],
      iterate_minimalPeriod]
  have ginj (i j : ℕ) (hi : i < 297) (hj : j < 297) (e : g i = g j) : i = j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i < minimalPeriod f y by rwa [hperiod, hcard])
      (show j < minimalPeriod f y by rwa [hperiod, hcard])).mp e
  have hall : (range 297).image g = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, hcard]
    exact fun i hi j hj => ginj i j (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨k,hk,hkz⟩ := mem_image.mp (show z ∈ (range 297).image g by rw [hall]; simp)
  have hk0 : k ≠ 0 := by rintro rfl; exact hzy hkz.symm
  have hk6 : k ≠ 296 := by rintro rfl; exact hzx (hkz.symm.trans loop)
  have hklt := mem_range.mp hk
  let a := fun i => p (g i)
  have edge (i : ℕ) : 2 * a (i+1) + 1 = a i * d (g i) := by
    simp only [a, g, iterate_succ_apply']
    exact he _
  have ordStep (j : ℕ) (h0 : 0 < j) (h6 : j < 296) (hne : j ≠ k) :
      2 * a (j+1) + 1 = a j := by
    have hunit : d (g j) = 1 := by
      by_contra h
      have hnotx : g j ≠ x := fun h =>
        (by omega : j ≠ 296) (ginj j 296 (by omega) (by decide) (h.trans loop.symm))
      have hnoty : g j ≠ y := fun h =>
        h0.ne' (ginj j 0 (by omega) (by decide) h)
      have hm : g j ∈ (S.erase x).erase y := mem_erase.mpr
        ⟨hnoty, mem_erase.mpr ⟨hnotx, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
      rw [hz, mem_singleton] at hm
      exact hne (ginj _ _ (by omega) hklt (hm.trans hkz.symm))
    rw [edge, hunit, mul_one]
  refine no_rotated_cycle a (d x) (d y) (d z) (k-1) (295-k)
    (fun i => hcop (g i)) (fun i => havoid (g i) 11 (by norm_num) (by decide))
    hABC hx ?_ (edge 0) ?_ ?_ ?_ (by omega)
  · rw [show k-1+2+(295-k) = 296 by omega, show a 296 = p x by unfold a; rw [loop]]
    exact he x
  · intro j hj
    exact ordStep (j+1) (by omega) (by omega) (by omega)
  · rw [show k-1+2=k+1 by omega, show k-1+1=k by omega, edge, hkz]
  · intro j hj
    exact ordStep (k-1+1+(j+1)) (by omega) (by omega) (by omega)

theorem fixed_set (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hcard : P.card = 297)
    (hK : (P.filter (fun p => ∀ q ∈ P, p ≠ 2 * q + 1)).card = 3)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) : False := by
  classical
  have hc : Fintype.card P = P.card := by simp
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < P.card by omega)
  have : Nonempty P := ⟨⟨a0, ha0⟩⟩
  let p : P → ℕ := fun i => i.1
  have hpP : ∀ i : P, (p i).Prime := fun i => hp i.1 i.2
  have hinj : Injective p := Subtype.val_injective
  have hprod : (∏ i : P, (2 * p i + 1)) = (2 ^ Fintype.card P + 1) * ∏ i : P, p i := by
    have h1 : (∏ i : P, (2 * p i + 1)) = ∏ q ∈ P, (2 * q + 1) :=
      Finset.prod_coe_sort P (fun q => 2 * q + 1)
    have h2 : (∏ i : P, p i) = ∏ q ∈ P, q := Finset.prod_coe_sort P (fun q => q)
    rw [h1, h2, hc]; exact he
  have hex : ∀ i : P, ∃ j : P, p i ∣ 2 * p j + 1 ∧
      ((∃ k : P, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    intro i
    by_cases h : ∃ k : P, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hd : p i ∣ ∏ j : P, p j := dvd_prod_of_mem p (mem_univ i)
      have hL : p i ∣ ∏ j : P, (2 * p j + 1) := by
        rw [hprod]; exact dvd_mul_of_dvd_right hd _
      obtain ⟨j, _, hj⟩ := ((hpP i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose f hf hf2 using hex
  choose d hd using hf

  have hmem (i : P) : d i ≠ 1 ↔ ∀ q ∈ P, p i ≠ 2 * q + 1 := by
    constructor
    · intro h q hq e
      have e' := hf2 i ⟨⟨q,hq⟩, e⟩
      have hh := hd i
      rw [← e'] at hh
      exact h (Nat.eq_of_mul_eq_mul_left (hpP i).pos (hh.symm.trans (mul_one _).symm))
    · intro h e
      have hh := hd i
      rw [e, mul_one] at hh
      exact h (p (f i)) (f i).2 hh.symm
  have him : (univ.filter fun i => d i ≠ 1).image p =
      P.filter (fun t => ∀ q ∈ P, t ≠ 2 * q + 1) := by
    ext t
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨i.2, (hmem i).mp (mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨ht,hq⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨t,ht⟩, mem_filter.mpr
        ⟨mem_univ _, (hmem ⟨t,ht⟩).mpr hq⟩, rfl⟩
  apply three_steps p hpP hinj (hc.trans hcard) hprod f d hd
  rw [← card_image_of_injective _ hinj, him, hK]

end OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1.H4 := by
  intro n hs hc hk ha
  exact OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H4.fixed_set _ (fun _ h => Nat.prime_of_mem_primeFactors h) hc hk
    (OMA.R_OeisA245211_conjecture_R2.squarefree_fixed_point_product hs ha)
