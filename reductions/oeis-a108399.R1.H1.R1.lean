import OMAReductions.R_oeis_a108399_R1

/-!
# Discrete partial summation for the golden prime image
-- Credit: @djinyus
-- Source: https://oeis.org/A108399
-- Credit: @MonMothma1ABY (small-divisor discrepancy in the parent reduction)

Separate the endpoint counts, weighted by the number of binary scales
remaining, from the partial counts, weighted by 1/k. Neither estimate
involves real logarithms. Only odd moduli occur.
-/

namespace OMA.R_oeis_a108399_R1_H1_R1
open Finset Real OMA.R_oeis_a108399_R1

theorem partial_log (T : Finset ℕ) {X U d : ℕ} (hd : 0 < d)
    (ht : ∀ t ∈ T, 0 < t ∧ X ≤ t ∧ t ≤ U) :
    (∑ t ∈ T, if d ∣ t then Real.log (t / d : ℕ) else 0) =
      (Real.log U - Real.log d) * ((T.filter fun t => d ∣ t).card : ℝ) -
      ∑ k ∈ Ico X U, (Real.log (k+1 : ℕ) - Real.log k) *
        ((T.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ) := by
  simp only [← sum_boole, mul_sum]
  rw [sum_comm (s := Ico X U), ← sum_sub_distrib]
  refine sum_congr rfl fun t h => ?_
  obtain ⟨pos,lo,hi⟩ := ht t h
  by_cases dv : d ∣ t
  · have cut : (Ico X U).filter (fun k => t ≤ k) = Ico t U := by
      ext k
      simp only [mem_filter,mem_Ico]
      omega
    rw [if_pos dv,Nat.cast_div_charZero dv,Real.log_div (by positivity) (by positivity)]
    simp only [dv,true_and,if_true,mul_one,mul_ite,mul_zero]
    rw [← sum_filter,cut, sum_Ico_sub (fun k : ℕ => Real.log k) hi]
    ring
  · simp [dv]

theorem width {d U E : ℕ} (hd : 0 < d) (hu : d ≤ U) (he : U = 2^E) :
    |Real.log U - Real.log d| ≤ 7/10 * ((E : ℝ) - Nat.log 2 d) := by
  have pow := Nat.pow_log_le_self 2 hd.ne'
  have le : Nat.log 2 d ≤ E := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact pow.trans (hu.trans_eq he)
  have pd : 0 < (d : ℝ) := by positivity
  have lm := Real.log_le_log pd (show (d : ℝ) ≤ U by exact_mod_cast hu)
  have ll := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 d))
    (show (2:ℝ)^(Nat.log 2 d) ≤ d by exact_mod_cast pow)
  rw [Real.log_pow] at ll
  rw [abs_of_nonneg (sub_nonneg.mpr lm),he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have gap : 0 ≤ (E : ℝ) - Nat.log 2 d := sub_nonneg.mpr (by exact_mod_cast le)
  have h : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_right h gap]

theorem increment {k : ℕ} (hk : 0 < k) :
    |Real.log (k+1 : ℕ) - Real.log k| ≤ 1 / (k : ℝ) := by
  have pos : 0 < (k : ℝ) := by positivity
  have mono := Real.log_le_log pos (show (k : ℝ) ≤ (k+1 : ℕ) by exact_mod_cast Nat.le_succ k)
  rw [abs_of_nonneg (sub_nonneg.mpr mono), ← Real.log_div (by positivity) pos.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem compare_one (S Q : Finset ℕ) {X U d E : ℕ} (hx : 0 < X)
    (hd : 0 < d) (hu : d ≤ U) (he : U = 2^E)
    (hs : ∀ t ∈ S, 0 < t ∧ X ≤ t ∧ t ≤ U)
    (hq : ∀ t ∈ Q, 0 < t ∧ X ≤ t ∧ t ≤ U) :
    let R := fun t : ℕ => if d ∣ t then Real.log (t / d : ℕ) else 0
    let B := (Q.card : ℝ) * ((S.filter fun t => d ∣ t).card : ℝ) -
      (S.card : ℝ) * ((Q.filter fun t => d ∣ t).card : ℝ)
    let D := fun k : ℕ =>
      (Q.card : ℝ) * ((S.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ) -
      (S.card : ℝ) * ((Q.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ)
    |(Q.card : ℝ) * (∑ t ∈ S, R t) - (S.card : ℝ) * (∑ t ∈ Q, R t)| ≤
      7/10 * (((E : ℝ) - Nat.log 2 d) * |B|) + ∑ k ∈ Ico X U, |D k| / k := by
  intro R B D
  let w := fun k : ℕ => Real.log (k+1 : ℕ) - Real.log k
  have eq : (Q.card : ℝ) * (∑ t ∈ S, R t) - (S.card : ℝ) * (∑ t ∈ Q, R t) =
      (Real.log U - Real.log d) * B - ∑ k ∈ Ico X U, w k * D k := by
    unfold R
    rw [partial_log S hd hs,partial_log Q hd hq,mul_sub,mul_sub (S.card : ℝ),
      mul_sum,mul_sum]
    rw [show ∀ a b c e : ℝ, a-b-(c-e) = a-c-(b-e) by intros; ring,
      ← sum_sub_distrib]
    congr 1
    · unfold B
      ring
    · refine sum_congr rfl fun k _ => ?_
      unfold D w
      ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (width hd hu he) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul,div_eq_mul_one_div,mul_comm |D k|]
    exact mul_le_mul_of_nonneg_right (increment (hx.trans_le (mem_Ico.mp hk).1)) (abs_nonneg _)

def H1 : Prop :=
  ∀ m : ℕ, 12 ≤ m →
    let M : ℕ := 2 ^ m
    let X := M ^ 2
    let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
    let S := ((Ioc X (16*X)).filter Nat.Prime).image
      (fun p : ℕ => 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1)
    let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
    let B := fun d : ℕ =>
      (Q.card : ℝ) * ((S.filter fun t => d ∣ t).card : ℝ) -
      (S.card : ℝ) * ((Q.filter fun t => d ∣ t).card : ℝ)
    7 * (∑ d ∈ (Icc 1 (4*M)).filter Odd, (((2*m+5 : ℕ) : ℝ) - Nat.log 2 d) * |B d|)
      ≤ 3 * (S.card : ℝ) * Q.card

def H2 : Prop :=
  ∀ m : ℕ, 12 ≤ m →
    let M : ℕ := 2 ^ m
    let X := M ^ 2
    let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
    let S := ((Ioc X (16*X)).filter Nat.Prime).image
      (fun p : ℕ => 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1)
    let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
    let D := fun d k : ℕ =>
      (Q.card : ℝ) * ((S.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ) -
      (S.card : ℝ) * ((Q.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ)
    5 * (∑ d ∈ (Icc 1 (4*M)).filter Odd, ∑ k ∈ Ico X (32*X), |D d k| / k)
      ≤ (S.card : ℝ) * Q.card

theorem main : H1 → H2 → OMA.R_oeis_a108399_R1.H1 := by
  intro endpoint partialBound m hm M X A S Q R
  let B := fun d : ℕ =>
    (Q.card : ℝ) * ((S.filter fun t => d ∣ t).card : ℝ) -
    (S.card : ℝ) * ((Q.filter fun t => d ∣ t).card : ℝ)
  let D := fun d k : ℕ =>
    (Q.card : ℝ) * ((S.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ) -
    (S.card : ℝ) * ((Q.filter fun t => d ∣ t ∧ t ≤ k).card : ℝ)
  let F := fun d : ℕ =>
    |(Q.card : ℝ) * (∑ t ∈ S, R d t) - (S.card : ℝ) * (∑ t ∈ Q, R d t)|
  let J := (Icc 1 (4*M)).filter Odd
  have hx : 4 ≤ X :=
    le_trans (by decide : 4 ≤ ((2 : ℕ)^12)^2)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hm) 2)
  have he : 32*X = 2^(2*m+5) := by
    unfold X M
    rw [pow_add,mul_comm 2 m,pow_mul]
    ring
  have hs : ∀ t ∈ S, 0 < t ∧ X ≤ t ∧ t ≤ 32*X ∧ t%2 = 1 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨i,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp i
    obtain ⟨_,gt,le,odd⟩ := golden_round pr.two_le
    exact ⟨by omega,by omega,by omega,odd⟩
  have hq : ∀ t ∈ Q, 0 < t ∧ X ≤ t ∧ t ≤ 32*X ∧ t%2 = 1 := by
    intro t ht
    obtain ⟨i,odd⟩ := mem_filter.mp ht
    obtain ⟨l,u⟩ := mem_Ioc.mp i
    have hA : X ≤ 2*A ∧ A ≤ X := golden_A hx
    exact ⟨by omega,by omega,by omega,odd⟩
  have odd_only : ∑ d ∈ J, F d = ∑ d ∈ Icc 1 (4*M), F d := by
    refine sum_filter_of_ne fun d _ nz => ?_
    by_contra nodd
    have ev := Nat.not_odd_iff_even.mp nodd
    have zero (t : ℕ) (odd : t%2 = 1) : R d t = 0 := by
      exact if_neg fun dv => (Nat.not_odd_iff_even.mpr (ev.trans_dvd dv)) (Nat.odd_iff.mpr odd)
    have zS := sum_eq_zero (s := S) (f := R d) fun t ht => zero t (hs t ht).2.2.2
    have zQ := sum_eq_zero (s := Q) (f := R d) fun t ht => zero t (hq t ht).2.2.2
    exact nz (by simp [F,zS,zQ])
  change (∑ d ∈ Icc 1 (4*M), F d) ≤ _
  rw [← odd_only]
  have e : 7 * (∑ d ∈ J, (((2*m+5 : ℕ) : ℝ) - Nat.log 2 d) * |B d|) ≤
      3 * (S.card : ℝ) * Q.card := endpoint m hm
  have p : 5 * (∑ d ∈ J, ∑ k ∈ Ico X (32*X), |D d k| / k) ≤
      (S.card : ℝ) * Q.card := partialBound m hm
  calc
    _ ≤ ∑ d ∈ J, (7/10 * ((((2*m+5 : ℕ) : ℝ) - Nat.log 2 d) * |B d|) +
          ∑ k ∈ Ico X (32*X), |D d k| / k) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have mx : M ≤ X := Nat.le_self_pow (by decide : 2 ≠ 0) M
      exact compare_one S Q (X := X) (d := d) (by omega) lo (by omega) he
        (fun t ht => ⟨(hs t ht).1,(hs t ht).2.1,(hs t ht).2.2.1⟩)
        (fun t ht => ⟨(hq t ht).1,(hq t ht).2.1,(hq t ht).2.2.1⟩)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      linarith

end OMA.R_oeis_a108399_R1_H1_R1
