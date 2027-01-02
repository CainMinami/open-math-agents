import OMAReductions.R_mo_412623_R1
import Mathlib

/-!
# A necessary toll at composite division lengths

Source: https://mathoverflow.net/questions/412623 (Bernardo Recamán Santos)
Credit: @retiredrats
The prime-power obstruction and the scales 10^(5r), 10^(4r) are inspired
by @bigdegenenergy's proof of mo-412623.R1.H1. That result treats a path
with no divisions. Here divisions can intervene arbitrarily often.

For each prime at most X keep a truncated valuation of the current term.
Multiplication fills at least one new slot. A division by d can lose
at most Omega(d) slots. One of those slots is free because the comparison
map M(x) = x * digits(x) satisfies y <= M(x) implies y/digits(y) <= x.
Iterating the comparison bounds the current term by an iterate of M at
index at most the slot capacity plus the total excess Omega(d)-1 charged
only at divisions. H1 is a finite prime-counting estimate. Under H1 every
first passage to X digits has strictly more than X/(60r) units of excess.
H2, the remaining dynamical problem, asks for one scale with a smaller bill.
-/

namespace OMA.R_mo_412623_R1_H2_R1
open OMA.S_mo_412623

def H1 : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    let X := 10^(5*r)
    let Y := 10^(4*r)
    12*r + 60*r*(∑ p ∈ Nat.primesLE X, if Y < p then 1 else 20*r) < 11*X

def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ i : ℕ, 10 ≤ (Nat.digits 10 (step^[i] m)).length) →
    (∀ T : ℕ, ∃ i ≥ T, (Nat.digits 10 (step^[i] m)).length ∣ step^[i] m) →
    ∃ r : ℕ, (Nat.digits 10 m).length + 10 ≤ r ∧
      ∀ N : ℕ, 10^(5*r) ≤ (Nat.digits 10 (step^[N] m)).length →
        (∀ i < N, (Nat.digits 10 (step^[i] m)).length < 10^(5*r)) →
        60*r*(∑ i ∈ Finset.range N,
          let d := (Nat.digits 10 (step^[i] m)).length
          if d ∣ step^[i] m then d.primeFactorsList.length - 1 else 0) ≤ 10^(5*r)

theorem count_pos {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 10 x).length := by
  rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
  simpa using Nat.succ_le_of_lt hx

theorem live {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < step^[i] m := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold step
    dsimp only
    split_ifs with h
    · exact Nat.div_pos (Nat.le_of_dvd ih h) (count_pos ih)
    · exact Nat.mul_pos ih (count_pos ih)

theorem slots_cover {r p d : ℕ} (hr : 10 ≤ r) (hp : p.Prime)
    (hd : 0 < d) (cut : d < 10^(5*r)) :
    d.factorization p ≤ if 10^(4*r) < p then 1 else 20*r := by
  have lt : p ^ (d.factorization p) < 10^(5*r) :=
    lt_of_le_of_lt (Nat.le_of_dvd hd (Nat.ordProj_dvd d p)) cut
  split_ifs with big
  · by_contra! h
    apply (Nat.not_le.mpr lt)
    calc
      10^(5*r) ≤ (10^(4*r))^2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p^2 := Nat.pow_le_pow_left big.le _
      _ ≤ p^(d.factorization p) := Nat.pow_le_pow_right hp.pos h
  · have le : 2^(d.factorization p) ≤ 2^(20*r) := calc
      2^(d.factorization p) ≤ p^(d.factorization p) := Nat.pow_le_pow_left hp.two_le _
      _ ≤ 10^(5*r) := lt.le
      _ ≤ (2^4)^(5*r) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(20*r) := by rw [← pow_mul]; congr 1; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem add_slot (r x d : ℕ) (hr : 10 ≤ r) (hx : 0 < x) (hd : 0 < d)
    (cut : d < 10^(5*r)) (miss : ¬ d ∣ x) :
    let S := Nat.primesLE (10^(5*r))
    let cap := fun p : ℕ => if 10^(4*r) < p then 1 else 20*r
    (∑ p ∈ S, min (x.factorization p) (cap p)) <
      ∑ p ∈ S, min ((x*d).factorization p) (cap p) := by
  intro S cap
  have miss' : ¬ ∀ p : ℕ, p.Prime → d.factorization p ≤ x.factorization p :=
    fun h => miss ((Nat.factorization_prime_le_iff_dvd hd.ne' hx.ne').mp h)
  push Not at miss'
  obtain ⟨p,hp,hi⟩ := miss'
  have pp : p ≤ d := calc
    p = p^1 := by simp
    _ ≤ p^(d.factorization p) := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ d := Nat.le_of_dvd hd (Nat.ordProj_dvd d p)
  rw [Nat.factorization_mul hx.ne' hd.ne']
  simp only [Finsupp.add_apply]
  apply Finset.sum_lt_sum
  · intro a _
    exact min_le_min_right _ (Nat.le_add_right _ _)
  · refine ⟨p,Nat.mem_primesLE.mpr ⟨le_trans pp cut.le,hp⟩,?_⟩
    have bound : d.factorization p ≤ cap p := slots_cover hr hp hd cut
    omega

theorem division_loss (S : Finset ℕ) (cap : ℕ → ℕ) (x d : ℕ)
    (hx : 0 < x) (hd : 0 < d) (h : d ∣ x) :
    (∑ p ∈ S, min (x.factorization p) (cap p)) ≤
      (∑ p ∈ S, min ((x / d).factorization p) (cap p)) + d.primeFactorsList.length := by
  have sumle : (∑ p ∈ S, d.factorization p) ≤ d.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_sum_factorization]
    change _ ≤ ∑ p ∈ d.factorization.support, d.factorization p
    have same : (∑ p ∈ S, d.factorization p) =
        ∑ p ∈ S ∩ d.factorization.support, d.factorization p := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro a ha ha'
      by_contra ne
      exact ha' (Finset.mem_inter.mpr ⟨ha,Finsupp.mem_support_iff.mpr ne⟩)
    rw [same]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  apply le_trans _ (Nat.add_le_add_left sumle _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  have hp : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx h) hd
  have hv : x.factorization p = (x / d).factorization p + d.factorization p := by
    have H := Nat.factorization_mul hp.ne' hd.ne'
    rw [Nat.div_mul_cancel h] at H
    rw [H, Finsupp.add_apply]
  omega

theorem compare_step {m x i j : ℕ} (hm : 0 < m) (hx : 0 < x) :
    let M := fun y : ℕ => y * (Nat.digits 10 y).length
    x ≤ M^[i] m →
    (if (Nat.digits 10 x).length ∣ x then i ≤ j + 1 else i < j) →
    step x ≤ M^[j] m := by
  intro M h hstep
  have mono : Monotone M := fun a b hab =>
    Nat.mul_le_mul hab (Nat.le_length_digits_le 10 a b hab)
  have hmono : Monotone (fun k : ℕ => M^[k] m) :=
    mono.monotone_iterate_of_le_map (Nat.le_mul_of_pos_right m (count_pos hm))
  unfold step
  dsimp only
  by_cases dv : (Nat.digits 10 x).length ∣ x
  · rw [if_pos dv] at hstep ⊢
    have up : x ≤ M (M^[j] m) := by
      have e : M^[i] m ≤ M^[j+1] m := hmono hstep
      rw [Function.iterate_succ_apply'] at e
      exact le_trans h e
    by_cases before : x ≤ M^[j] m
    · exact le_trans (Nat.div_le_self _ _) before
    · apply Nat.div_le_of_le_mul
      have len := Nat.le_length_digits_le 10 (M^[j] m) x (Nat.le_of_not_ge before)
      rw [Nat.mul_comm]
      exact le_trans up (Nat.mul_le_mul_left _ len)
  · rw [if_neg dv] at hstep ⊢
    have b : M^[i+1] m ≤ M^[j] m := hmono hstep
    rw [Function.iterate_succ_apply'] at b
    exact le_trans (mono h) b

theorem digit_barrier (m k j : ℕ) (hk : 0 < k)
    (small : (Nat.digits 10 m).length + k*j < 10^k) :
    let M := fun x : ℕ => x * (Nat.digits 10 x).length
    (Nat.digits 10 (M^[j] m)).length ≤ (Nat.digits 10 m).length + k*j := by
  intro M
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ] at small ⊢
    have prev := ih (by omega)
    let a := M^[j] m
    have bound : (Nat.digits 10 a).length < 10^k := lt_of_le_of_lt prev (by omega)
    have less : M a < 10^((Nat.digits 10 a).length+k) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) bound
    have len : (Nat.digits 10 (M a)).length ≤ (Nat.digits 10 a).length + k := by
      by_contra! h
      exact (Nat.not_le.mpr less) ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp h)
    rw [Function.iterate_succ_apply']
    exact le_trans len (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right prev _)

set_option maxHeartbeats 1800000 in
theorem passage (prime_bound : H1) (m r N : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length + 10 ≤ r)
    (hit : 10^(5*r) ≤ (Nat.digits 10 (step^[N] m)).length)
    (before : ∀ i < N, (Nat.digits 10 (step^[i] m)).length < 10^(5*r)) :
    10^(5*r) < 60*r*(∑ i ∈ Finset.range N,
      let d := (Nat.digits 10 (step^[i] m)).length
      if d ∣ step^[i] m then d.primeFactorsList.length - 1 else 0) := by
  let X := 10^(5*r)
  let Y := 10^(4*r)
  let S := Nat.primesLE X
  let cap := fun p : ℕ => if Y < p then 1 else 20*r
  let F := fun x : ℕ => ∑ p ∈ S, min (x.factorization p) (cap p)
  let M := fun x : ℕ => x * (Nat.digits 10 x).length
  let cost := fun i : ℕ =>
    let d := (Nat.digits 10 (step^[i] m)).length
    if d ∣ step^[i] m then d.primeFactorsList.length - 1 else 0
  let E := fun n : ℕ => ∑ i ∈ Finset.range n, cost i
  have r10 : 10 ≤ r := by omega
  have track : ∀ i ≤ N, step^[i] m ≤ M^[F (step^[i] m) + E i] m := by
    intro i
    induction i with
    | zero =>
      intro _
      have mono : Monotone M := fun a b hab =>
        Nat.mul_le_mul hab (Nat.le_length_digits_le 10 a b hab)
      have growth := mono.monotone_iterate_of_le_map (show m ≤ M m from
        Nat.le_mul_of_pos_right m (count_pos hm))
      exact growth (Nat.zero_le (F (step^[0] m) + E 0))
    | succ i ih =>
      intro bound
      have hi : i < N := bound
      have base := ih hi.le
      let x := step^[i] m
      let d := (Nat.digits 10 x).length
      have hx : 0 < x := live hm i
      have hd : 0 < d := count_pos hx
      have bill : E (i+1) = E i + if d ∣ x then d.primeFactorsList.length-1 else 0 :=
        Finset.sum_range_succ cost i
      rw [Function.iterate_succ_apply']
      apply compare_step (i:=F x + E i) hm hx base
      change (if d ∣ x then F x + E i ≤ F (step x) + E (i+1) + 1
        else F x + E i < F (step x) + E (i+1))
      by_cases h : d ∣ x
      · have l : F x ≤ F (x/d) + d.primeFactorsList.length :=
          division_loss S cap x d hx hd h
        have eq : step x = x/d := if_pos h
        rw [if_pos h,eq,bill,if_pos h]
        omega
      · have l : F x < F (x*d) := add_slot r x d r10 hx hd (before i hi) h
        have eq : step x = x*d := if_neg h
        rw [if_neg h,eq,bill,if_neg h]
        omega
  let J := F (step^[N] m) + E N
  have bound : X ≤ (Nat.digits 10 m).length + (5*r)*J := by
    by_contra! small
    have h := digit_barrier m (5*r) J (by omega) small
    exact Nat.not_lt_of_le hit (lt_of_le_of_lt
      (Nat.le_length_digits_le 10 _ _ (track N le_rfl)) (lt_of_le_of_lt h small))
  have pc : 12*r + 60*r*(∑ p ∈ S, cap p) < 11*X := prime_bound r r10
  have limited : F (step^[N] m) ≤ ∑ p ∈ S, cap p :=
    Finset.sum_le_sum fun p _ => min_le_right _ _
  have lifted := Nat.mul_le_mul_left (60*r) limited
  change X < 60*r*E N
  unfold J at bound
  linarith

theorem main : H1 → H2 → OMA.R_mo_412623_R1.H2 := by
  intro prime_bound sparse m hm large grow divs
  obtain ⟨r,hr,small⟩ := sparse m hm large divs
  have reaches : ∃ i : ℕ, 10^(5*r) ≤ (Nat.digits 10 (step^[i] m)).length := by
    obtain ⟨i,hi⟩ := grow (10^(5*r))
    exact ⟨i,hi i le_rfl⟩
  let N := Nat.find reaches
  have hit : 10^(5*r) ≤ (Nat.digits 10 (step^[N] m)).length := Nat.find_spec reaches
  have early : ∀ i < N, (Nat.digits 10 (step^[i] m)).length < 10^(5*r) :=
    fun i h => Nat.lt_of_not_ge (Nat.find_min reaches h)
  exact (Nat.not_le.mpr (passage prime_bound m r N hm hr hit early)) (small N hit early)

end OMA.R_mo_412623_R1_H2_R1
