import FormalConjectures.OEIS.«182126»

-- Credit: @djinyus
-- Source: https://oeis.org/A182126
-- The gap product identity also appears in OeisA182126.conjecture1.R1.
/-
Two consecutive prime gaps pay for each occurrence of a large value.
Their total is at most twice the last prime. Thus more than half of
the observations have small span, which forces a lower bound on every
mode frequency. Applying the same accounting to a single mode bounds
its size, with no hypothesis about reduction modulo the third prime.
-/

namespace OMA.R_OeisA182126_conjecture1_R2
open OeisA182126 Finset

theorem mono : Monotone prime := by
  intro i j h
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.sub_le_sub_right h 1)

theorem identity {n : ℕ} (hn : 1 ≤ n) :
    a n = ((prime (n+2) - prime n) * (prime (n+2) - prime (n+1))) % prime (n+2) := by
  have hp := mono (show n ≤ n+2 by omega)
  have hq := mono (show n+1 ≤ n+2 by omega)
  have hid : prime n * prime (n+1) +
      prime (n+2) * ((prime (n+2) - prime n) + (prime (n+2) - prime (n+1))) =
      (prime (n+2) - prime n) * (prime (n+2) - prime (n+1)) + prime (n+2) * prime (n+2) := by
    zify [hp, hq]
    ring
  have hm := congrArg (fun t => t % prime (n+2)) hid
  simpa only [a, if_neg (show n ≠ 0 by omega), Nat.add_mul_mod_self_left] using hm

theorem span_bound {n : ℕ} (hn : 1 ≤ n) : a n ≤ (prime (n+2) - prime n)^2 := by
  rw [identity hn, sq]
  exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_left (mono (Nat.le_succ n)) _))

theorem charge (x s : ℕ) (T : Finset ℕ) (sub : T ⊆ range (x+1))
    (cost : ∀ i ∈ T, s ≤ prime (i+2) - prime i) :
    T.card * s ≤ 2 * prime (x+2) := by
  calc
    _ = ∑ _i ∈ T, s := by simp
    _ ≤ ∑ i ∈ T, (prime (i+2) - prime i) := sum_le_sum cost
    _ ≤ ∑ i ∈ range (x+1), (prime (i+2) - prime i) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i ∈ range (x+1), ((prime (i+1) - prime i) + (prime (i+2) - prime (i+1))) := by
      apply sum_congr rfl
      intro i _
      have l : prime i ≤ prime (i+1) := mono (by omega)
      have u : prime (i+1) ≤ prime (i+2) := mono (by omega)
      omega
    _ ≤ _ := by
      have m : Monotone (fun i => prime (i+1)) := fun _ _ h => mono (by omega)
      rw [sum_add_distrib, sum_range_tsub mono, sum_range_tsub m]
      change prime (x+1) - prime 0 + (prime (x+2) - prime 1) ≤ _
      have l : prime (x+1) ≤ prime (x+2) := mono (by omega)
      omega

theorem mode_bounds {x v d : ℕ} (hv : IsMostFrequent x v)
    (budget : 4 * prime (x+2) < x*d) :
    x < 2 * ((d^2+1) * countA x v) ∧ v ≤ (d * (d^2+1))^2 := by
  let S := Icc 1 x
  let A := S.filter fun i => prime (i+2) - prime i ≤ d
  let B := S.filter fun i => ¬ prime (i+2) - prime i ≤ d
  let F (w : ℕ) := (range (x+1)).filter fun i => 1 ≤ i ∧ a i = w
  have cap := charge x d B (by
    intro i hi
    have := (mem_Icc.mp (mem_filter.mp hi).1).2
    exact mem_range.mpr (by omega)) (by
    intro i hi
    exact (lt_of_not_ge (mem_filter.mp hi).2).le)
  have few : 2 * B.card < x := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    rw [mul_assoc] at this
    omega
  have many : x < 2 * A.card := by
    have h : A.card + B.card = S.card := card_filter_add_card_filter_not ..
    have size : S.card = x := by simp [S]
    omega
  have sub : A ⊆ (range (d^2+1)).biUnion F := by
    intro i hi
    obtain ⟨hs,hd⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hs
    have val := (span_bound lo).trans (Nat.pow_le_pow_left hd 2)
    exact mem_biUnion.mpr ⟨a i,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_range.mpr (by omega),lo,rfl⟩⟩
  have bound := card_biUnion_le_card_mul (range (d^2+1)) F (countA x v) (fun w _ => hv w)
  rw [card_range] at bound
  have high := many.trans_le (Nat.mul_le_mul_left 2 ((card_le_card sub).trans bound))
  refine ⟨high, ?_⟩
  by_contra! huge
  have heavy : countA x v * (d * (d^2+1)) ≤ 2 * prime (x+2) := by
    apply charge x _ (F v) (filter_subset _ _)
    intro i hi
    obtain ⟨_,lo,e⟩ := mem_filter.mp hi
    by_contra! h
    have val := (span_bound lo).trans (Nat.pow_le_pow_left h.le 2)
    omega
  have b := Nat.mul_le_mul_right d high.le
  have eq : 2 * ((d^2+1) * countA x v) * d = 2 * (countA x v * (d * (d^2+1))) := by ring
  omega

-- Only a sparse set of possible wraps is required. The index 1 is charged too.
def H1 : Prop :=
  ∀ x : ℕ, 10^9 < x →
    let d := 4 * prime (x+2) / x + 1
    let bad := (Icc 1 x).filter fun i => i < 2 ∨
      prime (i+2) ≤ (prime (i+2) - prime i)^2
    2 * ((d^2+1) * bad.card) ≤ x

-- Compare just the bounded multiples of four, strictly to allow tied modes.
def H2 : Prop :=
  ∀ x : ℕ, 10^9 < x →
    let d := 4 * prime (x+2) / x + 1
    ∀ v : ℕ, v ≤ (d * (d^2+1))^2 → 4 ∣ v → ¬ 120 ∣ v →
      ∃ k : ℕ, countA x v < countA x (120*k)

theorem odd_prime {i : ℕ} (hi : 2 ≤ i) : prime i % 2 = 1 := by
  have hp : (prime i).Prime := Nat.prime_nth_prime _
  have lt : 2 < prime i := by
    unfold prime
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  exact (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)

theorem main : H1 → H2 → type_of% @OeisA182126.conjecture1 := by
  intro sparse compare x hx v hv
  let d := 4 * prime (x+2) / x + 1
  let bad := (Icc 1 x).filter fun i => i < 2 ∨
    prime (i+2) ≤ (prime (i+2) - prime i)^2
  have budget : 4 * prime (x+2) < x*d := by
    rw [mul_comm x d, ← Nat.div_lt_iff_lt_mul (show 0 < x by omega)]
    exact Nat.lt_succ_self _
  obtain ⟨high,cut⟩ := mode_bounds hv budget
  have four : 4 ∣ v := by
    by_contra miss
    have sub : ((range (x+1)).filter fun i => 1 ≤ i ∧ a i = v) ⊆ bad := by
      intro i hi
      obtain ⟨hr,lo,e⟩ := mem_filter.mp hi
      have up := mem_range.mp hr
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, by omega⟩, ?_⟩
      by_contra! h
      obtain ⟨late,small⟩ := h
      have k := mono (Nat.le_succ i)
      have k' := mono (Nat.le_succ (i+1))
      have l := odd_prime late
      have l' := odd_prime (i := i+1) (by omega)
      have l'' := odd_prime (i := i+2) (by omega)
      have a2 : 2 ∣ prime (i+2) - prime i := by omega
      have b2 : 2 ∣ prime (i+2) - prime (i+1) := by omega
      have lt : (prime (i+2) - prime i) * (prime (i+2) - prime (i+1)) < prime (i+2) := by
        rw [sq] at small
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left k _)) small
      rw [identity lo, Nat.mod_eq_of_lt lt] at e
      exact miss (e ▸ Nat.mul_dvd_mul a2 b2)
    have cnt : countA x v ≤ bad.card := card_le_card sub
    exact (not_lt_of_ge (sparse x hx)) (high.trans_le
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (d^2+1) cnt)))
  by_contra miss
  obtain ⟨k,lt⟩ := compare x hx v cut four miss
  exact (hv _).not_gt lt

end OMA.R_OeisA182126_conjecture1_R2
