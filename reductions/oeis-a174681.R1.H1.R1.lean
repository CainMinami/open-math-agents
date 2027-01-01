import OMAReductions.R_oeis_a174681_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Removing proper powers at both levels of PIP-Goldbach

Write W(t) = Λ(t) Λ(π(t)). The correlation at m includes spurious
terms from composite t and from prime t of composite rank. The former
cost ψ(m) - θ(m). For the latter, change variables on primes only.
The resulting defect is evaluated at the smaller cutoff π(m).

Source: OEIS A174681 and A006450. This step concerns multiples of six.
-/

namespace OMA.R_oeis_a174681_R1_H1_R1

open OMA.S_oeis_a174681 Finset Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical

/-- The error from the ranks of genuine primes is controlled at π(m). -/
def H1 : Prop :=
  ∀ m : ℕ, (∑ p ∈ range (m+1) with p.Prime ∧ ¬p.primeCounting.Prime,
    vonMangoldt p.primeCounting) ≤ psi m.primeCounting - theta m.primeCounting

/-- Growth of an unrestricted weighted convolution. Only domination of the
square-root error with three logarithms is required. -/
def H2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → m % 3 = 0 →
    B * Real.sqrt m * (Real.log m)^3 <
      ∑ t ∈ range (m+1), (vonMangoldt t * vonMangoldt t.primeCounting) *
        (vonMangoldt (m-t) * vonMangoldt (m-t).primeCounting)


lemma rank_formula {p : ℕ} (hp : p.Prime) :
    p.primeCounting = Nat.count Nat.Prime p + 1 := by
  change Nat.count Nat.Prime (p+1) = _
  rw [Nat.count_succ, if_pos hp]

lemma rank_inverse {p : ℕ} (hp : p.Prime) : prime p.primeCounting = p := by
  rw [prime,rank_formula hp,Nat.add_sub_cancel,Nat.nth_count hp]

lemma pip_iff (p : ℕ) : IsPIP p ↔ p.Prime ∧ p.primeCounting.Prime := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨Nat.prime_nth_prime _, ?_⟩
    have h : (prime i).primeCounting = i := by
      change Nat.count Nat.Prime (Nat.nth Nat.Prime (i-1)+1) = i
      rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
      have := hi.two_le
      omega
    rwa [h]
  · rintro ⟨hp,hi⟩
    exact ⟨_,hi,(rank_inverse hp).symm⟩

lemma rank_le (m : ℕ) : m.primeCounting ≤ m := by
  rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_one]
  exact (card_filter_le _ _).trans (by simp)

theorem rank_defect : H1 := by
  intro m
  let T := (range (m+1)).filter fun p => p.Prime ∧ ¬p.primeCounting.Prime
  have inj : Set.InjOn Nat.primeCounting T := by
    intro p hp q hq h
    exact (rank_inverse (mem_filter.mp hp).2.1).symm.trans
      ((congrArg prime h).trans (rank_inverse (mem_filter.mp hq).2.1))
  have sub : T.image Nat.primeCounting ⊆
      (Ioc 0 m.primeCounting).filter fun i => ¬i.Prime := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hp,hc⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,Nat.monotone_primeCounting
      (Nat.le_of_lt_succ (mem_range.mp hm))⟩,hc⟩
    rw [rank_formula hp]
    omega
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg))
  exact le_of_eq (sum_image (f := vonMangoldt) inj).symm


lemma value_defect (m : ℕ) :
    (∑ t ∈ range (m+1) with ¬t.Prime, vonMangoldt t) = psi m - theta m := by
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  have h : range (m+1) = insert 0 (Ioc 0 m) := by
    ext t
    simp
  rw [h,filter_insert,if_pos (by decide : ¬Nat.Prime 0),sum_insert (by simp)]
  simp

lemma log_bound {t m : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    vonMangoldt t ≤ Real.log m := by
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  by_cases h : t = 0
  · simpa [h] using hl
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast ht))

/-- Disjoint accounting of the two ways that t can fail the prime tests. -/
lemma error_mass (h : H1) (m : ℕ) :
    (∑ t ∈ range (m+1),
      ((if ¬t.Prime then vonMangoldt t else 0) +
       (if t.Prime ∧ ¬t.primeCounting.Prime then vonMangoldt t.primeCounting else 0))) ≤
      (psi m - theta m) + (psi m.primeCounting - theta m.primeCounting) := by
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, value_defect]
  exact add_le_add le_rfl (h m)

lemma false_weight {t m : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) (hp : ¬IsPIP t) :
    vonMangoldt t * vonMangoldt t.primeCounting ≤
      ((if ¬t.Prime then vonMangoldt t else 0) +
       (if t.Prime ∧ ¬t.primeCounting.Prime then vonMangoldt t.primeCounting else 0)) *
        Real.log m := by
  by_cases h : t.Prime
  · have hi : ¬t.primeCounting.Prime := fun h' => hp ((pip_iff t).mpr ⟨h,h'⟩)
    simp only [h,hi,not_true_eq_false,↓reduceIte,true_and,zero_add]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (log_bound hm ht) vonMangoldt_nonneg
  · simp only [h,not_false_eq_true,↓reduceIte,false_and,add_zero]
    exact mul_le_mul_of_nonneg_left (log_bound hm ((rank_le t).trans ht)) vonMangoldt_nonneg

lemma pair_majorant {x y a b L : ℝ} (hL : 0 ≤ L) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ L^2) (hy' : y ≤ L^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (bad : x ≤ a*L ∨ y ≤ b*L) :
    x*y ≤ (a+b)*L^3 := by
  rcases bad with h | h
  · apply (mul_le_mul h hy' hy (mul_nonneg ha hL)).trans
    nlinarith [mul_nonneg hb (pow_nonneg hL 3)]
  · apply (mul_le_mul hx' h hy (sq_nonneg _)).trans
    nlinarith [mul_nonneg ha (pow_nonneg hL 3)]


/-- Bound the whole excess over the contribution of genuine ordered pairs.
The endpoints t = 0 and t = m have zero weight and are harmless. -/
theorem correlation_error (h : H1) {m : ℕ} (hm : 1 ≤ m) :
    let W := fun t : ℕ => vonMangoldt t * vonMangoldt t.primeCounting
    let R := (range (m+1)).filter fun t => IsPIP t ∧ IsPIP (m-t)
    (∑ t ∈ range (m+1), W t * W (m-t)) - (∑ t ∈ R, W t * W (m-t)) ≤
      2 * ((psi m - theta m) + (psi m.primeCounting - theta m.primeCounting)) *
        (Real.log m)^3 := by
  intro W R
  let D := fun t : ℕ => (if ¬t.Prime then vonMangoldt t else 0) +
    (if t.Prime ∧ ¬t.primeCounting.Prime then vonMangoldt t.primeCounting else 0)
  let L := Real.log m
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hm)
  have hD (t) : 0 ≤ D t := by
    unfold D
    split_ifs <;> exact add_nonneg (by first | exact vonMangoldt_nonneg | exact le_rfl)
      (by first | exact vonMangoldt_nonneg | exact le_rfl)
  have hW (t) : 0 ≤ W t := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hle (t) (ht : t ≤ m) : W t ≤ L^2 := by
    rw [sq]
    exact mul_le_mul (log_bound hm ht) (log_bound hm ((rank_le t).trans ht))
      vonMangoldt_nonneg hL
  have hrev : ∑ t ∈ range (m+1), D (m-t) = ∑ t ∈ range (m+1), D t :=
    sum_range_reflect D (m+1)
  unfold R
  rw [sum_filter,← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range (m+1), (D t + D (m-t)) * L^3 := by
      apply sum_le_sum
      intro t ht
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      split_ifs with hp
      · rw [sub_self]
        exact mul_nonneg (add_nonneg (hD _) (hD _)) (pow_nonneg hL _)
      rw [sub_zero]
      apply pair_majorant hL (hW _) (hW _) (hle _ ht') (hle _ (Nat.sub_le _ _)) (hD _) (hD _)
      by_cases hg : IsPIP t
      · exact Or.inr (false_weight hm (Nat.sub_le _ _) fun hq => hp ⟨hg,hq⟩)
      exact Or.inl (false_weight hm ht' hg)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,hrev,← two_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (error_mass h m) zero_le_two)
        (pow_nonneg hL _)


/-- Compare the unrestricted convolution with the ordinary count R(m).
This bound holds for all m ≥ 1, without a congruence condition. -/
theorem comparison (h : H1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      let W := fun t : ℕ => vonMangoldt t * vonMangoldt t.primeCounting
      let R := (range (m+1)).filter fun t => IsPIP t ∧ IsPIP (m-t)
      ∑ t ∈ range (m+1), W t * W (m-t) ≤
        (R.card : ℝ) * (Real.log m)^4 + C * Real.sqrt m * (Real.log m)^3 := by
  obtain ⟨c,hc⟩ := psi_sub_theta_le_mul_sqrt
  let B := |c|+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4*B,by positivity,?_⟩
  intro m hm W R
  have hL := Real.log_nonneg (x := (m:ℝ)) (by exact_mod_cast hm)
  have hle (t) (ht : t ≤ m) : W t ≤ (Real.log m)^2 := by
    rw [sq]
    exact mul_le_mul (log_bound hm ht) (log_bound hm ((rank_le t).trans ht))
      vonMangoldt_nonneg hL
  have hpair : (∑ t ∈ R, W t * W (m-t)) ≤ (R.card : ℝ) * (Real.log m)^4 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have ht' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ht).1)
    exact (mul_le_mul (hle _ ht') (hle _ (Nat.sub_le _ _))
      (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (sq_nonneg _)).trans
      (le_of_eq (by ring))
  have hdef (t : ℕ) (ht : t ≤ m) :
      psi t - theta t ≤ B * Real.sqrt m := by
    apply (hc t).trans
    exact mul_le_mul (by unfold B; linarith [le_abs_self c])
      (Real.sqrt_le_sqrt (by exact_mod_cast ht)) (Real.sqrt_nonneg _) hB.le
  have hsum : 2 * ((psi m - theta m) + (psi m.primeCounting - theta m.primeCounting)) ≤
      4*B * Real.sqrt m := by
    linarith only [hdef m le_rfl,hdef _ (rank_le m)]
  have he := (correlation_error h hm).trans
    (mul_le_mul_of_nonneg_right hsum (pow_nonneg hL 3))
  change (∑ t ∈ range (m+1), W t * W (m-t)) - (∑ t ∈ R, W t * W (m-t)) ≤ _ at he
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_left hpair _)

/-- The proposed lower bound actually forces many ordered representations. -/
theorem abundance (h : H1) (h₂ : H2) (K : ℝ) (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → m % 3 = 0 →
      K * Real.sqrt m <
        (((range (m+1)).filter fun t => IsPIP t ∧ IsPIP (m-t)).card : ℝ) * Real.log m := by
  obtain ⟨C,hC,comp⟩ := comparison h
  obtain ⟨N,hN⟩ := h₂ (K+C) (by positivity)
  refine ⟨max 2 N,?_⟩
  intro m hm he hr
  have hL := Real.log_pos (x := (m:ℝ)) (by exact_mod_cast (show 1 < m by omega))
  have hgt := (hN m (by omega) he hr).trans_le (comp m (by omega))
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hL.le 3)
  linarith only [hgt]

theorem main : H1 → H2 → OMA.R_oeis_a174681_R1.H1 := by
  intro h h₂
  obtain ⟨N,hN⟩ := abundance h h₂ 0 le_rfl
  refine ⟨N,?_⟩
  intro m hm he hr
  have hgt := hN m hm he hr
  let R := (range (m+1)).filter fun t => IsPIP t ∧ IsPIP (m-t)
  have hne : R.Nonempty := by
    by_contra hn
    have hz : R.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    change 0 * _ < (R.card : ℝ) * _ at hgt
    simp [hz] at hgt
  obtain ⟨t,ht⟩ := hne
  obtain ⟨hlt,hp,hq⟩ := mem_filter.mp ht
  exact ⟨t,m-t,hp,hq,(Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hlt))).symm⟩

end OMA.R_oeis_a174681_R1_H1_R1

