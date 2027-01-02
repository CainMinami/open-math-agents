import OMAReductions.R_oeis_a144953_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Credit: @kumagi
-- The small-divisor heuristic in @Vigants' desk note motivates the
-- constants. The complete-period estimate and error bounds are unconditional.
namespace OMA.R_oeis_a144953_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- Local densities. Each inner sum is over a full period, independent of X. -/
def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
  |(∑ d ∈ Icc 1 (2^k : ℕ),
    (∑ r ∈ range (72*d), if r % 72 = 3 ∧ d ∣ r^3+2 then
      -(moebius d : ℝ) * Real.log d else 0) / (72*d : ℕ)) - 541/10000| ≤ 3/10000

/-- A weighted lower bound restricted to actual primes, excluding higher powers. -/
def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
  (535/10000 : ℝ) * 2^(4*k) ≤
    ∑ n ∈ ((Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)).filter
      (fun n => (n^3+2).Prime), Real.log (n^3+2 : ℕ)

lemma bound_range (f : ℕ → ℝ) (A : ℝ) (hf : ∀ n, |f n| ≤ A) (x : ℕ) :
    |∑ n ∈ range x, f n| ≤ x * A := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range x) (fun i _ => hf i)

/-- The only losses come from the last incomplete period and the omitted prefix. -/
lemma periods (f : ℕ → ℝ) (m X k : ℕ) (hm : 0 < m) (hk : k ≤ X)
    (A : ℝ) (ha : 0 ≤ A) (hf : ∀ n, |f n| ≤ A) (hp : ∀ n, f (n+m) = f n) :
    |(∑ n ∈ Ico k X, f n) - X * ((∑ n ∈ range m, f n) / (m : ℝ))| ≤
      (2*(m : ℝ)+k)*A := by
  let S := fun x => ∑ n ∈ range x, f n
  let D := S m / (m : ℝ)
  have hd : |D| ≤ A := by
    dsimp only [D,S]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < m), div_le_iff₀ (by positivity), mul_comm A]
    exact bound_range f A hf m
  have peel (x : ℕ) : S (m+x) = S m + S x := by
    dsimp only [S]
    rw [sum_range_add]
    simp only [Nat.add_comm m, hp]
  have cut (x : ℕ) : |S x - (x:ℝ)*D| ≤ 2*(m:ℝ)*A := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases b : x < m
      · have e : |S x| ≤ (m:ℝ)*A := (bound_range f A hf x).trans (by gcongr)
        have g : |(x:ℝ)*D| ≤ (m:ℝ)*A := by
          rw [abs_mul, Nat.abs_cast]
          gcongr
        linarith [abs_sub (S x) ((x:ℝ)*D)]
      · have h := ih (x-m) (by omega)
        have eq : S x = S m + S (x-m) := by rw [← peel, Nat.add_sub_of_le (by omega)]
        have md : (m:ℝ)*D = S m := mul_div_cancel₀ _ (by positivity)
        have e : S x - (x:ℝ)*D = S (x-m) - ((x-m:ℕ):ℝ)*D := by
          rw [eq, Nat.cast_sub (by omega), sub_mul, md]
          ring
        rwa [e]
  have e : (∑ n ∈ Ico k X, f n) = S X - S k := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact sum_range_add_sum_Ico f hk
  rw [e, sub_right_comm]
  exact (abs_sub _ _).trans (by
    rw [add_mul]
    exact add_le_add (cut X) (bound_range f A hf k))

lemma divisibility (d n : ℕ) : d ∣ (n+72*d)^3+2 ↔ d ∣ n^3+2 := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  have he : (n+72*d)^3+2 ≡ n^3+2 [MOD d] := by
    have ht : n+72*d ≡ n [MOD d] := by
      show (n+72*d)%d = n%d
      simp [Nat.add_mul_mod_self_right]
    exact (ht.pow 3).add_right 2
  exact iff_of_eq (congrArg (fun t : ℕ => t = 0) he)


lemma row (n Y : ℕ) :
    (∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ Y), (moebius d : ℝ) * Real.log d) =
      ∑ d ∈ Icc 1 Y, if d ∣ n^3+2 then (moebius d : ℝ) * Real.log d else 0 := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  have hn : n^3+2 ≠ 0 := by omega
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega),h.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2,hn⟩,h.1.2⟩⟩

lemma replace_periods (Y k X : ℕ) (hk : k ≤ X) (hy : k ≤ Y) :
    |(∑ n ∈ (Ico k X).filter (fun n : ℕ => n % 72 = 3),
        ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ Y),
          (moebius d : ℝ) * Real.log d) +
      X * (∑ d ∈ Icc 1 Y,
        (∑ r ∈ range (72*d), if r % 72 = 3 ∧ d ∣ r^3+2 then
          -(moebius d : ℝ) * Real.log d else 0) / (72*d : ℕ))| ≤ 145 * (Y:ℝ)^3 := by
  let f := fun d n : ℕ => if n % 72 = 3 ∧ d ∣ n^3+2 then
      -(moebius d : ℝ) * Real.log d else 0
  have flip :
      (∑ n ∈ (Ico k X).filter (fun n : ℕ => n % 72 = 3),
        ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ Y),
          (moebius d : ℝ) * Real.log d) =
        -(∑ d ∈ Icc 1 Y, ∑ n ∈ Ico k X, f d n) := by
    rw [sum_filter, sum_comm (s := Icc 1 Y), ← sum_neg_distrib]
    apply sum_congr rfl
    intro n _
    rw [row]
    by_cases e : n % 72 = 3
    · simp [f,e,neg_mul,← sum_neg_distrib]
      apply sum_congr rfl
      intro d _
      split <;> simp
    · simp [f,e]
  rw [flip, neg_add_eq_sub, abs_sub_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 Y, 145 * (Y:ℝ)^2 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨dl,du⟩ := mem_Icc.mp hd
      have low : (1:ℝ) ≤ d := by exact_mod_cast dl
      have high : (d:ℝ) ≤ Y := by exact_mod_cast du
      have ky : (k:ℝ) ≤ Y := by exact_mod_cast hy
      have bound (n : ℕ) : |f d n| ≤ Y := by
        dsimp only [f]
        split
        · rw [abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg low)]
          have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
          have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < d by linarith)
          exact (mul_le_mul_of_nonneg_right hμ (Real.log_nonneg low)).trans (by linarith)
        · simp
      have per (n : ℕ) : f d (n+72*d) = f d n := by
        have hm : (n+72*d)%72 = n%72 := by omega
        simp only [f,hm,divisibility]
      refine (periods (f d) (72*d) X k (by omega) hk Y (by positivity) bound per).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α:=ℝ) Y),
        mul_le_mul_of_nonneg_right ky (Nat.cast_nonneg (α:=ℝ) Y)]
    _ = _ := by simp [Nat.card_Icc]; ring

lemma negligible (k : ℕ) (hk : 40 ≤ k) :
    145 * ((2:ℝ)^k)^3 +
      (2^(3*k)+1) * (12*k+1 : ℝ) * Real.log (2^(12*k) : ℕ) ≤ (2:ℝ)^(4*k)/10000 := by
  have exp : 10000 * (145 + 2 * (12*(k:ℝ)+1) * (12*k)) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      push_cast
      have h : (40:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]
  have hl : Real.log (2^(12*k) : ℕ) ≤ 12 * (k:ℝ) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) k)]
  have one : (1:ℝ) ≤ 2^(3*k) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 145 * ((2:ℝ)^k)^3 + (2^(3*k)+2^(3*k)) * (12*k+1 : ℝ) * (12*k) := by
      gcongr
    _ ≤ _ := by
      rw [show 4*k = k*3+k by omega, pow_add, show 3*k = k*3 by omega, pow_mul]
      nlinarith [mul_le_mul_of_nonneg_left exp (show (0:ℝ) ≤ (2^k)^3 by positivity)]


/-- In the normalized small-divisor sum the full discretization error,
including the parent's reserve for prime powers, costs at most 0.0001. -/
lemma estimate (h : H1) : ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
    |(∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3),
        ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ 2^k),
          (moebius d : ℝ) * Real.log d) + (541/10000 : ℝ)*2^(4*k)| +
    ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ) ≤ (4/10000 : ℝ)*2^(4*k) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨max b 40, ?_⟩
  intro k hk
  have hy : k ≤ 2^k := (Nat.lt_two_pow_self).le
  have hx : k ≤ 2^(4*k) := hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e := replace_periods (2^k) k (2^(4*k)) hx hy
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at e
  obtain ⟨elo,ehi⟩ := abs_le.mp e
  have u := hb k (by omega)
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp u).1 (show (0:ℝ) ≤ 2^(4*k) by positivity)
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp u).2 (show (0:ℝ) ≤ 2^(4*k) by positivity)
  have z := negligible k (by omega)
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [elo,ehi,lo,hi,z]

/-- In particular the local estimate suffices for the other parent step too. -/
theorem small_divisors (h : H1) : OMA.R_oeis_a144953_R1.H1 := by
  obtain ⟨B,hB⟩ := estimate h
  intro b
  let k := max B b
  refine ⟨k, le_max_right _ _, ?_⟩
  have e := hB k (le_max_left _ _)
  have hn : 0 ≤ ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ) := by
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ (2:ℕ)^(12*k) from Nat.succ_le_of_lt (by positivity))
  rw [← le_sub_iff_add_le, abs_le] at e
  linarith only [e.2, hn, show (0:ℝ) < 2^(4*k) by positivity]

lemma split_sum (S : Finset ℕ) (Y : ℕ) :
    (∑ n ∈ S, ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ Y),
        (moebius d : ℝ) * Real.log d) +
    (∑ n ∈ S, ∑ d ∈ (n^3+2).divisors.filter (fun d => ¬ d ≤ Y),
        (moebius d : ℝ) * Real.log d) =
    -(∑ n ∈ S, vonMangoldt (n^3+2)) := by
  rw [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  rw [sum_filter_add_sum_filter_not]
  exact sum_moebius_mul_log_eq

lemma primes_only (S : Finset ℕ) :
    (∑ n ∈ S.filter (fun n => (n^3+2).Prime), Real.log (n^3+2 : ℕ)) ≤
      ∑ n ∈ S, vonMangoldt (n^3+2) := by
  rw [sum_filter]
  apply sum_le_sum
  intro n _
  split
  next hp => exact (vonMangoldt_apply_prime hp).symm.le
  next => exact vonMangoldt_nonneg


/-- Peel off the proper powers, using the count from the parent file. -/
lemma power_loss (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n < 2^(4*k) ∧ n % 72 = 3) :
    (∑ n ∈ S, vonMangoldt (n^3+2)) ≤
      (∑ n ∈ S.filter (fun n => (n^3+2).Prime), Real.log (n^3+2 : ℕ)) +
      ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ) := by
  classical
  let T := S.filter fun n => IsPrimePow (n^3+2) ∧ ¬ (n^3+2).Prime
  have card : (T.card : ℝ) ≤ ((2:ℝ)^(3*k)+1) * (12*k+1) := by
    have hc := OMA.R_oeis_a144953_R1.count k T (by
      intro n hn
      obtain ⟨h,hp⟩ := mem_filter.mp hn
      exact ⟨(hs n h).1,(hs n h).2,hp⟩)
    exact_mod_cast hc
  have hl : 0 ≤ Real.log (2^(12*k) : ℕ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ (2:ℕ)^(12*k) from Nat.succ_le_of_lt (by positivity))
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right card hl) _)
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  dsimp only [T]
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  by_cases hp : (n^3+2).Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  by_cases pp : IsPrimePow (n^3+2)
  · rw [if_neg hp, if_pos (And.intro pp hp), zero_add]
    apply vonMangoldt_le_log.trans
    apply Real.log_le_log (by positivity)
    obtain ⟨upper,rem⟩ := hs n hn
    have hg : 3 ≤ n := by omega
    exact_mod_cast (show n^3+2 ≤ 2^(12*k) by
      rw [show 12*k = 4*k*3 by omega, pow_mul]
      exact le_trans (by nlinarith : n^3+2 ≤ (n+1)^3) (Nat.pow_le_pow_left upper 3))
  · simp [hp, pp, vonMangoldt_eq_zero_iff.mpr pp]

/-- The requested estimate forces a nearly matching lower bound under H1. -/
theorem necessary (h : H1) (tail : OMA.R_oeis_a144953_R1.H2) :
    ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
      (527/10000 : ℝ) * 2^(4*k) ≤
        ∑ n ∈ ((Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)).filter
          (fun n => (n^3+2).Prime), Real.log (n^3+2 : ℕ) := by
  obtain ⟨b,hb⟩ := estimate h
  obtain ⟨c,hc⟩ := tail
  refine ⟨max b c, ?_⟩
  intro k hk
  let S := (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)
  have e := hb k (by omega)
  have g := hc k (by omega)
  have pow := power_loss k S (by
    intro n hn
    obtain ⟨ha,hr⟩ := mem_filter.mp hn
    exact ⟨(mem_Ico.mp ha).2,hr⟩)
  have z := split_sum S (2^k)
  have hm : 0 ≤ ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ) := by
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ (2:ℕ)^(12*k) from Nat.succ_le_of_lt (by positivity))
  rw [← le_sub_iff_add_le, abs_le] at e
  dsimp only [S] at pow z
  linarith only [e.2,g,pow,z,hm]

theorem main : H1 → H2 → OMA.R_oeis_a144953_R1.H2 := by
  intro h p
  obtain ⟨b,hb⟩ := estimate h
  obtain ⟨c,hc⟩ := p
  refine ⟨max b c, ?_⟩
  intro k hk
  let S := (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)
  have e := hb k (by omega)
  have g := (hc k (by omega)).trans (primes_only S)
  have z := split_sum S (2^k)
  rw [← le_sub_iff_add_le, abs_le] at e
  dsimp only [S] at g z
  linarith only [e.1,g,z]

end OMA.R_oeis_a144953_R1_H2_R1

