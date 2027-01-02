import OMAStatements.S_oeis_a088502
import Mathlib

/-!
# A088502 via moments of roots modulo primes

For N² < p ≤ 2N², assign a root n of F(n) = n²+n−1 in [N,N²)
the weight p/F(n). At fixed n the prime is unique if present, and
the weight is either one or at most one fifth. We bound the first
moment and prove geometric convergence of higher moments to the
number of prime values in the window.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a088502_R2
open OMA.S_oeis_a088502 Finset

lemma factor_gap {n p a : ℕ} (hn : 2 ≤ n) (h : n^2+n-1 = p*a) :
    a = 1 ∨ 5 ≤ a := by
  have aux (m : ℕ) (hm : m ∣ a) : ((n%m)^2 + n%m)%m = 1%m := by
    have eq : n^2+n = p*a+1 := by omega
    have hv : (n^2+n)%m = 1%m := by
      rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hm p),
        zero_add, Nat.mod_mod]
    rw [Nat.add_mod, Nat.pow_mod, Nat.mod_add_mod] at hv
    exact hv
  have h2 : ¬2 ∣ a := by
    intro h
    have hh := aux 2 h
    have := Nat.mod_lt n (show 0 < 2 by decide)
    interval_cases n % 2 <;> norm_num at hh
  have h3 : ¬3 ∣ a := by
    intro h
    have hh := aux 3 h
    have := Nat.mod_lt n (show 0 < 3 by decide)
    interval_cases n % 3 <;> norm_num at hh
  omega

lemma unique_large {N n v p q : ℕ} (hn : n ∈ Ico N (N^2)) (hN : 2 ≤ N)
    (hv : v = n^2+n-1) (hp : p.Prime) (hq : q.Prime)
    (lp : N^2 < p) (lq : N^2 < q) (dp : p ∣ v) (dq : q ∣ v) : p = q := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  obtain ⟨a, ha⟩ := dp
  have va : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ha; omega)
  rcases hq.dvd_mul.mp (ha ▸ dq : q ∣ p*a) with h|h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one |>.symm
  · have hb := Nat.le_of_dvd va h
    have := Nat.mul_le_mul (show n+1 ≤ p by omega) (show n+1 ≤ a by omega)
    have upper : v ≤ n^2+n := by omega
    exfalso
    nlinarith only [this, ha, upper, Nat.zero_le n]

lemma root_weight {N n v : ℕ} (hN : 2 ≤ N) (hn : n ∈ Ico N (N^2))
    (hv : v = n^2+n-1) :
    let P := (Ioc (N^2) (2*N^2)).filter fun p => p.Prime ∧ p ∣ v
    let w := ∑ p ∈ P, (p : ℝ) / v
    0 ≤ w ∧ w ≤ 2*(N : ℝ)^2 / v ∧
      (if v.Prime ∧ v ∈ Ioc (N^2) (2*N^2) then w = 1 else 5*w ≤ 1) := by
  let P := (Ioc (N^2) (2*N^2)).filter fun p => p.Prime ∧ p ∣ v
  let w := ∑ p ∈ P, (p : ℝ)/v
  have lo := (mem_Ico.mp hn).1
  have pos : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have evalp (p : ℕ) (h : p ∈ P) : w = (p : ℝ)/v := by
    apply sum_eq_single_of_mem p h
    intro q hq ne
    obtain ⟨hp',pp,dp⟩ := mem_filter.mp h
    obtain ⟨hq',pq,dq⟩ := mem_filter.mp hq
    exact (ne (unique_large hn hN hv pq pp (mem_Ioc.mp hq').1 (mem_Ioc.mp hp').1 dq dp)).elim
  refine ⟨sum_nonneg fun _ _ => by positivity, ?_, ?_⟩
  · rcases P.eq_empty_or_nonempty with h|⟨p,h⟩
    · change (∑ p ∈ P, (p : ℝ)/v) ≤ _
      rw [h, sum_empty]
      positivity
    · change w ≤ _
      rw [evalp p h]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp h).1).2) pos.le
  · split
    next h => exact (evalp v (mem_filter.mpr ⟨h.2,h.1,dvd_refl v⟩)).trans (div_self pos.ne')
    next h =>
      rcases P.eq_empty_or_nonempty with e|⟨p,hp⟩
      · change 5 * (∑ p ∈ P, (p : ℝ)/v) ≤ _
        simp [e]
      change 5 * w ≤ 1
      rw [evalp p hp, ← mul_div_assoc, div_le_iff₀ pos, one_mul]
      obtain ⟨hmem,pp,a,ha⟩ := mem_filter.mp hp
      rcases factor_gap (show 2 ≤ n by omega) (hv.symm.trans ha) with rfl|ha'
      · rw [mul_one] at ha
        exact (h (ha.symm ▸ (show p.Prime ∧ p ∈ Ioc (N^2) (2*N^2) from ⟨pp,hmem⟩))).elim
      · have : 5*p ≤ v := by rw [ha, mul_comm]; exact Nat.mul_le_mul_left _ ha'
        exact_mod_cast this

lemma tail_bound {N K : ℕ} (hN : 2 ≤ N) (loK : N ≤ K) (hiK : K ≤ N^2) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Ico K (N^2), w n ≤ 2*(N : ℝ)^2 / ((n^2+n-1 : ℕ) : ℝ)) :
    ∑ n ∈ Ico K (N^2), w n ≤ 4*(N : ℝ)^2 / K := by
  let g := fun i : ℕ => -(4 * (N : ℝ)^2) / i
  calc
    _ ≤ ∑ n ∈ Ico K (N^2), (g (n+1) - g n) := by
      apply sum_le_sum
      intro n hn
      have lo := (mem_Ico.mp hn).1
      have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have vp : (0:ℝ) < ((n^2+n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n^2+n-1 by omega)
      have ht : (n : ℝ)*(n+1) ≤ 2*((n^2+n-1 : ℕ) : ℝ) := by
        exact_mod_cast (show n*(n+1) ≤ 2*(n^2+n-1) by rw [mul_add, mul_one, ← sq n]; omega)
      refine (hw n hn).trans ?_
      have eq : g (n+1) - g n = 4 * (N : ℝ)^2 / (n*(n+1 : ℝ)) := by
        unfold g
        push_cast
        field_simp
        ring
      rw [eq, div_le_div_iff₀ vp (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (N : ℝ))]
    _ = g (N^2) - g K := sum_Ico_sub g hiK
    _ ≤ _ := by
      have h : g K = -(4 * (N : ℝ)^2 / K) := by unfold g; rw [neg_div]
      have ng : g (N^2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
      linarith

lemma first_moment {N : ℕ} (hN : 2 ≤ N) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Ico N (N^2), w n ≤ 2*(N : ℝ)^2 / ((n^2+n-1 : ℕ) : ℝ)) :
    ∑ n ∈ Ico N (N^2), w n ≤ 4*N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (tail_bound hN le_rfl (by nlinarith) w hw).trans ?_
  exact le_of_eq (by field_simp)

/-- Weighted moments of roots may be summed prime first. -/
lemma swap_moment {N : ℕ} (hN : 2 ≤ N)
    (f : ℕ → ℕ) (hf : ∀ n, f n = n^2+n-1) (j : ℕ) :
    (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^(j+1)) =
    ∑ n ∈ Ico N (N^2),
      (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime ∧ p ∣ f n, (p : ℝ)/f n)^(j+1) := by
  simp_rw [sum_filter (fun n => _ ∣ f n)]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  let P := (Ioc (N^2) (2*N^2)).filter fun p => p.Prime ∧ p ∣ f n
  rw [← sum_filter, filter_filter]
  change (∑ p ∈ P, ((p : ℝ)/f n)^(j+1)) = (∑ p ∈ P, (p : ℝ)/f n)^(j+1)
  rcases P.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have unique (q : ℕ) (hq : q ∈ P) (ne : q ≠ p) : False := by
    obtain ⟨hp',pp,dp⟩ := mem_filter.mp hp
    obtain ⟨hq',pq,dq⟩ := mem_filter.mp hq
    exact ne (unique_large hn hN (hf n) pq pp (mem_Ioc.mp hq').1 (mem_Ioc.mp hp').1 dq dp)
  rw [sum_eq_single_of_mem p hp (fun q h ne => (unique q h ne).elim),
    sum_eq_single_of_mem p hp (fun q h ne => (unique q h ne).elim)]

lemma contraction (U : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → Prop) [DecidablePred a]
    (hw : ∀ n ∈ U, 0 ≤ w n ∧ (if a n then w n = 1 else 5*w n ≤ 1)) (j : ℕ) :
    let C : ℝ := (U.filter a).card
    0 ≤ (∑ n ∈ U, w n^(j+1)) - C ∧
    5*((∑ n ∈ U, w n^(j+2)) - C) ≤ (∑ n ∈ U, w n^(j+1)) - C := by
  dsimp only
  rw [← sum_boole]
  constructor
  · apply sub_nonneg.mpr
    apply sum_le_sum
    intro n hn
    obtain ⟨pos,cond⟩ := hw n hn
    split at cond
    next h => simp [h, cond]
    next h => simp only [if_neg h]; exact pow_nonneg pos _
  · rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    obtain ⟨pos,cond⟩ := hw n hn
    split at cond
    next h => simp [h, cond]
    next h =>
      simp only [if_neg h, sub_zero]
      rw [pow_succ (w n) (j+1)]
      nlinarith only [mul_le_mul_of_nonneg_left cond (pow_nonneg pos (j+1))]

/-- For every block, consecutive moments contract towards the prime count,
with an absolute error at most 4N/5^j at moment order j+1. -/
lemma moments (N : ℕ) (hN : 2 ≤ N) :
    let f := fun n : ℕ => n^2+n-1
    let M := fun j : ℕ => ∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^(j+1)
    let C : ℝ := ((Ico N (N^2)).filter fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)).card
    ∀ j : ℕ, 0 ≤ M j - C ∧ 5*(M (j+1)-C) ≤ M j - C ∧
      5^j * (M j - C) ≤ 4*N := by
  let f := fun n : ℕ => n^2+n-1
  let M := fun j : ℕ => ∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
    ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^(j+1)
  let C : ℝ := ((Ico N (N^2)).filter fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)).card
  let U := Ico N (N^2)
  let a := fun n : ℕ => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)
  let w := fun n : ℕ => ∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime ∧ p ∣ f n, (p : ℝ)/f n
  have hw (n : ℕ) (hn : n ∈ U) :
      0 ≤ w n ∧ w n ≤ 2*(N : ℝ)^2 / f n ∧
      (if a n then w n = 1 else 5*w n ≤ 1) :=
    root_weight hN hn (show f n = n^2+n-1 from rfl)
  have swap (j : ℕ) : M j = ∑ n ∈ U, w n^(j+1) := swap_moment hN f (fun _ => rfl) j
  have step (j : ℕ) : 0 ≤ M j - C ∧ 5*(M (j+1)-C) ≤ M j - C := by
    rw [swap, swap]
    exact contraction U w a (fun n hn => ⟨(hw n hn).1, (hw n hn).2.2⟩) j
  change ∀ j : ℕ, 0 ≤ M j - C ∧ 5*(M (j+1)-C) ≤ M j - C ∧
    5^j * (M j - C) ≤ 4*N
  intro j
  refine ⟨(step j).1, (step j).2, ?_⟩
  induction j with
  | zero =>
    rw [pow_zero, one_mul, swap]
    simp only [zero_add, pow_one]
    have pos : 0 ≤ C := Nat.cast_nonneg _
    exact (sub_le_self _ pos).trans (first_moment hN w (fun n hn => (hw n hn).2.1))
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step j).2 (by positivity)).trans ih

lemma extend_range (N K : ℕ) (hN : 2 ≤ N) (lo : N ≤ K) (hi : K ≤ N^2)
    (hk : 8*N*Real.log N ≤ K) (f : ℕ → ℕ) (hf : ∀ n, f n = n^2+n-1)
    (h : Real.log N * (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N K with p ∣ f n, (p : ℝ)/f n) ≤ 3*N/2) :
    Real.log N * (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N (N^2) with p ∣ f n, (p : ℝ)/f n) ≤ 2*N := by
  let w := fun n : ℕ => ∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime ∧ p ∣ f n, (p : ℝ)/f n
  have swap (L : ℕ) : (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N L with p ∣ f n, (p : ℝ)/f n) = ∑ n ∈ Ico N L, w n := by
    simp_rw [sum_filter (fun n => _ ∣ f n)]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_filter, filter_filter]
  have tail : (∑ n ∈ Ico K (N^2), w n) ≤ 4*(N : ℝ)^2/K := by
    apply tail_bound hN lo hi
    intro n hn
    obtain ⟨l,u⟩ := mem_Ico.mp hn
    have hn' := mem_Ico.mpr (show N ≤ n ∧ n < N^2 from ⟨lo.trans l,u⟩)
    rw [← hf n]
    exact (root_weight hN hn' (hf n)).2.1
  have pos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ln := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have saved : Real.log N * (∑ n ∈ Ico K (N^2), w n) ≤ (N : ℝ)/2 := by
    refine (mul_le_mul_of_nonneg_left tail ln).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ pos]
    nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N)]
  rw [swap] at h
  rw [swap, ← sum_Ico_consecutive w lo hi, mul_add]
  linarith

/-- These are precisely the OEIS terms whose associated prime lies in the block. -/
lemma block_image (N : ℕ) (hN : 2 ≤ N) :
    let D := (Ico N (N^2)).filter fun n => (n^2+n-1).Prime ∧ n^2+n-1 ∈ Ioc (N^2) (2*N^2)
    (↑(D.image fun n => 2*n+1) : Set ℕ) =
      {k : ℕ | ∃ p ∈ Ioc (N^2) (2*N^2), p.Prime ∧ (k : ℤ)^2-5 = 4*p} := by
  ext k
  rw [mem_coe, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨lo,prime,hp⟩ := mem_filter.mp hn
    have := (mem_Ico.mp lo).1
    refine ⟨_,hp,prime,?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · rintro ⟨p,hp,prime,eq⟩
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hp
    have odd : ∃ n : ℕ, 2*n+1 = k := by
      by_cases h : k%2 = 1
      · exact ⟨k/2, by omega⟩
      have e : k = 2*(k/2) := by omega
      rw [e, Nat.cast_mul, Nat.cast_ofNat] at eq
      have : 4*((↑(k/2 : ℕ) : ℤ)^2 - p) = 5 := by linarith
      omega
    obtain ⟨n,rfl⟩ := odd
    push_cast at eq
    have id : (n : ℤ)^2 + n = p+1 := by linarith
    have val : n^2+n = p+1 := by exact_mod_cast id
    have size : 4 ≤ N^2 := by nlinarith
    have left : N ≤ n := by
      by_contra! h
      have := Nat.pow_le_pow_left (show n+1 ≤ N by omega) 2
      nlinarith
    have right : n < N^2 := by
      by_contra! h
      have := Nat.mul_le_mul size h
      nlinarith
    refine ⟨n,mem_filter.mpr ⟨mem_Ico.mpr ⟨left,right⟩,?_⟩,rfl⟩
    rw [show n^2+n-1 = p by omega]
    exact ⟨prime,hp⟩

/-- The integer part of a sufficiently high moment recovers the exact count. -/
lemma recovery (N j : ℕ) (hN : 2 ≤ N) (hj : 4*N < 5^j) :
    let f := fun n : ℕ => n^2+n-1
    let D := (Ico N (N^2)).filter fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)
    ⌊∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^(j+1)⌋₊ =
        (D.image fun n => 2*n+1).card := by
  let f := fun n : ℕ => n^2+n-1
  let M := fun j : ℕ => ∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
    ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^(j+1)
  let C : ℝ := ((Ico N (N^2)).filter fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)).card
  let D := (Ico N (N^2)).filter fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)
  change ⌊M j⌋₊ = (D.image fun n => 2*n+1).card
  rw [card_image_of_injOn (by intro a _ b _; dsimp; omega)]
  have facts : 0 ≤ M j - C ∧ 5*(M (j+1)-C) ≤ M j - C ∧
      5^j * (M j - C) ≤ 4*N := moments N hN j
  have pos : 0 ≤ C := Nat.cast_nonneg _
  have hpos : 0 ≤ M j := by linarith [facts.1]
  apply (Nat.floor_eq_iff hpos).mpr
  change C ≤ M j ∧ M j < C + 1
  refine ⟨sub_nonneg.mp facts.1, ?_⟩
  have margin : 4*(N : ℝ) < 5^j := by exact_mod_cast hj
  by_contra! h
  have high := mul_le_mul_of_nonneg_left (show 1 ≤ M j - C by linarith)
    (show (0 : ℝ) ≤ 5^j by positivity)
  linarith [facts.2.2]

/-- Eventual first moment upper bound. It suffices to reach 8N log N. -/
def H1 : Prop :=
  let f := fun n : ℕ => n^2+n-1
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N → ∃ K : ℕ, N ≤ K ∧ K ≤ N^2 ∧ 8*N*Real.log N ≤ K ∧
    Real.log N * (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N K with p ∣ f n, (p : ℝ)/f n) ≤ 3*N/2

/-- Second moment lower bound along arbitrarily large blocks. -/
def H2 : Prop :=
  let f := fun n : ℕ => n^2+n-1
  ∀ A : ℕ, ∃ N : ℕ, A ≤ N ∧
    (N : ℝ)/2 ≤ Real.log N * (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N (N^2) with p ∣ f n, ((p : ℝ)/f n)^2)

lemma many (h₁ : H1) (h₂ : H2) (B : ℕ) :
    ∃ N : ℕ, B+2 ≤ N ∧
      (N : ℝ)/8 ≤ Real.log N *
        (((Ico N (N^2)).filter fun n => (n^2+n-1).Prime ∧
          n^2+n-1 ∈ Ioc (N^2) (2*N^2)).card : ℝ) := by
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨N,hN,lower⟩ := h₂ (A+B+2)
  obtain ⟨K, lo, hi, hk,hu⟩ := hA N (by omega)
  have upper := extend_range N K (by omega) lo hi hk (fun n => n^2+n-1) (fun _ => rfl) hu
  have ln := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have step := (moments N (by omega) 0).2.1
  simp only [zero_add, pow_one, Nat.reduceAdd] at step
  have ineq := mul_le_mul_of_nonneg_left step ln
  refine ⟨N, by omega, ?_⟩
  linarith only [upper, lower, ineq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088502.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N,hN,hb⟩ := many h₁ h₂ B
  let D := (Ico N (N^2)).filter fun n => (n^2+n-1).Prime ∧
    n^2+n-1 ∈ Ioc (N^2) (2*N^2)
  have hit : D.Nonempty := by
    by_contra! h
    change (N : ℝ)/8 ≤ Real.log N * (D.card : ℝ) at hb
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hb
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    linarith
  obtain ⟨n,hn⟩ := hit
  obtain ⟨hl,hp,_⟩ := mem_filter.mp hn
  have lo := (mem_Ico.mp hl).1
  refine ⟨2*n+1, ⟨n^2+n-1, hp, ?_⟩, by omega⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

end OMA.R_oeis_a088502_R2

