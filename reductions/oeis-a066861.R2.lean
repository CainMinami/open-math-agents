import OMAStatements.S_oeis_a066861

-- Credit: @djinyus
-- Source: https://oeis.org/A066861

/-
Recover the quantile from triangular weights on a finite window of clocks.
For X = n log n, the ramp sum at tX is predicted to be t² n X / 2.
Taking two secants about t = 1 bounds the count on either side of X.
This avoids any assumption about the number of hits on a given orbit.

Clock k can only be hit by starts at most k 2^(k-1). We discard all
clocks for which this bound is at most sqrt n. Only the contribution
from much later clocks needs an additional tail estimate.
-/

namespace OMA.R_oeis_a066861_R2

open OMA.S_oeis_a066861 Filter Finset
open scoped Classical

/-- A smoothed estimate involving finitely many iterates only. Count a
start once even if it matches several clocks in the window. -/
def H1 : Prop :=
  ∀ t ε : ℝ, 0 < t → t ≤ 2 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    let X := (n : ℝ) * Real.log n
    let C := (Icc 1 ⌊2*X⌋₊).filter (fun m =>
      ∃ k ∈ Icc 1 ((1 + Nat.log 2 n)^2), n < (k*2^(k-1))^2 ∧ f^[k-1] m = k)
    |(∑ m ∈ C, max 0 (t*X - (m : ℝ))) - t^2/2*n*X| ≤ ε*n*X

/-- A sparsity estimate only up to the central cutoff. No bound on a
trajectory after its last hit is required. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let X := (n : ℝ) * Real.log n
    let L := (Icc 1 ⌊X⌋₊).filter (fun m =>
      ∃ k : ℕ, (1 + Nat.log 2 n)^2 < k ∧ f^[k-1] m = k)
    (L.card : ℝ) ≤ ε*n

theorem halving (r k : ℕ) : f^[r] (k*2^r) = k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc]
    simpa [f] using ih

theorem infinite_hits : (Set.ofPred T).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have h : b < (b+1)*2^b := by
    exact lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨_,⟨by omega,b+1,by omega,halving b (b+1)⟩,h⟩

theorem early_bound (m r : ℕ) : m ≤ f^[r] m * 2^r := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have h : m ≤ f m * 2 := by unfold f; split <;> omega
    rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc]
    exact h.trans (Nat.mul_le_mul_right _ (ih _))

theorem small_sqrt (d : ℝ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (n.sqrt : ℝ) ≤ d*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/d^2))]
    with n hn
  have h1 := (div_le_iff₀ (by positivity : 0 < d^2)).mp hn
  have h2 : (n.sqrt : ℝ)*n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
  nlinarith [show 0 ≤ d*(n : ℝ) by positivity]

/-- The two one-sided counts sandwiched by a secant. -/
theorem secant (C : Finset ℕ) (u v : ℝ) (h : u ≤ v) :
    ((C.filter fun m : ℕ => (m : ℝ) ≤ u).card : ℝ)*(v-u) ≤
      (∑ m ∈ C, max 0 (v - (m : ℝ))) - (∑ m ∈ C, max 0 (u - (m : ℝ))) ∧
    (∑ m ∈ C, max 0 (v - (m : ℝ))) - (∑ m ∈ C, max 0 (u - (m : ℝ))) ≤
      ((C.filter fun m : ℕ => (m : ℝ) ≤ v).card : ℝ)*(v-u) := by
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const,
    sum_filter, sum_filter]
  constructor <;> apply sum_le_sum <;> intro m hm <;> split_ifs <;>
    simp only [max_def] <;> split_ifs <;> linarith

theorem lower_rank (n : ℕ) (hn : 1 ≤ n) (X u : ℝ) (hu : u ≤ X) (ha : (a n : ℝ) ≤ u)
    (C L : Finset ℕ)
    (hc : ∀ m k : ℕ, 1 ≤ m → (m : ℝ) ≤ 2*X → 1 ≤ k → k ≤ (1+Nat.log 2 n)^2 →
      n < (k*2^(k-1))^2 → f^[k-1] m = k → m ∈ C)
    (hl : ∀ m k : ℕ, 1 ≤ m → (m : ℝ) ≤ X → (1+Nat.log 2 n)^2 < k →
      f^[k-1] m = k → m ∈ L) :
    n ≤ (C.filter fun m : ℕ => (m : ℝ) ≤ u).card + n.sqrt + L.card := by
  let B := C.filter fun m : ℕ => (m : ℝ) ≤ u
  have he : ((range (a n + 1)).filter T).card = n := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ]
    unfold a
    rw [if_pos (Nat.nth_mem_of_infinite infinite_hits _), Nat.count_nth_of_infinite infinite_hits]
    omega
  have hsub : (range (a n + 1)).filter T ⊆ B ∪ Icc 1 n.sqrt ∪ L := by
    intro m hm
    obtain ⟨hm',hp,k,hk,hf⟩ := mem_filter.mp hm
    have hu' : (m : ℝ) ≤ u :=
      le_trans (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm')) ha
    by_cases hlate : (1+Nat.log 2 n)^2 < k
    · exact mem_union.mpr (.inr (hl m k hp (hu'.trans hu) hlate hf))
    refine mem_union.mpr (.inl (mem_union.mpr ?_))
    by_cases hearly : n < (k*2^(k-1))^2
    · have h2 : (m : ℝ) ≤ 2*X := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact .inl (mem_filter.mpr ⟨hc m k hp h2 hk (le_of_not_gt hlate) hearly hf,hu'⟩)
    · have he' := early_bound m (k-1)
      rw [hf] at he'
      have hs := (Nat.pow_le_pow_left he' 2).trans (le_of_not_gt hearly)
      exact .inr (mem_Icc.mpr ⟨hp,Nat.le_sqrt.mpr (by simpa [sq] using hs)⟩)
  have hc' := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [he,Nat.card_Icc] at hc'
  simpa [B] using hc'

theorem upper_rank (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (ha : v < (a n : ℝ))
    (C : Finset ℕ) (hc : ∀ m ∈ C, T m) :
    (C.filter fun m : ℕ => (m : ℝ) ≤ v).card ≤ n := by
  have h : C.filter (fun m : ℕ => (m : ℝ) ≤ v) ⊆ (range (a n)).filter T := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast h2.trans_lt ha), hc m h1⟩
  have hb := card_le_card h
  rw [← Nat.count_eq_card_filter_range, a, Nat.count_nth_of_infinite infinite_hits] at hb
  omega

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066861.main := by
  intro smooth tail
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  let d := min ε (1/2)
  have hd : 0 < d := lt_min hε (by norm_num)
  have hd1 : d ≤ 1/2 := min_le_right _ _
  have he : 0 < d^2/16 := by positivity
  filter_upwards [eventually_ge_atTop 2, small_sqrt (d/8) (by positivity),
    tail (d/8) (by positivity), smooth 1 (d^2/16) (by norm_num) (by norm_num) he,
    smooth (1-d) (d^2/16) (by linarith) (by linarith) he,
    smooth (1+d) (d^2/16) (by linarith) (by linarith) he] with n hn hs hl h0 hm hp
  let X := (n : ℝ) * Real.log n
  let C := (Icc 1 ⌊2*X⌋₊).filter (fun m =>
    ∃ k ∈ Icc 1 ((1 + Nat.log 2 n)^2), n < (k*2^(k-1))^2 ∧ f^[k-1] m = k)
  let L := (Icc 1 ⌊X⌋₊).filter (fun m =>
    ∃ k : ℕ, (1 + Nat.log 2 n)^2 < k ∧ f^[k-1] m = k)
  let F := fun t : ℝ => ∑ m ∈ C, max 0 (t - (m : ℝ))
  have hnr : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hx : 0 < X := mul_pos (by linarith) (Real.log_pos hnr)
  have hpos : 0 < d^2*(n : ℝ)*X := by positivity
  change (L.card : ℝ) ≤ d/8*n at hl
  change |F (1*X) - (1:ℝ)^2/2*n*X| ≤ d^2/16*n*X at h0
  change |F ((1-d)*X) - (1-d)^2/2*n*X| ≤ d^2/16*n*X at hm
  change |F ((1+d)*X) - (1+d)^2/2*n*X| ≤ d^2/16*n*X at hp
  rw [one_mul] at h0
  have h0' := (abs_le.mp h0).2
  have hm' := (abs_le.mp hm).1
  have hp' := (abs_le.mp hp).1
  have hdx : 0 < d*X := by positivity
  have hlo : (1-d)*X ≤ (a n : ℝ) := by
    by_contra! h
    have hu : (1-d)*X ≤ X := by linarith
    have hr := lower_rank n (by omega) X _ hu h.le C L
      (fun m k h1 h2 h3 h4 h5 h6 => mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h1,Nat.le_floor h2⟩,k,mem_Icc.mpr ⟨h3,h4⟩,h5,h6⟩)
      (fun m k h1 h2 h3 h4 => mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h1,Nat.le_floor h2⟩,k,h3,h4⟩)
    let B := C.filter fun m : ℕ => (m : ℝ) ≤ (1-d)*X
    have hr' : (n : ℝ) ≤ B.card + (n.sqrt : ℝ) + L.card := by exact_mod_cast hr
    have hB : (n : ℝ) - d/4*n ≤ B.card := by linarith only [hr',hs,hl]
    have hsec : (B.card : ℝ)*(X-(1-d)*X) ≤ F X - F ((1-d)*X) := (secant C _ _ hu).1
    linarith only [mul_le_mul_of_nonneg_right hB hdx.le,hsec,h0',hm',hpos]
  have hhi : (a n : ℝ) ≤ (1+d)*X := by
    by_contra! h
    have hv : X ≤ (1+d)*X := by linarith
    have ht : ∀ m ∈ C, T m := by
      intro m hmem
      obtain ⟨h1,k,h2,_,h3⟩ := mem_filter.mp hmem
      exact ⟨(mem_Icc.mp h1).1,k,(mem_Icc.mp h2).1,h3⟩
    let B := C.filter fun m : ℕ => (m : ℝ) ≤ (1+d)*X
    have hB : (B.card : ℝ) ≤ n := by exact_mod_cast upper_rank n (by omega) _ h C ht
    have hsec : F ((1+d)*X) - F X ≤ (B.card : ℝ)*((1+d)*X-X) := (secant C _ _ hv).2
    linarith only [mul_le_mul_of_nonneg_right hB hdx.le,hsec,h0',hp',hpos]
  change ‖(a n : ℝ) - X‖ ≤ ε * ‖X‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx, abs_le]
  have hh := mul_le_mul_of_nonneg_right (show d ≤ ε from min_le_left _ _) hx.le
  constructor <;> linarith

end OMA.R_oeis_a066861_R2
