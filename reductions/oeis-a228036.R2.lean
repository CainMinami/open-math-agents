import OMAStatements.S_oeis_a228036

/-!
# Two finite-set estimates for the primitive antiharmonic limits

-- Credit: @djinyus
-- Source: https://oeis.org/A228036 and https://oeis.org/A228023

At price 6t² a set of at least t terms costing at most 2t³ earns
at least 4t³ in total slack. Conversely the maximum possible slack
is just the sum of positive parts over all primitives below 6t².
Neither estimate below needs the increasing enumeration.

To force the kth term, compare witnesses at t = (1 ± d)k with the
universal bound at k. If the kth term is too small, adjoin the first
k terms to the cheap witness. If too large, discard all nonpositive
contributions. In either case the resulting cardinality has the right
sign for a contradiction with the strict cubic gap.
-/

namespace OMA.R_oeis_a228036_R2
open OMA.S_oeis_a228036
open Filter Finset Topology
open scoped Classical

/-- Upper bound on the cost of constructing a large primitive set. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∃ T : Finset ℕ,
    (∀ m ∈ T, Prim m) ∧ t ≤ T.card ∧ (∑ m ∈ T, (m : ℝ)) ≤ (2+ε)*t^3

/-- Uniform upper bound on the excess of the price over the cost. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ T : Finset ℕ,
    (∀ m ∈ T, Prim m) → (∑ m ∈ T, (6*t^2 - m : ℝ)) ≤ (4+ε)*t^3

theorem many (h : H1) : (Set.ofPred Prim).Infinite := by
  intro hf
  obtain ⟨t,⟨T,ok,big,_⟩,ht⟩ :=
    ((h 1 one_pos).and (eventually_gt_atTop (hf.toFinset.card : ℝ))).exists
  have sub : T ⊆ hf.toFinset := fun m hm => hf.mem_toFinset.mpr (ok m hm)
  exact ht.not_ge (big.trans (by exact_mod_cast card_le_card sub))

theorem gap {k d c : ℝ} (hk : 0 < k) (hd : 0 < d) (lo : 3/4 ≤ c)
    (hi : c ≤ 5/4) (eq : (c-1)^2 = d^2) :
    (4+d^2)*k^3 < (4-d^2)*(c*k)^3 + k*(6*k^2 - 6*(c*k)^2) := by
  have h3 : c^3 ≤ (5/4 : ℝ)^3 := pow_le_pow_left₀ (by linarith) hi 3
  have pos : 0 < 2*(2*c+1) - (1+c^3) := by linarith
  have hgap : 0 < 2*(2*c+1)*(c-1)^2 - (1+c^3)*d^2 := by
    rw [eq,← sub_mul]
    exact mul_pos pos (by positivity)
  linarith only [mul_pos hgap (pow_pos hk 3)]

private theorem earn {t d : ℝ} {T : Finset ℕ} (size : t ≤ T.card)
    (cost : (∑ m ∈ T, (m : ℝ)) ≤ (2+d^2)*t^3) :
    (4-d^2)*t^3 ≤ ∑ m ∈ T, (6*t^2 - m : ℝ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [cost,mul_le_mul_of_nonneg_right size (show 0 ≤ 6*t^2 by positivity)]

private theorem price_change (t k : ℝ) (T : Finset ℕ) :
    (∑ m ∈ T, (6*k^2 - m : ℝ)) =
    (∑ m ∈ T, (6*t^2 - m : ℝ)) + (T.card : ℝ)*(6*k^2 - 6*t^2) := by
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem bracket (cheap : H1) (bound : H2) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/4) :
    ∀ᶠ k : ℕ in atTop,
      6*(1-d)^2 < (A228023 k : ℝ) / k^2 ∧ (A228023 k : ℝ) / k^2 < 6*(1+d)^2 := by
  have inf := many cheap
  have ca : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pos : 0 < d^2 := by positivity
  have low := (ca.const_mul_atTop (show 0 < 1-d by linarith)).eventually (cheap _ pos)
  have high := (ca.const_mul_atTop (show 0 < 1+d by linarith)).eventually (cheap _ pos)
  filter_upwards [low,high,ca.eventually (bound _ pos),eventually_gt_atTop 0]
    with k hlow hhigh upper hk
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have k2 : 0 < (k : ℝ)^2 := by positivity
  constructor
  · rw [lt_div_iff₀ k2,mul_assoc,← mul_pow]
    by_contra! hsmall
    let t := (1-d)*(k : ℝ)
    obtain ⟨T,ok,size,cost⟩ := hlow
    let S := (range k).image (Nat.nth Prim)
    have hS : ∀ m ∈ S, Prim m ∧ m ≤ A228023 k := by
      intro m hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have := mem_range.mp hi
      exact ⟨Nat.nth_mem_of_infinite inf _,Nat.nth_monotone inf (by omega : i ≤ k-1)⟩
    have sc : S.card = k :=
      (card_image_of_injective _ (Nat.nth_injective inf)).trans (card_range k)
    have inc : (4-d^2)*t^3 ≤ ∑ m ∈ T ∪ S, (6*t^2 - m : ℝ) := by
      refine (earn size cost).trans (sum_le_sum_of_subset_of_nonneg subset_union_left ?_)
      intro m hm hn
      have le := (hS m ((mem_union.mp hm).resolve_left hn)).2
      exact sub_nonneg.mpr (le_trans (by exact_mod_cast le) hsmall)
    have maxcost := upper (T ∪ S) (by
      intro m hm
      exact (mem_union.mp hm).elim (ok m) (fun h => (hS m h).1))
    have cnt : (k : ℝ) ≤ (T ∪ S).card := by
      exact_mod_cast (show k ≤ (T ∪ S).card from sc ▸ card_le_card subset_union_right)
    have sign : 0 ≤ 6*(k : ℝ)^2 - 6*t^2 := by
      have u : t ≤ (k : ℝ) := by unfold t; nlinarith
      have v : 0 ≤ t := mul_nonneg (by linarith) kpos.le
      nlinarith
    rw [price_change t] at maxcost
    exact (gap (c := 1-d) kpos hd (by linarith) (by linarith) (by ring)).not_ge
      ((add_le_add inc (mul_le_mul_of_nonneg_right cnt sign)).trans maxcost)
  · rw [div_lt_iff₀ k2,mul_assoc,← mul_pow]
    by_contra! hlarge
    let t := (1+d)*(k : ℝ)
    obtain ⟨T,ok,size,cost⟩ := hhigh
    let S := T.filter fun m => m < A228023 k
    have inc : (4-d^2)*t^3 ≤ ∑ m ∈ S, (6*t^2 - m : ℝ) := by
      have he := sum_filter_add_sum_filter_not T (fun m => m < A228023 k)
        (fun m => (6*t^2 - m : ℝ))
      have neg : (∑ m ∈ T.filter (fun m => ¬ m < A228023 k), (6*t^2 - m : ℝ)) ≤ 0 := by
        apply sum_nonpos
        intro m hm
        have le := le_of_not_gt (mem_filter.mp hm).2
        exact sub_nonpos.mpr (hlarge.trans (by exact_mod_cast le))
      exact (earn size cost).trans (he ▸ add_le_of_nonpos_right neg)
    have maxcost := upper S (fun m hm => ok m (mem_filter.mp hm).1)
    have cnt : (S.card : ℝ) ≤ k := by
      have sub : S ⊆ (range (A228023 k)).filter Prim := by
        intro m hm
        obtain ⟨ht,hlt⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_range.mpr hlt,ok m ht⟩
      have hc := card_le_card sub
      rw [← Nat.count_eq_card_filter_range,A228023,Nat.count_nth_of_infinite inf] at hc
      exact_mod_cast (show S.card ≤ k by omega)
    have sign : 6*(k : ℝ)^2 - 6*t^2 ≤ 0 := by
      have u : (k : ℝ) ≤ t := by unfold t; nlinarith
      nlinarith
    rw [price_change t] at maxcost
    exact (gap (c := 1+d) kpos hd (by linarith) (by linarith) (by ring)).not_ge
      ((add_le_add inc (mul_le_mul_of_nonpos_right cnt sign)).trans maxcost)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228036.main := by
  intro cheap bound
  have full : Tendsto (fun k : ℕ => (A228023 k : ℝ) / (k : ℝ)^2) atTop (𝓝 6) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let d := min (ε/20) (1/4)
    have hd : 0 < d := lt_min (by positivity) (by norm_num)
    have hu : d ≤ 1/4 := min_le_right _ _
    have hl : d ≤ ε/20 := min_le_left _ _
    filter_upwards [bracket cheap bound hd hu] with k hk
    rw [Real.dist_eq,abs_lt]
    constructor <;> nlinarith [hk.1,hk.2]
  refine ⟨?_,full⟩
  have grows : Tendsto (fun n : ℕ => (10 : ℕ)^n) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_pow_self (n := n) (by decide : 1 < 10)).le) tendsto_id
  apply (full.comp grows).congr
  intro n
  simp only [Function.comp_apply,a,Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul,mul_comm n 2,pow_mul]
  norm_num

end OMA.R_oeis_a228036_R2
