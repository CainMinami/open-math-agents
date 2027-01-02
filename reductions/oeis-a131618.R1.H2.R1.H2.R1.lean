import OMAReductions.R_oeis_a131618_R1_H2_R1

/-!
# Decimal lifting and paired digit counts for A131618

-- Credit: @djinyus
-- Source: https://oeis.org/A131618

In the first 500 * 10^m exponents at most 500 * 9^m survive the
tests at positions 4 through m+3 (from the units digit, indexed by zero).
This part is unconditional. On the surviving exponents we ask for
bounds on the collision count modulo five and the imbalance within
each pair. Neither bound refers to one preferred digit. Together they
force every decimal digit to occupy at least 1/40 of the positions.
-/

namespace OMA.R_oeis_a131618_R1_H2_R1_H2_R1
open Finset

private theorem linear_term (x t : ℕ) :
    ∃ z : ℕ, (1+x)^t = 1+x*t+x^2*z := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+t+x*z,?_⟩
    rw [pow_succ,hz]
    ring

private theorem lift_power (m : ℕ) :
    ∃ z : ℕ, 3^(500*10^m) = 1 + 10^(m+4) * (1+10*z) := by
  induction m with
  | zero => exact ⟨3^500 / 100000,by decide +kernel⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := linear_term (10^(m+4)*(1+10*z)) 10
    refine ⟨z+10^(m+2)*(1+10*z)^2*w,?_⟩
    rw [pow_succ 10 m, ← mul_assoc, pow_mul _ _ 10, hz, hw]
    ring

private theorem lift_many (m k t : ℕ) :
    ∃ z : ℕ, 3^(k+500*10^m*t) =
      3^k + 10^(m+4)*(3^k*t+10*z) := by
  obtain ⟨v,hv⟩ := lift_power m
  obtain ⟨w,hw⟩ := linear_term (10^(m+4)*(1+10*v)) t
  refine ⟨3^k*(v*t+10^(m+3)*(1+10*v)^2*w),?_⟩
  rw [pow_add, pow_mul _ _ t, hv, hw]
  ring

private theorem digit_step (m k t : ℕ) :
    3^(k+500*10^m*t) / 10^(m+4) % 10 =
      (3^k / 10^(m+4) + 3^k*t) % 10 := by
  obtain ⟨z,hz⟩ := lift_many m k t
  rw [hz, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc, Nat.add_mul_mod_self_left]

private theorem lower_digit {j m : ℕ} (hj : j < m) (k t : ℕ) :
    3^(k+500*10^m*t) / 10^(j+4) % 10 = 3^k / 10^(j+4) % 10 := by
  obtain ⟨z,hz⟩ := lift_many m k t
  have e : 10^(m+4) = 10^(j+4)*(10*10^(m-j-1)) := by
    rw [← pow_succ', ← pow_add, show j+4+(m-j-1+1) = m+4 by omega]
  rw [hz,e,mul_assoc, Nat.add_mul_div_left _ _ (by positivity),mul_assoc,
    Nat.add_mul_mod_self_left]

private theorem hit (m k : ℕ) :
    ∃ t ∈ range 10, 3^(k+500*10^m*t) / 10^(m+4) % 10 = 4 := by
  let a := 3^k / 10^(m+4)
  have inv : 3^k * 27^k % 10 = 1 := by
    rw [← mul_pow]
    simpa [Nat.ModEq] using (show 3*27 ≡ 1 [MOD 10] by decide).pow k
  let u := 14-a%10
  refine ⟨27^k*u%10,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [digit_step]
  change (a+3^k*(27^k*u%10))%10=4
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc,
    Nat.mul_mod, inv, one_mul]
  unfold u
  omega

/-- The suffix sieve has a power-saving bound, without any assumptions. -/
theorem survivors (m : ℕ) :
    ((range (500*10^m)).filter fun k =>
      ∀ j : Fin m, 3^k / 10^(j.val+4) % 10 ≠ 4).card ≤ 500*9^m := by
  induction m with
  | zero => exact (card_filter_le _ _).trans (by simp)
  | succ m ih =>
    let P := 500*10^m
    let T := (range P).filter fun k =>
      ∀ j : Fin m, 3^k / 10^(j.val+4) % 10 ≠ 4
    let F (k : ℕ) := (range 10).filter fun t =>
      3^(k+P*t) / 10^(m+4) % 10 ≠ 4
    let C (k : ℕ) := (F k).image fun t => k+P*t
    have cap (k : ℕ) : (C k).card ≤ 9 := by
      obtain ⟨t,ht,eq⟩ := hit m k
      have sub : F k ⊆ (range 10).erase t := by
        intro u hu
        obtain ⟨hU,h⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨fun e => h (e.symm ▸ eq),hU⟩
      exact card_image_le.trans ((card_le_card sub).trans
        (by rw [card_erase_of_mem ht,card_range]))
    have hP : 0 < P := by unfold P; positivity
    have prev : T.card ≤ 500*9^m := ih
    refine le_trans (card_le_card ?_) (le_trans (card_biUnion_le (s := T) (t := C)) ?_)
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      have e : x%P + P*(x/P) = x := Nat.mod_add_div x P
      have ht : x/P < 10 := by
        apply (Nat.div_lt_iff_lt_mul hP).mpr
        have := mem_range.mp hx
        rw [pow_succ,← mul_assoc] at this
        rw [Nat.mul_comm 10 P]
        exact this
      apply mem_biUnion.mpr
      refine ⟨x%P,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP),?_⟩,
        mem_image.mpr ⟨x/P,mem_filter.mpr ⟨mem_range.mpr ht,?_⟩,e⟩⟩
      · intro j
        rw [← lower_digit j.isLt (x%P) (x/P)]
        change 3^(x%P+P*(x/P)) / 10^(j.val+4) % 10 ≠ 4
        rw [e]
        exact h j.castSucc
      · rw [e]
        exact h (Fin.last m)
    · calc
        _ ≤ ∑ _k ∈ T, 9 := sum_le_sum (fun k _ => cap k)
        _ = T.card * 9 := by simp
        _ ≤ 500*9^m*9 := Nat.mul_le_mul_right _ prev
        _ = _ := by rw [pow_succ, mul_assoc]

private theorem at_place {x j : ℕ} (h : x / 10^j % 10 = 4) :
    4 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    simp only [pow_zero,Nat.div_one] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons_of_mem _ (ih h)

/-- Unconditional upper bound on the number of exponents missing four. -/
theorem missing_count (m : ℕ) :
    ((range (500*10^m)).filter fun k => 4 ∉ Nat.digits 10 (3^k)).card ≤ 500*9^m := by
  refine le_trans (card_le_card ?_) (survivors m)
  intro k hk
  obtain ⟨le,miss⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨le,fun _ e => miss (at_place e)⟩

private theorem paired (c : ℕ → ℕ) :
    (∑ i ∈ range 5, (c i + c (5+i))^2) +
      (∑ i ∈ range 5, (Nat.dist (c i) (c (5+i)))^2) =
      2 * ∑ i ∈ range 10, (c i)^2 := by
  rw [show 10 = 5+5 by rfl, sum_range_add, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold Nat.dist
  rcases le_total (c i) (c (5+i)) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    generalize c i = a, c (5+i) = b at *
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    generalize c i = a, c (5+i) = b at *
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

/-- Both estimates together bound the frequency of every individual digit. -/
theorem frequency (c : ℕ → ℕ) (L : ℕ) (total : ∑ i ∈ range 10, c i = L)
    (hA : 200 * (∑ i ∈ range 5, (c i+c (5+i))^2) ≤ 41 * L^2)
    (hB : 200 * (∑ i ∈ range 5, (Nat.dist (c i) (c (5+i)))^2) ≤ L^2)
    (d : ℕ) (hd : d < 10) : L ≤ 40 * c d := by
  have cap : 200 * (∑ i ∈ range 10, (c i)^2) ≤ 21 * L^2 := by
    have := paired c
    omega
  let T := (range 10).erase d
  have mem := mem_range.mpr hd
  have card : T.card = 9 := by unfold T; rw [card_erase_of_mem mem,card_range]
  have sum : (∑ i ∈ T, c i) + c d = L := (sum_erase_add _ c mem).trans total
  have cauchy : (∑ i ∈ T, c i)^2 ≤ 9 * ∑ i ∈ T, (c i)^2 := by
    simpa only [card,Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s := T) (f := c))
  have sub : (∑ i ∈ T, (c i)^2) ≤ ∑ i ∈ range 10, (c i)^2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega)
  have tail : 200 * (∑ i ∈ T, c i)^2 ≤ 189 * L^2 := by omega
  by_contra! h
  have large : 39*L < 40 * ∑ i ∈ T, c i := by omega
  have strict := Nat.pow_lt_pow_left large (by decide : (2:ℕ) ≠ 0)
  nlinarith only [strict,tail,Nat.zero_le (L^2)]

/-- Collisions after grouping the digits by residue modulo five. -/
def H1 : Prop :=
  ∀ m k : ℕ, 50002 ≤ k → k < 500*10^m →
    (∀ j : Fin m, 3^k / 10^(j.val+4) % 10 ≠ 4) →
    let D := Nat.digits 10 (3^k)
    200 * (∑ i ∈ range 5, (D.count i + D.count (5+i))^2) ≤ 41 * D.length^2

/-- Aggregate squared imbalance between the two digits in each residue. -/
def H2 : Prop :=
  ∀ m k : ℕ, 50002 ≤ k → k < 500*10^m →
    (∀ j : Fin m, 3^k / 10^(j.val+4) % 10 ≠ 4) →
    let D := Nat.digits 10 (3^k)
    200 * (∑ i ∈ range 5, (Nat.dist (D.count i) (D.count (5+i)))^2) ≤ D.length^2

theorem main : H1 → H2 → OMA.R_oeis_a131618_R1_H2_R1.H2 := by
  intro hA hB k h₁ h₂
  let m := Nat.log 10 (k/500) + 1
  have bound : k < 500*10^m := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 500)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 10) _)
  let D := Nat.digits 10 (3^k)
  by_contra miss
  have live : ∀ j : Fin m, 3^k / 10^(j.val+4) % 10 ≠ 4 :=
    fun _ eq => miss (at_place eq)
  have total : ∑ i ∈ range 10, D.count i = D.length := by
    have inRange : ∀ x ∈ (D : Multiset ℕ), x ∈ range 10 := by
      intro x hx
      exact mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 10)
        (show x ∈ D from Multiset.mem_coe.mp hx))
    simpa using Multiset.sum_count_eq_card inRange
  have hf := frequency (fun i => D.count i) D.length total
    (hA m k (by omega) bound live) (hB m k (by omega) bound live) 4 (by decide)
  have nz : 0 < D.length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by positivity))
  have hz : D.count 4 = 0 := List.count_eq_zero_of_not_mem miss
  omega

end OMA.R_oeis_a131618_R1_H2_R1_H2_R1
