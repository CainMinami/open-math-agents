import OMAReductions.R_opg_strange_series_R2

-- Credit: @djinyus
-- Source: https://www.openproblemgarden.org/op/strange_series
-- A sixth-power error bound for arbitrary nonrepeating prefixes.

namespace OMA.R_opg_strange_series_R2_H2_R2

open OMA.S_opg_strange_series Finset Function

/-- Distortion from the odd steps before a repeated value. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 27 ≤ f^[i] n) →
    Set.InjOn (fun i : ℕ => f^[i] n) (Set.Iio k) →
    let r := ((range k).filter (fun i => (f^[i] n) % 2 = 1)).card
    3^r * n ≤ 2^(k-r) * f^[k] n ∧
      25 * (2^(k-r) * f^[k] n)^6 ≤ (25 + 2*r) * (3^r * n)^6

/-- A single parity imbalance anywhere on an injective orbit suffices.
There is no uniform bound on the prefix length. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 32 = 27 ∨ n % 32 = 31) →
    Injective (fun i : ℕ => f^[i] n) →
    ∃ k : ℕ,
      let r := ((range k).filter (fun i => (f^[i] n) % 2 = 1)).card
      (25 + 2*r) * (3^r)^6 < 25 * (2^(k-r))^6

/-- Exclude simple cycles in the indicated narrow range of multipliers. -/
def H3 : Prop :=
  ∀ a : ℕ, 27 ≤ a →
    let k := minimalPeriod f a
    let r := ((range k).filter (fun i => (f^[i] a) % 2 = 1)).card
    0 < k → 3^r < 2^(k-r) → 25 * (2^(k-r))^6 ≤ (25 + 2*r) * (3^r)^6 → False

theorem single_step (x : ℕ) (hx : 2 ≤ x) :
    (3*x+1)^6 * (x-2) ≤ (3*x)^6 * x := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  ring_nf
  omega

theorem spaced (S : Finset ℕ) (b : ℕ) (h : ∀ x ∈ S, b+2 ≤ x ∧ x % 2 = 1) :
    b * (∏ x ∈ S, x) ≤ (b + 2*S.card) * (∏ x ∈ S, (x-2)) := by
  induction S using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert x S low ih =>
    obtain ⟨hx, odd⟩ := h x (mem_insert_self _ _)
    have fresh : x ∉ S := fun he => (low x he).false
    have tail := ih (b+2) (fun y hy => by
      obtain ⟨_, ho⟩ := h y (mem_insert_of_mem hy)
      have := low y hy
      exact ⟨by omega, ho⟩)
    have localBound : b*x ≤ (x-2)*(b+2) := by
      nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ x)]
    rw [prod_insert fresh, prod_insert fresh, card_insert_of_notMem fresh]
    calc
      _ = b*x * (∏ y ∈ S, y) := by ring
      _ ≤ (x-2)*(b+2) * (∏ y ∈ S, y) := Nat.mul_le_mul_right _ localBound
      _ = (x-2) * ((b+2) * (∏ y ∈ S, y)) := by ring
      _ ≤ (x-2) * ((b+2+2*S.card) * (∏ y ∈ S, (y-2))) := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

theorem weighted (n k : ℕ) (h : ∀ i < k, 27 ≤ f^[i] n) :
    let I := (range k).filter (fun i => (f^[i] n) % 2 = 1)
    3^I.card * n ≤ 2^(k-I.card) * f^[k] n ∧
      (2^(k-I.card) * f^[k] n)^6 * (∏ i ∈ I, (f^[i] n - 2)) ≤
        (3^I.card * n)^6 * (∏ i ∈ I, f^[i] n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let I := (range k).filter (fun i => (f^[i] n) % 2 = 1)
    let x := f^[k] n
    have hx : 27 ≤ x := h k (by omega)
    have hI : I.card ≤ k := (card_filter_le _ _).trans_eq (card_range _)
    have fresh : k ∉ I := by simp [I]
    obtain ⟨lo, up⟩ := ih (fun i hi => h i (by omega))
    change 3^I.card * n ≤ 2^(k-I.card)*x at lo
    change (2^(k-I.card)*x)^6 * (∏ i ∈ I, (f^[i] n - 2)) ≤
      (3^I.card*n)^6 * (∏ i ∈ I, f^[i] n) at up
    rw [range_add_one, filter_insert, iterate_succ_apply']
    by_cases odd : x % 2 = 1
    · have step : f x = 3*x+1 := by simp [f, odd, show x ≠ 1 by omega]
      rw [if_pos (show (f^[k] n) % 2 = 1 from odd), show f (f^[k] n) = 3*x+1 from step]
      dsimp only
      rw [card_insert_of_notMem fresh, Nat.succ_sub_succ_eq_sub, pow_succ,
        prod_insert fresh, prod_insert fresh]
      constructor
      · change 3^I.card*3*n ≤ 2^(k-I.card)*(3*x+1)
        calc
          _ = 3 * (3^I.card * n) := by ring
          _ ≤ 3 * (2^(k-I.card)*x) := Nat.mul_le_mul_left 3 lo
          _ = 2^(k-I.card) * (3*x) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
      · let P := ∏ i ∈ I, (f^[i] n - 2)
        let Q := ∏ i ∈ I, f^[i] n
        let t := 2^(k-I.card)
        change (t*(3*x+1))^6 * ((x-2)*P) ≤ (3^I.card*3*n)^6 * (x*Q)
        calc
          _ = (3*x+1)^6*(x-2) * (t^6*P) := by ring
          _ ≤ (3*x)^6*x * (t^6*P) := Nat.mul_le_mul_right _ (single_step x (by omega))
          _ = 3^6*x * ((t*x)^6*P) := by ring
          _ ≤ 3^6*x * ((3^I.card*n)^6*Q) := Nat.mul_le_mul_left _ up
          _ = _ := by ring
    · have step : 2 * f x = x := by
        rw [f, if_neg (by omega), if_neg odd]
        omega
      rw [if_neg (show ¬ (f^[k] n) % 2 = 1 from odd)]
      dsimp only
      have e : 2 ^ (k+1-I.card) * f (f^[k] n) = 2^(k-I.card) * x := by
        rw [show k+1-I.card = k-I.card+1 by omega, pow_succ, mul_assoc]
        exact congrArg (2^(k-I.card) * ·) step
      rw [e]
      exact ⟨lo, up⟩

theorem distortion : H1 := by
  intro n k h inj
  let g := fun i : ℕ => f^[i] n
  let I := (range k).filter (fun i => (f^[i] n) % 2 = 1)
  have ig : Set.InjOn g ↑I := inj.mono (by intro i hi; exact mem_range.mp (mem_filter.mp hi).1)
  have interval := spaced (I.image g) 25 (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨h i (mem_range.mp (mem_filter.mp hi).1), (mem_filter.mp hi).2⟩)
  rw [card_image_iff.mpr ig, prod_image ig, prod_image ig] at interval
  let P := ∏ i ∈ I, (g i - 2)
  let Q := ∏ i ∈ I, g i
  have pos : 0 < P := Finset.prod_pos fun i hi => by
    have := h i (mem_range.mp (mem_filter.mp hi).1)
    unfold g
    omega
  obtain ⟨lo, up⟩ := weighted n k h
  refine ⟨lo, ?_⟩
  let A := (2^(k-I.card) * g k)^6
  let B := (3^I.card * n)^6
  change 25 * A ≤ (25+2*I.card) * B
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 25 * (A * P) := by ring
    _ ≤ 25 * (B * Q) := Nat.mul_le_mul_left 25 up
    _ = (25 * Q) * B := by ring
    _ ≤ ((25 + 2*I.card) * P) * B := Nat.mul_le_mul_right _ interval
    _ = _ := by ring

theorem strict_ratio {r e : ℕ} (he : 0 < r + e) (h : 3^r ≤ 2^e) : 3^r < 2^e := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · rw [hr, pow_zero]
    exact one_lt_pow₀ (by decide) (by omega)
  apply lt_of_le_of_ne h
  intro eq
  have hd : 3 ∣ 2^e := eq ▸ dvd_pow_self 3 hr.ne'
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

theorem main : H1 → H2 → H3 → OMA.R_opg_strange_series_R2.H2 := by
  intro bound escape cycles n hn residue
  by_contra! stays
  have high (i : ℕ) : 27 ≤ f^[i] n := by have := stays i; omega
  by_cases inj : Injective (fun i : ℕ => f^[i] n)
  · obtain ⟨k, hk⟩ := escape n hn residue inj
    have hu := (bound n k (fun i _ => high i) inj.injOn).2
    let r := ((range k).filter (fun i => (f^[i] n) % 2 = 1)).card
    change (25 + 2*r) * (3^r)^6 < 25 * (2^(k-r))^6 at hk
    have bad : (25 + 2*r) * (3^r * n)^6 < 25 * (2^(k-r) * f^[k] n)^6 := by
      rw [mul_pow, mul_pow (2^(k-r)), ← mul_assoc, ← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right hk (pow_pos (by omega : 0 < n) 6)).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (stays k) 6))
    exact (not_lt_of_ge hu) bad
  · have collision : ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
      unfold Injective at inj
      push Not at inj
      obtain ⟨i, j, eq, ne⟩ := inj
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨i, j, lt, eq⟩
      · exact ⟨j, i, gt, eq.symm⟩
    obtain ⟨i, j, lt, eq⟩ := collision
    let a := f^[i] n
    have ha : 27 ≤ a := high i
    have ret : IsPeriodicPt f (j-i) a := by
      change f^[j-i] (f^[i] n) = f^[i] n
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, eq]
    let k := minimalPeriod f a
    have hk : 0 < k := ret.minimalPeriod_pos (by omega)
    have ht (t : ℕ) (_ : t < k) : 27 ≤ f^[t] a := by
      unfold a
      rw [← iterate_add_apply]
      exact high _
    obtain ⟨lo, up⟩ := bound a k ht iterate_injOn_Iio_minimalPeriod
    let r := ((range k).filter (fun t => (f^[t] a) % 2 = 1)).card
    change 3^r * a ≤ 2^(k-r) * f^[k] a at lo
    change 25 * (2^(k-r) * f^[k] a)^6 ≤ (25+2*r) * (3^r*a)^6 at up
    have back : f^[k] a = a := iterate_minimalPeriod
    rw [back] at lo up
    have low := Nat.le_of_mul_le_mul_right lo (by omega : 0 < a)
    apply cycles a ha hk (strict_ratio (by change 0 < r + (k-r); omega) low)
    rw [mul_pow, mul_pow (3^r), ← mul_assoc, ← mul_assoc] at up
    exact Nat.le_of_mul_le_mul_right up (pow_pos (by omega : 0 < a) 6)

end OMA.R_opg_strange_series_R2_H2_R2
