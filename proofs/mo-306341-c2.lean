import OMAStatements.S_mo_306341_c2
import Mathlib

namespace OMA.P_mo_306341_c2

open Finset

/-- Tangent-line bound for `t ↦ t ^ r`, `r ≥ 1` (from the earlier proof by @ceejcake). -/
theorem tangent (X Y r : ℝ) (hX : 0 ≤ X) (hY : 0 < Y) (hr : 1 ≤ r) :
    Y ^ r + r * Y ^ (r - 1) * (X - Y) ≤ X ^ r := by
  have hb := one_add_mul_self_le_rpow_one_add (s := X / Y - 1)
    (by have : 0 ≤ X / Y := div_nonneg hX hY.le; linarith) hr
  rw [show 1 + (X / Y - 1) = X / Y by ring, Real.div_rpow hX hY.le] at hb
  have hYr : 0 < Y ^ r := Real.rpow_pos_of_pos hY r
  rw [le_div_iff₀ hYr] at hb
  have h1 : Y ^ (r - 1) = Y ^ r / Y := Real.rpow_sub_one hY.ne' r
  rw [h1]
  have e : Y ^ r + r * (Y ^ r / Y) * (X - Y) = (1 + r * (X / Y - 1)) * Y ^ r := by
    field_simp
  rw [e]; exact hb

/-- Strict tangent-line bound for `r > 1` and `X ≠ Y`. -/
theorem tangent_strict (X Y r : ℝ) (hX : 0 ≤ X) (hY : 0 < Y) (hr : 1 < r) (hXY : X ≠ Y) :
    Y ^ r + r * Y ^ (r - 1) * (X - Y) < X ^ r := by
  have hs : X / Y - 1 ≠ 0 := by
    intro h
    have : X / Y = 1 := by linarith
    rw [div_eq_one_iff_eq hY.ne'] at this
    exact hXY this
  have hb := one_add_mul_self_lt_rpow_one_add (s := X / Y - 1)
    (by have : 0 ≤ X / Y := div_nonneg hX hY.le; linarith) hs hr
  rw [show 1 + (X / Y - 1) = X / Y by ring, Real.div_rpow hX hY.le] at hb
  have hYr : 0 < Y ^ r := Real.rpow_pos_of_pos hY r
  rw [lt_div_iff₀ hYr] at hb
  have h1 : Y ^ (r - 1) = Y ^ r / Y := Real.rpow_sub_one hY.ne' r
  rw [h1]
  have e : Y ^ r + r * (Y ^ r / Y) * (X - Y) = (1 + r * (X / Y - 1)) * Y ^ r := by
    field_simp
  rw [e]; exact hb

/-- The two-term inequality (from the earlier proof by @ceejcake). -/
theorem core (p q x y : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcase : (1 ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ 1)) :
    0 ≤ q * x ^ p - p * x ^ q + p * y ^ q - q * y ^ p := by
  have hq0 : 0 < q := by linarith
  set r := p / q with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hq0]; linarith
  have hpqr : p = q * r := by rw [hr]; field_simp
  have hxp : x ^ p = (x ^ q) ^ r := by rw [hpqr, Real.rpow_mul hx]
  have hyp : y ^ p = (y ^ q) ^ r := by rw [hpqr, Real.rpow_mul hy]
  rw [hxp, hyp, hpqr]
  set X := x ^ q with hXd
  set Y := y ^ q with hYd
  have hX : 0 ≤ X := Real.rpow_nonneg hx q
  suffices h : r * (X - Y) ≤ X ^ r - Y ^ r by nlinarith
  rcases hcase with ⟨hy1, hyx⟩ | ⟨hxy, hy1⟩
  · have hY1 : 1 ≤ Y := Real.one_le_rpow hy1 hq0.le
    have hYX : Y ≤ X := Real.rpow_le_rpow hy hyx hq0.le
    have hT := tangent X Y r hX (by linarith) hr1
    have hYr1 : 1 ≤ Y ^ (r - 1) := Real.one_le_rpow hY1 (by linarith)
    have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
      have h0 : 0 ≤ (Y ^ (r - 1) - 1) * (X - Y) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  · rcases hy.lt_or_eq with hy0 | hy0
    · have hYpos : 0 < Y := Real.rpow_pos_of_pos hy0 q
      have hY1 : Y ≤ 1 := Real.rpow_le_one hy hy1 hq0.le
      have hXY : X ≤ Y := Real.rpow_le_rpow hx hxy hq0.le
      have hT := tangent X Y r hX hYpos hr1
      have hYr1 : Y ^ (r - 1) ≤ 1 := Real.rpow_le_one hYpos.le hY1 (by linarith)
      have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
        have h0 : 0 ≤ (1 - Y ^ (r - 1)) * (Y - X) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      linarith
    · have hx0 : x = 0 := by linarith
      have hX0 : X = 0 := by rw [hXd, hx0, Real.zero_rpow hq0.ne']
      have hY0 : Y = 0 := by rw [hYd, ← hy0, Real.zero_rpow hq0.ne']
      rw [hX0, hY0, Real.zero_rpow (by linarith)]
      simp

/-- The two-term inequality is strict unless `x = y` or `p = q`. -/
theorem core_strict (p q x y : ℝ) (hq : 1 ≤ q) (hqp : q < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy' : x ≠ y) (hcase : (1 ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ 1)) :
    0 < q * x ^ p - p * x ^ q + p * y ^ q - q * y ^ p := by
  have hq0 : 0 < q := by linarith
  set r := p / q with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hq0]; linarith
  have hpqr : p = q * r := by rw [hr]; field_simp
  have hxp : x ^ p = (x ^ q) ^ r := by rw [hpqr, Real.rpow_mul hx]
  have hyp : y ^ p = (y ^ q) ^ r := by rw [hpqr, Real.rpow_mul hy]
  rw [hxp, hyp, hpqr]
  set X := x ^ q with hXd
  set Y := y ^ q with hYd
  have hX : 0 ≤ X := Real.rpow_nonneg hx q
  suffices h : r * (X - Y) < X ^ r - Y ^ r by nlinarith
  rcases hcase with ⟨hy1, hyx⟩ | ⟨hxy, hy1⟩
  · have hlt : y < x := lt_of_le_of_ne hyx (Ne.symm hxy')
    have hY1 : 1 ≤ Y := Real.one_le_rpow hy1 hq0.le
    have hYX : Y < X := Real.rpow_lt_rpow hy hlt hq0
    have hT := tangent_strict X Y r hX (by linarith) hr1 hYX.ne'
    have hYr1 : 1 ≤ Y ^ (r - 1) := Real.one_le_rpow hY1 (by linarith)
    have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
      have h0 : 0 ≤ (Y ^ (r - 1) - 1) * (X - Y) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  · have hlt : x < y := lt_of_le_of_ne hxy hxy'
    have hy0 : 0 < y := lt_of_le_of_lt hx hlt
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hy0 q
    have hY1 : Y ≤ 1 := Real.rpow_le_one hy hy1 hq0.le
    have hXY : X < Y := Real.rpow_lt_rpow hx hlt hq0
    have hT := tangent_strict X Y r hX hYpos hr1 hXY.ne
    have hYr1 : Y ^ (r - 1) ≤ 1 := Real.rpow_le_one hYpos.le hY1 (by linarith)
    have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
      have h0 : 0 ≤ (1 - Y ^ (r - 1)) * (Y - X) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith

/-- If every pair agrees in `a` or in `α`, then `a` or `α` is constant. -/
theorem pairs_const {n : ℕ} (a α : Fin n → ℝ) (h : ∀ i j, a i = a j ∨ α i = α j) :
    (∀ i j, a i = a j) ∨ (∀ i j, α i = α j) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, q, hpq⟩, ⟨k, l, hkl⟩⟩ := hc
  have hakl : a k = a l := (h k l).resolve_right hkl
  have hm : ∃ m, a m ≠ a k := by
    by_contra hm
    push Not at hm
    exact hpq (by rw [hm p, hm q])
  obtain ⟨m, hm⟩ := hm
  have h1 : α m = α k := (h m k).resolve_left hm
  have h2 : α m = α l := (h m l).resolve_left (by rw [← hakl]; exact hm)
  exact hkl (h1.symm.trans h2)

section
variable {n : ℕ} (a α : Fin n → ℝ)

/-- The summand of the gap `RHS - LHS`. -/
noncomputable def f (i j : Fin n) : ℝ := α j * a i ^ α i - α i * a i ^ α j

theorem gap_eq :
    (∑ i, α i) * (∑ i, a i ^ α i) - ∑ i, α i * (∑ j, a i ^ α j) = ∑ i, ∑ j, f a α i j := by
  simp only [f, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]

theorem gap_two :
    2 * ∑ i, ∑ j, f a α i j = ∑ i, ∑ j, (f a α i j + f a α j i) := by
  have hsym : ∑ i, ∑ j, f a α i j = ∑ i, ∑ j, f a α j i := Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  linarith

end

theorem pair_nonneg {n : ℕ} (a α : Fin n → ℝ) (hα : Antitone α) (hα1 : ∀ i, 1 ≤ α i)
    (ha : (Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1))
    (i j : Fin n) (hij : i ≤ j) :
    0 ≤ f a α i j + f a α j i ∧ (a i ≠ a j → α i ≠ α j → 0 < f a α i j + f a α j i) := by
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i; rcases ha with ⟨_, h⟩ | ⟨_, h⟩
    · linarith [h i]
    · exact (h i).1
  have hcase : (1 ≤ a j ∧ a j ≤ a i) ∨ (a i ≤ a j ∧ a j ≤ 1) := by
    rcases ha with ⟨hm, h⟩ | ⟨hm, h⟩
    · exact Or.inl ⟨h j, hm hij⟩
    · exact Or.inr ⟨hm hij, (h j).2⟩
  refine ⟨?_, ?_⟩
  · have := core (α i) (α j) (a i) (a j) (hα1 j) (hα hij) (ha0 i) (ha0 j) hcase
    simp only [f]; linarith
  · intro hne hαne
    have hlt : α j < α i := lt_of_le_of_ne (hα hij) (Ne.symm hαne)
    have := core_strict (α i) (α j) (a i) (a j) (hα1 j) hlt (ha0 i) (ha0 j) hne hcase
    simp only [f]; linarith

theorem equality_case : ∀ (n : ℕ) (a α : Fin n → ℝ),
    Antitone α → (∀ i, 1 ≤ α i) →
    ((Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1)) →
    (∑ i, α i * (∑ j, a i ^ α j) = (∑ i, α i) * (∑ i, a i ^ α i) ↔
      (∀ i j, a i = a j) ∨ (∀ i j, α i = α j)) := by
  intro n a α hα hα1 ha
  have hpair : ∀ i j, 0 ≤ f a α i j + f a α j i := by
    intro i j
    rcases le_total i j with h | h
    · exact (pair_nonneg a α hα hα1 ha i j h).1
    · rw [add_comm]; exact (pair_nonneg a α hα hα1 ha j i h).1
  have hgap := gap_eq a α
  have htwo := gap_two a α
  constructor
  · intro heq
    have hzero : ∑ i, ∑ j, (f a α i j + f a α j i) = 0 := by linarith
    have hall : ∀ i j, f a α i j + f a α j i = 0 := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => hpair i j)).1 hzero i (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpair i j)).1 h1 j
        (Finset.mem_univ _)
    apply pairs_const
    intro i j
    by_contra hc
    push Not at hc
    rcases le_total i j with h | h
    · have := (pair_nonneg a α hα hα1 ha i j h).2 hc.1 hc.2
      linarith [hall i j]
    · have := (pair_nonneg a α hα hα1 ha j i h).2 (Ne.symm hc.1) (Ne.symm hc.2)
      linarith [hall i j]
  · intro hc
    have hall : ∀ i j, f a α i j + f a α j i = 0 := by
      intro i j
      rcases hc with h | h
      · simp only [f]; rw [h i j]; ring
      · simp only [f]; rw [h i j]; ring
    have : ∑ i, ∑ j, (f a α i j + f a α j i) = 0 := by simp [hall]
    linarith

theorem inequality : ∀ (n : ℕ) (a α : Fin n → ℝ),
    Antitone α → (∀ i, 1 ≤ α i) →
    ((Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1)) →
    ∑ i, α i * (∑ j, a i ^ α j) ≤ (∑ i, α i) * (∑ i, a i ^ α i) := by
  intro n a α hα hα1 ha
  have hpair : ∀ i j, 0 ≤ f a α i j + f a α j i := by
    intro i j
    rcases le_total i j with h | h
    · exact (pair_nonneg a α hα hα1 ha i j h).1
    · rw [add_comm]; exact (pair_nonneg a α hα hα1 ha j i h).1
  have hgap := gap_eq a α
  have htwo := gap_two a α
  have : 0 ≤ ∑ i, ∑ j, (f a α i j + f a α j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair i j
  linarith

/-- The strict inequality for positive integers `x > y`. -/
theorem dioph_strict (x y : ℕ) (hy : 0 < y) (hxy : y < x) :
    x ^ (y + 1) + y ^ (x + 1) < y * x ^ x + x * y ^ y := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hxy' : (y : ℝ) < x := by exact_mod_cast hxy
  have h := core_strict (x : ℝ) (y : ℝ) (x : ℝ) (y : ℝ) hy1 hxy' (by positivity) (by positivity)
    hxy'.ne' (Or.inl ⟨hy1, hxy'.le⟩)
  simp only [Real.rpow_natCast] at h
  have : ((x ^ (y + 1) + y ^ (x + 1) : ℕ) : ℝ) < ((y * x ^ x + x * y ^ y : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith
  exact_mod_cast this

theorem dioph : ∀ x y : ℕ, 0 < x → 0 < y →
    (y * x ^ x + x * y ^ y = x ^ (y + 1) + y ^ (x + 1) ↔ x = y) := by
  intro x y hx hy
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have := dioph_strict y x hx hlt
      omega
    · exact heq
    · have := dioph_strict x y hy hgt
      omega
  · rintro rfl
    ring

end OMA.P_mo_306341_c2

open OMA.P_mo_306341_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_306341_c2.main :=
  ⟨equality_case, dioph, inequality⟩
