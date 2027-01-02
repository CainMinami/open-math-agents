import OMAStatements.S_oeis_a089324_c2
import Mathlib

-- The proof of the recurrence (first conjunct) is the parent's proof, by @vivanpoddar:
-- https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a089324.lean

namespace Lane2A089324

open OMA.S_oeis_a089324_c2 PowerSeries

theorem sq_S : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

theorem recur : ∀ n : ℕ, 6 ≤ n →
    ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) - 3) * a (n - 1) + (-5 * (n : ℚ) + 13) * a (n - 2)
      + (18 * (n : ℚ) - 36) * a (n - 3) + (-5 * (n : ℚ) + 7) * a (n - 4)
      + (-3 * (n : ℚ) + 15) * a (n - 5) + ((n : ℚ) - 5) * a (n - 6) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S ^ 2 = R := sq_S
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (4 * X - 12 * X ^ 2 - 20 * X ^ 3 + 72 * X ^ 4 - 20 * X ^ 5 - 12 * X ^ 6
        + 4 * X ^ 7) * d⁄dX ℚ G + (-12 * X + 32 * X ^ 2 - 32 * X ^ 4 + 12 * X ^ 5) * G =
      4 * X - 16 * X ^ 2 + 16 * X ^ 4 - 4 * X ^ 5 := by
    linear_combination X * ((2 - 12 * X ^ 2 + 2 * X ^ 4) * h2 - (-12 * X + 4 * X ^ 3) * hG
      + (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

theorem cc_S : constantCoeff S = 1 := by
  have ha : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_subst' ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [R, zero_pow hd]

/-- The number of paths of the entry's kind that start d units above the diagonal and end after
r units of x + y, counted by the first step. -/
def paths : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, d => paths r (d + 1) + ∑ j ∈ Finset.range (min d (r + 1)), paths (r - j) (d - 1 - j)
termination_by r => r
decreasing_by all_goals omega

def A (d r : ℕ) : Set (List (ℕ × ℕ)) :=
  {l | (∀ s ∈ l, IsStep s) ∧ (∀ k, (l.take k).sum.1 ≤ (l.take k).sum.2 + d) ∧ l.sum.1 + l.sum.2 = r}

def F : ℕ → ℕ → Finset (List (ℕ × ℕ))
  | 0, _ => {[]}
  | r + 1, d => (F r (d + 1)).image (List.cons (0, 1)) ∪
      (Finset.range (min d (r + 1))).biUnion
        (fun j => (F (r - j) (d - 1 - j)).image (List.cons (j + 1, 0)))
termination_by r => r
decreasing_by all_goals omega

theorem forall_take_cons {p : List (ℕ × ℕ) → Prop} (s : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    (∀ k, p ((s :: t).take k)) ↔ p [] ∧ ∀ k, p (s :: t.take k) :=
  ⟨fun h => ⟨h 0, fun k => h (k + 1)⟩, fun ⟨h0, h⟩ k => by cases k with
    | zero => exact h0
    | succ k => exact h k⟩

theorem nil_mem (d r : ℕ) : [] ∈ A d r ↔ r = 0 := by
  simp [A, eq_comm]

theorem cons_mem (d r : ℕ) (s : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    s :: t ∈ A d r ↔ (s = (0, 1) ∧ 1 ≤ r ∧ t ∈ A (d + 1) (r - 1)) ∨
      (∃ j, j < min d r ∧ s = (j + 1, 0) ∧ t ∈ A (d - 1 - j) (r - 1 - j)) := by
  simp only [A, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  rw [forall_take_cons (p := fun l => l.sum.1 ≤ l.sum.2 + d)]
  simp only [List.sum_nil, List.sum_cons, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨⟨hs, ht⟩, ⟨-, hk⟩, hsum⟩
    rcases hs with rfl | ⟨h1, h2⟩
    · left
      refine ⟨rfl, by simp at hsum; omega, ht, fun k => ?_, by simp at hsum; omega⟩
      have := hk k
      simp at this
      omega
    · right
      obtain ⟨a, b⟩ := s
      simp only at h1 h2
      subst h2
      have h0 := hk 0
      simp at h0
      refine ⟨a - 1, ?_, by ext <;> simp; omega, ht, fun k => ?_, by omega⟩
      · have : t.sum.1 + t.sum.2 + a = r := by omega
        omega
      · have := hk k
        omega
  · rintro (⟨rfl, hr, ht, hk, hsum⟩ | ⟨j, hj, rfl, ht, hk, hsum⟩)
    · refine ⟨⟨Or.inl rfl, ht⟩, ⟨by simp, fun k => ?_⟩, by simp; omega⟩
      have := hk k
      simp
      omega
    · refine ⟨⟨Or.inr ⟨by simp, rfl⟩, ht⟩, ⟨by simp, fun k => ?_⟩, by simp; omega⟩
      have := hk k
      simp
      omega

theorem mem_F : ∀ r d l, l ∈ F r d ↔ l ∈ A d r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro d l
    cases l with
    | nil =>
      rw [nil_mem]
      cases r with
      | zero => simp [F]
      | succ r => simp [F]
    | cons s t =>
      rw [cons_mem]
      cases r with
      | zero =>
        simp only [F, Finset.mem_singleton, reduceCtorEq, false_iff]
        omega
      | succ r =>
        rw [F]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range,
          List.cons.injEq]
        constructor
        · rintro (⟨t', ht', rfl, rfl⟩ | ⟨j, hj, t', ht', rfl, rfl⟩)
          · exact Or.inl ⟨rfl, by omega, (ih r (by omega) _ _).1 ht'⟩
          · refine Or.inr ⟨j, hj, rfl, ?_⟩
            rw [show r + 1 - 1 - j = r - j by omega]
            exact (ih (r - j) (by omega) _ _).1 ht'
        · rintro (⟨rfl, -, ht⟩ | ⟨j, hj, rfl, ht⟩)
          · exact Or.inl ⟨t, (ih r (by omega) _ _).2 ht, rfl, rfl⟩
          · refine Or.inr ⟨j, hj, t, (ih (r - j) (by omega) _ _).2 ?_, rfl, rfl⟩
            rw [show r + 1 - 1 - j = r - j by omega] at ht
            exact ht

theorem card_F : ∀ r d, (F r d).card = paths r d := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro d
    cases r with
    | zero => simp [F, paths]
    | succ r =>
      rw [F, paths, Finset.card_union_of_disjoint, Finset.card_biUnion,
        Finset.card_image_of_injective _ (List.cons_injective), ih r (by omega)]
      · congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.card_image_of_injective _ (List.cons_injective), ih (r - j) (by omega)]
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro l hi hj
        simp only [Finset.mem_image] at hi hj
        obtain ⟨t, -, rfl⟩ := hi
        obtain ⟨t', -, h⟩ := hj
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        omega
      · rw [Finset.disjoint_left]
        intro l hi hj
        simp only [Finset.mem_image, Finset.mem_biUnion] at hi hj
        obtain ⟨t, -, rfl⟩ := hi
        obtain ⟨j, -, t', -, h⟩ := hj
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        omega

theorem pathSet_eq (n : ℕ) : PathSet n = ↑(F n 0) := by
  ext l
  rw [Finset.mem_coe, mem_F]
  simp [PathSet, A]

theorem count (n : ℕ) : (PathSet n).Finite ∧ (PathSet n).ncard = paths n 0 := by
  rw [pathSet_eq]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, card_F]⟩

/-- The denominator `1 - 3x + x^2`. -/
noncomputable def D : ℚ⟦X⟧ := 1 - 3 * X + X ^ 2

theorem hD : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel _ (by simp [D])

/-- The candidate generating function of `paths r d` over `r`, for a root `u` of the kernel. -/
noncomputable def Phi (u : ℚ⟦X⟧) (d : ℕ) : ℚ⟦X⟧ := D⁻¹ * ((1 - X) - (u - X) * u ^ d)

theorem tele1 (d : ℕ) : ∑ k ∈ Finset.range d, X ^ (k + 1) * (1 - X) = (X - X ^ (d + 1) : ℚ⟦X⟧) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; ring

theorem tele2 (u : ℚ⟦X⟧) (d : ℕ) :
    ∑ k ∈ Finset.range d, X ^ (k + 1) * ((u - X) * u ^ (d - 1 - k)) = X * (u ^ d - X ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ k ∈ Finset.range d, X ^ (k + 1) * ((u - X) * u ^ (d + 1 - 1 - k)) =
        u * ∑ k ∈ Finset.range d, X ^ (k + 1) * ((u - X) * u ^ (d - 1 - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show d + 1 - 1 - k = (d - 1 - k) + 1 by omega, pow_succ]
      ring
    rw [h, ih, show d + 1 - 1 - d = 0 by omega]
    ring

theorem phi_eq (u : ℚ⟦X⟧) (hq : X * u ^ 2 - (1 + X ^ 2) * u + 2 * X = 0) (d : ℕ) :
    Phi u d = 1 + X * Phi u (d + 1) + ∑ k ∈ Finset.range d, X ^ (k + 1) * Phi u (d - 1 - k) := by
  have hs : ∑ k ∈ Finset.range d, X ^ (k + 1) * Phi u (d - 1 - k) =
      D⁻¹ * ((X - X ^ (d + 1)) - X * (u ^ d - X ^ d)) := by
    rw [← tele1, ← tele2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Phi]
    ring
  rw [hs]
  simp only [Phi]
  have hD' := hD
  simp only [D] at hD' ⊢
  linear_combination hD' + (1 - 3 * X + X ^ 2)⁻¹ * u ^ d * hq

theorem coeff_phi (u : ℚ⟦X⟧) (hq : X * u ^ 2 - (1 + X ^ 2) * u + 2 * X = 0) :
    ∀ r d, coeff r (Phi u d) = (paths r d : ℚ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro d
    rw [phi_eq u hq d]
    cases r with
    | zero =>
      rw [paths]
      simp
    | succ r =>
      rw [paths]
      simp only [map_add, map_sum, coeff_succ_X_mul, coeff_X_pow_mul', coeff_one,
        if_neg (Nat.succ_ne_zero r), zero_add]
      rw [ih r (by omega), Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hf : (Finset.range d).filter (fun k => k + 1 ≤ r + 1) = Finset.range (min d (r + 1)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact ih (r - k) (by omega) _

theorem paths_eq (n : ℕ) : (paths n 0 : ℚ) = a n := by
  have hS := sq_S
  have h0 : constantCoeff (1 + X ^ 2 - S) = 0 := by simp [cc_S]
  obtain ⟨T, hT⟩ := (PowerSeries.X_dvd_iff).2 h0
  set u : ℚ⟦X⟧ := C (1 / 2 : ℚ) * T with hu
  have hc : C (1 / 2 : ℚ) * 2 = (1 : ℚ⟦X⟧) := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have hSu : S = 1 + X ^ 2 - 2 * X * u := by
    linear_combination -hT + X * T * hc
  have h4 : X * (4 * (X * u ^ 2 - (1 + X ^ 2) * u + 2 * X)) = 0 := by
    simp only [R] at hS
    linear_combination hS - (S + 1 + X ^ 2 - 2 * X * u) * hSu
  have h4' : (4 : ℚ⟦X⟧) ≠ 0 := by
    rw [← map_ofNat C 4]
    simp
  have hq : X * u ^ 2 - (1 + X ^ 2) * u + 2 * X = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h PowerSeries.X_ne_zero
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h4'
      · exact h
  have hG : (-1 + 2 * X - X ^ 2 + S) * (2 - 6 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = X * Phi u 0 := by
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])]
    have hD' := hD
    simp only [Phi, D] at hD' ⊢
    linear_combination (2 * X * (1 - u)) * hD' - hSu
  rw [a, hG, coeff_succ_X_mul, coeff_phi u hq]

theorem count_eq (n : ℕ) : (PathSet n).Finite ∧ ((PathSet n).ncard : ℚ) = a n := by
  obtain ⟨h1, h2⟩ := count n
  exact ⟨h1, by rw [h2, paths_eq]⟩

end Lane2A089324

theorem OMA.solution : type_of% @OMA.S_oeis_a089324_c2.main :=
  ⟨Lane2A089324.recur, Lane2A089324.count_eq⟩
