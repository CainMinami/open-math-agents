import OMAStatements.S_oeis_a114851_c2
import Mathlib

/-
Proof of the completing edition oeis-a114851-c2. Part (2) is the parent's proof (from the upstream
default branch, where it carries the note: Source github.com/lefttosolve2/open-math-agents/blob/
c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a114851.lean, via LTS Wiki), copied with
credit into the namespace Parent below as the theorem rec_a. Part (1) is new: the terms of size at
most n form a finite set U n, the terms of size n + 2 split into one variable, abstractions of
terms of size n and applications (T_succ), so the series G of the counts satisfies
G = x^2/(1-x) + x^2 G + x^2 G^2 (hG); the entry's series H satisfies the same equation for
Y = x^2 G (hH, a certificate computed by computer algebra), and the root with constant term 0 is
unique (Y_eq_H).
-/

namespace OMA.P_oeis_a114851_c2.Parent

open OMA.S_oeis_a114851_c2 PowerSeries in
theorem rec_a : ∀ n : ℕ, 6 ≤ n →
      ((n : ℚ) + 2) * a n + (-2 * (n : ℚ) - 2) * a (n - 1) + (-(n : ℚ) + 2) * a (n - 2)
        + (4 * (n : ℚ) - 8) * a (n - 3) + (-5 * (n : ℚ) + 18) * a (n - 4)
        + (2 * (n : ℚ) - 8) * a (n - 5) + ((n : ℚ) - 6) * a (n - 6) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X - 8 * X ^ 2 - 4 * X ^ 3 + 16 * X ^ 4 - 20 * X ^ 5 + 8 * X ^ 6
        + 4 * X ^ 7) * d⁄dX ℚ G + (8 * X ^ 2 - 16 * X ^ 3 + 32 * X ^ 4 - 8 * X ^ 5
        - 8 * X ^ 6) * G =
      16 * X ^ 4 - 12 * X ^ 5 - 4 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (1 - X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    linear_combination -X * ((-2 + 4 * X + 2 * X ^ 2 - 8 * X ^ 3 + 10 * X ^ 4 - 4 * X ^ 5
      - 2 * X ^ 6) * h2 - (2 + 2 * X - 12 * X ^ 2 + 20 * X ^ 3 - 10 * X ^ 4 - 6 * X ^ 5) * hG
      + (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+8)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a114851_c2.Parent

namespace OMA.P_oeis_a114851_c2
open Finset OMA.S_oeis_a114851_c2

deriving instance DecidableEq for Term

/-- A finite set containing every term of size at most `n`. -/
def U : ℕ → Finset Term
  | 0 => ∅
  | n + 1 => (range n).image Term.var ∪ (U n).image Term.lam ∪
      (U n ×ˢ U n).image (fun p => Term.app p.1 p.2)

lemma mem_U : ∀ (t : Term) (n : ℕ), t.size ≤ n → t ∈ U n
  | .var k, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Term.size] at h; omega⟩
    simp only [U, mem_union, mem_image, mem_range]
    left; left; exact ⟨k, by simp [Term.size] at h; omega, rfl⟩
  | .lam M, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Term.size] at h; omega⟩
    simp only [U, mem_union, mem_image]
    left; right; exact ⟨M, mem_U M m (by simp [Term.size] at h; omega), rfl⟩
  | .app M N, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Term.size] at h; omega⟩
    simp only [U, mem_union, mem_image, mem_product]
    right
    exact ⟨(M, N), ⟨mem_U M m (by simp [Term.size] at h; omega),
      mem_U N m (by simp [Term.size] at h; omega)⟩, rfl⟩

/-- The terms of size `n`. -/
def T (n : ℕ) : Finset Term := (U n).filter (fun t => t.size = n)

lemma mem_T (n : ℕ) (t : Term) : t ∈ T n ↔ t.size = n := by
  simp only [T, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_U t n h.le, h⟩⟩

lemma count_eq (n : ℕ) : count n = (T n).card := by
  rw [count, ← Set.ncard_coe_finset]
  congr 1; ext t; simp [mem_T]

lemma T_zero : T 0 = ∅ := by
  ext t; simp only [mem_T, Finset.notMem_empty, iff_false]
  cases t <;> simp [Term.size]

lemma T_one : T 1 = ∅ := by
  ext t; simp only [mem_T, Finset.notMem_empty, iff_false]
  cases t <;> simp [Term.size] <;> omega

/-- The applications of size `n + 2`, by the size `i` of the function part. -/
def Ap (n : ℕ) : Finset Term :=
  (range (n + 1)).biUnion (fun i => (T i ×ˢ T (n - i)).image (fun p => Term.app p.1 p.2))

lemma T_succ (n : ℕ) :
    T (n + 2) = insert (Term.var n) ((T n).image Term.lam ∪ Ap n) := by
  ext t
  simp only [mem_insert, mem_union, mem_image, Ap, mem_biUnion, mem_range, mem_product, mem_T]
  cases t with
  | var k => simp [Term.size]; omega
  | lam M =>
    simp only [Term.size, reduceCtorEq, false_or, Term.lam.injEq, exists_eq_right, and_false,
      exists_false, or_false]
    omega
  | app M N =>
    simp only [Term.size, reduceCtorEq, false_or, and_false, exists_false, Term.app.injEq]
    constructor
    · intro h
      exact ⟨M.size, by omega, (M, N), ⟨rfl, by dsimp only; omega⟩, rfl, rfl⟩
    · rintro ⟨i, hi, ⟨M', N'⟩, ⟨h1, h2⟩, rfl, rfl⟩
      dsimp only at h1 h2 ⊢; omega

lemma card_Ap (n : ℕ) :
    (Ap n).card = ∑ i ∈ range (n + 1), (T i).card * (T (n - i)).card := by
  rw [Ap, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun p q h => by
      simp only [Term.app.injEq] at h; exact Prod.ext h.1 h.2), card_product]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro t hi hj
    simp only [mem_image, mem_product, mem_T] at hi hj
    obtain ⟨⟨M, N⟩, ⟨h1, -⟩, rfl⟩ := hi
    obtain ⟨⟨M', N'⟩, ⟨h1', -⟩, h⟩ := hj
    simp only [Term.app.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at h1 h1'
    exact hij (h1.symm.trans h1')

lemma card_T_succ (n : ℕ) :
    (T (n + 2)).card = 1 + (T n).card + ∑ i ∈ range (n + 1), (T i).card * (T (n - i)).card := by
  rw [T_succ, card_insert_of_notMem, card_union_of_disjoint, card_image_of_injective _
    (fun M N h => by simpa using h), card_Ap]
  · ring
  · rw [disjoint_left]
    intro t h1 h2
    simp only [mem_image] at h1
    obtain ⟨M, -, rfl⟩ := h1
    simp [Ap] at h2
  · simp [Ap]

section GF
open PowerSeries

noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => ((T n).card : ℚ)
noncomputable def geo : ℚ⟦X⟧ := PowerSeries.mk fun _ => 1

lemma hgeo : (1 - X) * geo = 1 := by
  ext n
  rcases n with _ | n
  · simp [geo]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]; simp [geo, coeff_one]

lemma hG : G = X ^ 2 * geo + X ^ 2 * G + X ^ 2 * G ^ 2 := by
  ext n
  rcases n with _ | _ | n
  · simp [G, T_zero]
  · rw [map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp [G, T_one]
  · rw [map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega),
      if_pos (by omega), if_pos (by omega), show n + 2 - 2 = n by omega, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [G, geo, coeff_mk, card_T_succ]
    push_cast; ring

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma hS : S ^ 2 = 1 - 2 * X - X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 + 2 * X ^ 5 + X ^ 6 := by
  rw [S_sq, R]

noncomputable def Di : ℚ⟦X⟧ := (2 - 2 * X : ℚ⟦X⟧)⁻¹
lemma hD : (2 - 2 * X) * Di = 1 := PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

noncomputable def H : ℚ⟦X⟧ := (1 - X - X ^ 2 + X ^ 3 - S) * Di

lemma hH : H = X ^ 4 * geo + X ^ 2 * H + H ^ 2 := by
  have hne : ((2 - 2 * X) ^ 2 * (1 - X) : ℚ⟦X⟧) ≠ 0 := by
    have h1 : (2 - 2 * X : ℚ⟦X⟧) ≠ 0 := fun h => by
      simpa [← map_ofNat C] using congrArg constantCoeff h
    have h2 : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
    exact mul_ne_zero (pow_ne_zero _ h1) h2
  refine mul_left_cancel₀ hne ?_
  simp only [H]
  linear_combination (-(X - 1)*(S - X^3 + X^2 + X - 1)*(2*Di*S*X - 2*Di*S - 2*Di*X^4 + 4*Di*X^3 - 4*Di*X + 2*Di - S - X^3 + X^2 + X - 1)) * hD + (-4*X^4*(X - 1)^2) * hgeo + (X - 1) * hS

lemma Y_eq_H : X ^ 2 * G = H := by
  have hY : X ^ 2 * G = X ^ 4 * geo + X ^ 2 * (X ^ 2 * G) + (X ^ 2 * G) ^ 2 := by
    linear_combination X ^ 2 * hG
  have e : (X ^ 2 * G - H) * (1 - X ^ 2 - X ^ 2 * G - H) = 0 := by
    linear_combination hY - hH
  have hc : (1 - X ^ 2 - X ^ 2 * G - H : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [H, S_const] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hc)

theorem count_eq_a (n : ℕ) : (count n : ℚ) = a n := by
  have h := congrArg (coeff (n + 2)) Y_eq_H
  rw [coeff_X_pow_mul', if_pos (by omega), show n + 2 - 2 = n by omega] at h
  rw [a, count_eq, ← show H = (1 - X - X ^ 2 + X ^ 3 - S) * (2 - 2 * X : PowerSeries ℚ)⁻¹ from rfl,
    ← h]
  simp [G]

end GF

end OMA.P_oeis_a114851_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a114851_c2.main :=
  ⟨OMA.P_oeis_a114851_c2.count_eq_a, OMA.P_oeis_a114851_c2.Parent.rec_a⟩
