import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R2.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R2
-- Credit: @Zauberio

/-!
# Yao's Hybrid Telescoping and Next-Bit Averaging Bound (`R4.H1.R1.H2.R2.H1.R2.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2.H3`:
1. Define the `2*n + 1` hybrid expectations `H(j)` averaging `test(n, (f x).take j ++ y.drop j, r)`
   over all `(x : Fin n → Bool, y : Fin (2*n) → Bool)`.
2. `H(0) = Pr_y[test(n, y, r) = true]` and `H(2*n) = Pr_x[test(n, f x, r) = true]`.
3. Telescoping `∑_{i < 2*n} (H(i+1) - H(i)) = H(2*n) - H(0) ≥ (1 / n^k) / 2` yields an index
   `i < 2*n` with `H(i+1) - H(i) ≥ 1 / (4 * n^(k+1)) ≥ 1 / n^(k+2)` (for `n ≥ 4`).
4. Pointwise Yao identity: averaging `ind[(if test(pref ++ b0 :: w) then b0 else !b0) = bit]` over
   `b0 ∈ {false, true}` equals `1/2 + ind[test(pref ++ bit :: w)] - (1/2) * (ind[test(pref ++ false :: w)] + ind[test(pref ++ true :: w)])`.
5. Averaging over `y` via the coordinate-flip involution `Function.update y ⟨i, hi⟩ (!y ⟨i, hi⟩)`
   identifies the averaged Yao prediction rate with `1/2 + H(i+1) - H(i)`, and pigeonhole over
   `(b0, y)` extracts the concrete witness `(b0, w = (List.ofFn y).drop (i + 1))`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R2_H1_R2_H3

open Finset

private lemma yao_pointwise (t0 t1 bit : Bool) :
    ((if (if t0 then false else true) = bit then (1 : ℚ) else 0) +
     (if (if t1 then true else false) = bit then (1 : ℚ) else 0)) =
    1 + 2 * (if (if bit then t1 else t0) = true then (1 : ℚ) else 0) -
      ((if t0 = true then (1 : ℚ) else 0) + (if t1 = true then (1 : ℚ) else 0)) := by
  cases t0 <;> cases t1 <;> cases bit <;> norm_num

private lemma list_take_succ_append_drop {α : Type} (a b : List α) (i : ℕ)
    (ha : i < a.length) :
    a.take (i + 1) ++ b.drop (i + 1) = a.take i ++ a[i] :: b.drop (i + 1) := by
  rw [List.take_succ_eq_append_getElem ha, List.append_assoc]
  rfl

private lemma list_drop_eq_cons {α : Type} (b : List α) (i : ℕ) (hb : i < b.length) :
    b.drop i = b[i] :: b.drop (i + 1) :=
  List.drop_eq_getElem_cons hb

private lemma ofFn_update_drop {m : ℕ} (y : Fin m → Bool) (i : Fin m) (b : Bool) :
    (List.ofFn (Function.update y i b)).drop (i.val + 1) = (List.ofFn y).drop (i.val + 1) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.getElem_drop, List.getElem_ofFn]
    have hne : (⟨i.val + 1 + j, by simp at hj1; omega⟩ : Fin m) ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    exact Function.update_of_ne hne b y

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2.H3 := by
  intro f hlen test k n hn4 r hadv
  have hn_pos : 0 < n := by omega
  have h2n_pos : 0 < 2 * n := by omega
  let H : ℕ → ℚ := fun j =>
    (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
      if test (n, (f (List.ofFn x)).take j ++ (List.ofFn y).drop j, r) = true then (1 : ℚ) else 0) /
    ((2 : ℚ) ^ n * (2 : ℚ) ^ (2 * n))
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h22n_ne : (2 : ℚ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) (by norm_num)
  have hH0 : H 0 =
      ((univ.filter fun y : Fin (2 * n) → Bool => test (n, List.ofFn y, r) = true).card : ℚ) /
        (2 : ℚ) ^ (2 * n) := by
    dsimp only [H]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_boole]
    push_cast
    field_simp [h2n_ne, h22n_ne]
  have hH2n : H (2 * n) =
      ((univ.filter fun x : Fin n → Bool => test (n, f (List.ofFn x), r) = true).card : ℚ) /
        (2 : ℚ) ^ n := by
    dsimp only [H]
    have hinner : ∀ x : Fin n → Bool,
        (∑ y : Fin (2 * n) → Bool,
          if test (n, (f (List.ofFn x)).take (2 * n) ++ (List.ofFn y).drop (2 * n), r) = true
          then (1 : ℚ) else 0) =
        (2 : ℚ) ^ (2 * n) * (if test (n, f (List.ofFn x), r) = true then (1 : ℚ) else 0) := by
      intro x
      have hfx : (f (List.ofFn x)).length = 2 * n := by rw [hlen, List.length_ofFn]
      have hsimp : ∀ y : Fin (2 * n) → Bool,
          (f (List.ofFn x)).take (2 * n) ++ (List.ofFn y).drop (2 * n) = f (List.ofFn x) := by
        intro y
        rw [List.take_of_length_le (by omega), List.drop_of_length_le (by simp), List.append_nil]
      simp only [hsimp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    simp only [hinner, ← Finset.mul_sum, Finset.sum_boole]
    field_simp [h2n_ne, h22n_ne]
  have htele : ∑ i ∈ range (2 * n), (H (i + 1) - H i) = H (2 * n) - H 0 :=
    Finset.sum_range_sub H (2 * n)
  have hdiff_ge : H (2 * n) - H 0 ≥ (1 / (n : ℚ) ^ k) / 2 := by
    rw [hH2n, hH0]
    linarith
  -- Pigeonhole over i ∈ range (2 * n)
  have hex_i : ∃ i ∈ range (2 * n), H (i + 1) - H i ≥ 1 / (4 * (n : ℚ) ^ (k + 1)) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ i ∈ range (2 * n), (H (i + 1) - H i) <
        ∑ _i ∈ range (2 * n), (1 / (4 * (n : ℚ) ^ (k + 1))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hrhs : ((2 * n : ℕ) : ℚ) * (1 / (4 * (n : ℚ) ^ (k + 1))) = (1 / (n : ℚ) ^ k) / 2 := by
      push_cast
      rw [pow_succ]
      field_simp [hn_ne]
      ring
    linarith
  obtain ⟨i, hi_mem, hgap⟩ := hex_i
  have hi : i < 2 * n := Finset.mem_range.mp hi_mem
  -- Relate H(i) to the b ∈ {false, true} average over y
  let idx : Fin (2 * n) := ⟨i, hi⟩
  have hHi_avg : H i =
      (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
        ((if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) = true
          then (1 : ℚ) else 0) +
         (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r) = true
          then (1 : ℚ) else 0))) /
      (2 * ((2 : ℚ) ^ n * (2 : ℚ) ^ (2 * n))) := by
    dsimp only [H]
    have hinner : ∀ x : Fin n → Bool,
        2 * (∑ y : Fin (2 * n) → Bool,
          if test (n, (f (List.ofFn x)).take i ++ (List.ofFn y).drop i, r) = true
          then (1 : ℚ) else 0) =
        ∑ y : Fin (2 * n) → Bool,
          ((if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0) +
           (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0)) := by
      intro x
      let flip : (Fin (2 * n) → Bool) ≃ (Fin (2 * n) → Bool) :=
        { toFun := fun y => Function.update y idx (!y idx)
          invFun := fun y => Function.update y idx (!y idx)
          left_inv := fun y => by
            funext j
            by_cases hj : j = idx
            · subst hj; simp
            · simp [hj]
          right_inv := fun y => by
            funext j
            by_cases hj : j = idx
            · subst hj; simp
            · simp [hj] }
      let g : (Fin (2 * n) → Bool) → ℚ := fun y =>
        if test (n, (f (List.ofFn x)).take i ++ (List.ofFn y).drop i, r) = true then 1 else 0
      have hflip_sum : ∑ y : Fin (2 * n) → Bool, g (flip y) = ∑ y : Fin (2 * n) → Bool, g y :=
        Equiv.sum_comp flip g
      have htwo : 2 * ∑ y : Fin (2 * n) → Bool, g y =
          ∑ y : Fin (2 * n) → Bool, (g y + g (flip y)) := by
        rw [Finset.sum_add_distrib, hflip_sum]
        ring
      rw [htwo]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [g, flip]
      have hy_len : (List.ofFn y).length = 2 * n := List.length_ofFn
      have hfy_len : (List.ofFn (Function.update y idx (!y idx))).length = 2 * n := List.length_ofFn
      have hd1 : (List.ofFn y).drop i = y idx :: (List.ofFn y).drop (i + 1) := by
        rw [list_drop_eq_cons (List.ofFn y) i (by omega)]
        simp [idx]
      have hd2 : (List.ofFn (Function.update y idx (!y idx))).drop i =
          (!y idx) :: (List.ofFn y).drop (i + 1) := by
        have hupd := ofFn_update_drop y idx (!y idx)
        dsimp only [idx] at hupd
        rw [list_drop_eq_cons _ i (by omega), hupd]
        simp [idx]
      change (if test (n, (f (List.ofFn x)).take i ++ (List.ofFn y).drop i, r) = true
          then (1 : ℚ) else 0) +
        (if test (n, (f (List.ofFn x)).take i ++
            (List.ofFn (Function.update y idx (!y idx))).drop i, r) = true
          then (1 : ℚ) else 0) = _
      rw [hd1, hd2]
      cases y idx <;> simp [add_comm]
    have hsum_eq :
        2 * (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          if test (n, (f (List.ofFn x)).take i ++ (List.ofFn y).drop i, r) = true then (1 : ℚ) else 0) =
        ∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          ((if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0) +
           (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => hinner x)
    rw [← hsum_eq]
    field_simp [h2n_ne, h22n_ne]
  -- Compute the average Yao prediction score over all (b0, y)
  let score : Bool × (Fin (2 * n) → Bool) → ℚ := fun p =>
    ((univ.filter fun x : Fin n → Bool =>
      (if test (n, (f (List.ofFn x)).take i ++ p.1 :: (List.ofFn p.2).drop (i + 1), r)
        then p.1 else !p.1) = ((f (List.ofFn x))[i]?.getD false)).card : ℚ) / (2 : ℚ) ^ n
  have havg_score :
      (∑ p : Bool × (Fin (2 * n) → Bool), score p) / (2 * (2 : ℚ) ^ (2 * n)) =
        1 / 2 + (H (i + 1) - H i) := by
    have hsum_p :
        ∑ p : Bool × (Fin (2 * n) → Bool), score p =
        (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          ((if (if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r)
              then false else true) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0) +
           (if (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r)
              then true else false) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0))) /
        (2 : ℚ) ^ n := by
      dsimp only [score]
      rw [← Finset.sum_div]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, ← Finset.sum_boole]
      rw [← Finset.sum_add_distrib]
      trans (∑ y : Fin (2 * n) → Bool, ∑ x : Fin n → Bool,
        ((if (if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r)
            then false else true) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0) +
         (if (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r)
            then true else false) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0)))
      · apply Finset.sum_congr rfl
        intro y _
        rw [add_comm, ← Finset.sum_add_distrib]
      · exact Finset.sum_comm
    have hpt :
        (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          ((if (if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r)
              then false else true) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0) +
           (if (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r)
              then true else false) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0))) =
        (2 : ℚ) ^ n * (2 : ℚ) ^ (2 * n) +
        2 * (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          if test (n, (f (List.ofFn x)).take (i + 1) ++ (List.ofFn y).drop (i + 1), r) = true
          then (1 : ℚ) else 0) -
        (∑ x : Fin n → Bool, ∑ y : Fin (2 * n) → Bool,
          ((if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0) +
           (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0))) := by
      have hterm : ∀ (x : Fin n → Bool) (y : Fin (2 * n) → Bool),
          ((if (if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r)
              then false else true) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0) +
           (if (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r)
              then true else false) = ((f (List.ofFn x))[i]?.getD false) then (1 : ℚ) else 0)) =
          1 + 2 * (if test (n, (f (List.ofFn x)).take (i + 1) ++ (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0) -
          ((if test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0) +
           (if test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r) = true
            then (1 : ℚ) else 0)) := by
        intro x y
        have hfx : (f (List.ofFn x)).length = 2 * n := by rw [hlen, List.length_ofFn]
        have hhy : (List.ofFn y).length = 2 * n := List.length_ofFn
        have hbit : ((f (List.ofFn x))[i]?.getD false) = (f (List.ofFn x))[i]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega)]
          rfl
        have hspl : (f (List.ofFn x)).take (i + 1) ++ (List.ofFn y).drop (i + 1) =
            (f (List.ofFn x)).take i ++ ((f (List.ofFn x))[i]'(by omega)) :: (List.ofFn y).drop (i + 1) :=
          list_take_succ_append_drop (f (List.ofFn x)) (List.ofFn y) i (by omega)
        rw [hbit, hspl]
        have hcond :
            test (n, (f (List.ofFn x)).take i ++ ((f (List.ofFn x))[i]'(by omega)) :: (List.ofFn y).drop (i + 1), r) =
            if (f (List.ofFn x))[i]'(by omega) then
              test (n, (f (List.ofFn x)).take i ++ true :: (List.ofFn y).drop (i + 1), r)
            else
              test (n, (f (List.ofFn x)).take i ++ false :: (List.ofFn y).drop (i + 1), r) := by
          cases (f (List.ofFn x))[i]'(by omega) <;> rfl
        rw [hcond]
        exact yao_pointwise _ _ _
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast
      ring
    rw [hsum_p, hpt, hHi_avg]
    dsimp only [H]
    field_simp [h2n_ne, h22n_ne]
    ring
  -- Pigeonhole over p = (b0, y)
  have hthresh : (1 : ℚ) / (n : ℚ) ^ (k + 2) ≤ 1 / (4 * (n : ℚ) ^ (k + 1)) := by
    have h4n : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn4
    have hpos : (0 : ℚ) < (n : ℚ) ^ (k + 1) := by positivity
    have hle : 4 * (n : ℚ) ^ (k + 1) ≤ (n : ℚ) ^ (k + 2) := by
      rw [pow_succ (n : ℚ) (k + 1)]
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  have hex_p : ∃ p : Bool × (Fin (2 * n) → Bool), score p ≥ 1 / 2 + 1 / (n : ℚ) ^ (k + 2) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ p : Bool × (Fin (2 * n) → Bool), score p <
        ∑ _p : Bool × (Fin (2 * n) → Bool), (1 / 2 + 1 / (n : ℚ) ^ (k + 2)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hall p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    push_cast at hsum_lt
    have hdiv_lt :
        (∑ p : Bool × (Fin (2 * n) → Bool), score p) / (2 * (2 : ℚ) ^ (2 * n)) <
          1 / 2 + 1 / (n : ℚ) ^ (k + 2) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [havg_score] at hdiv_lt
    linarith
  obtain ⟨⟨b0, y⟩, hscore⟩ := hex_p
  refine ⟨i, hi, b0, (List.ofFn y).drop (i + 1), ?_, hscore⟩
  simp only [List.length_drop, List.length_ofFn]
  omega

end OMA.Proof_R4_H1_R1_H2_R2_H1_R2_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2.H3 :=
  OMA.Proof_R4_H1_R1_H2_R2_H1_R2_H3.h3_main
