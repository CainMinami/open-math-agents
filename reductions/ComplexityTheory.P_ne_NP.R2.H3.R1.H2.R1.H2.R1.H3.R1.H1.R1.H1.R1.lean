import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Yao (FOCS 1982) Next-Bit Unpredictability to PRG Indistinguishability Reduction

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1` (existence of a
sub-exponentially secure `8*n → 9*n` NAND PRG with `≤ n^2 / 128` gates fooling `2^(3*n + 1)`-gate
distinguishers within `1 / (32 * 2^n)`) to:
- `H1`: Yao next-bit unpredictability for the same `8*n → 9*n` NAND PRG `g`: for every bit
  position `i < 9*n`, no `2^(3*n + 2)`-gate predictor `P` predicts bit `i` of `g(s)` from its
  first `i` bits with probability exceeding `1/2 + 1 / (288 * n * 2^n)`.
- `H2`: Yao predictor `MultiCircuit` wrapper (`≤ D'.1.length + 3` gates) computing
  `[if run D' (pref ++ b :: r) = [true] then b else !b]` for fixed bit `b` and suffix `r`.

The complete `9*n`-step hybrid telescoping argument and exact Yao next-bit identity
`1/2 + (H (i + 1) - H i) = E_{b, r, s}[1_{P_{b,r}(g(s).take i) = g(s)[i]}]` are proved inline in
`yao_hybrid_bound` and `theorem main`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

private lemma expect_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    (𝔼 a : α, f (e a)) = (𝔼 b : β, f b) := by
  simp only [Finset.expect, Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma expect_prod_eq_iter {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = (𝔼 b : β, 𝔼 a : α, f (a, b)) := by
  simp only [Finset.expect, Finset.card_univ, Fintype.card_prod, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Nat.cast_mul, mul_inv, NNRat.cast_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type_right]
  congr 1; ext b
  congr 1; ext a
  ring

private lemma expect_prod_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℚ) :
    (𝔼 p : α × β, f p.2) = (𝔼 b : β, f b) := by
  rw [expect_prod_eq_iter]
  simp only [Fintype.expect_const]

private lemma expect_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    (𝔼 a : α, 𝔼 b : β, f a b) = (𝔼 b : β, 𝔼 a : α, f a b) := by
  simp only [Finset.expect, Finset.card_univ, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext b
  congr 1; ext a
  ring

private lemma expect_bool (f : Bool → ℚ) : (𝔼 b : Bool, f b) = (f false + f true) / 2 := by
  simp only [Finset.expect, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  ring

private lemma yao_pointwise_id (f : Bool → Bool) (x : Bool) :
    (𝔼 b : Bool, if (if f b = true then b else !b) = x then (1 : ℚ) else 0) =
      1 / 2 + ((if f x = true then (1 : ℚ) else 0) -
        𝔼 b : Bool, if f b = true then (1 : ℚ) else 0) := by
  rw [expect_bool, expect_bool]
  cases x <;> cases hF : f false <;> cases hT : f true <;> norm_num

private lemma yao_hybrid_bound (n : ℕ) (hn : 1 ≤ n)
    (g D' : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ)
    (hg_len : g.2.length = 9 * n)
    (hD'_len : D'.1.length ≤ 2 ^ (3 * n + 1))
    (hg_nb :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      ∀ i < 9 * n, ∀ P : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ,
        P.1.length ≤ 2 ^ (3 * n + 2) →
        (𝔼 s : Fin (8 * n) → Bool,
          if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
          then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n))
    (hWrap :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      ∀ i < 9 * n, ∀ b : Bool, ∀ r : List Bool, r.length = 9 * n - i - 1 →
        ∃ P : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, P.1.length ≤ D'.1.length + 3 ∧
          ∀ pref : List Bool, pref.length = i →
            run P pref = [if run D' (pref ++ b :: r) = [true] then b else !b]) :
    let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := c.1.foldl (fun w gt =>
        w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
      c.2.map (fun i => wires[i]?.getD false)
    (𝔼 s : Fin (8 * n) → Bool, if run D' (run g (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
      (𝔼 y : Fin (9 * n) → Bool, if run D' (List.ofFn y) = [true] then (1 : ℚ) else 0) +
        1 / (32 * (2 : ℚ) ^ n) := by
  intro run
  let score : List Bool → ℚ := fun z => if run D' z = [true] then (1 : ℚ) else 0
  let H : ℕ → ℚ := fun k =>
    𝔼 s : Fin (8 * n) → Bool, 𝔼 y : Fin (9 * n) → Bool,
      score ((run g (List.ofFn s)).take k ++ (List.ofFn y).drop k)
  have hrun_len : ∀ s : Fin (8 * n) → Bool, (run g (List.ofFn s)).length = 9 * n := by
    intro s; simp [run, hg_len]
  have hH0 : H 0 = 𝔼 y : Fin (9 * n) → Bool, score (List.ofFn y) := by
    simp only [H, List.take_zero, List.drop_zero, List.nil_append, Fintype.expect_const]
  have hH9n : H (9 * n) = 𝔼 s : Fin (8 * n) → Bool, score (run g (List.ofFn s)) := by
    dsimp only [H]
    have hpt : ∀ s : Fin (8 * n) → Bool,
        (𝔼 y : Fin (9 * n) → Bool,
          score ((run g (List.ofFn s)).take (9 * n) ++ (List.ofFn y).drop (9 * n))) =
        score (run g (List.ofFn s)) := by
      intro s
      have hs : (run g (List.ofFn s)).take (9 * n) = run g (List.ofFn s) :=
        List.take_of_length_le (le_of_eq (hrun_len s))
      have hy : ∀ y : Fin (9 * n) → Bool, (List.ofFn y).drop (9 * n) = [] := by
        intro y; exact List.drop_eq_nil_of_le (by simp)
      simp_rw [hs, hy, List.append_nil]
      exact Fintype.expect_const _
    simp_rw [hpt]
  have hStep : ∀ i < 9 * n, H (i + 1) - H i ≤ 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
    intro i hi
    let eSplit : ((Fin i → Bool) × Bool × (Fin (9 * n - i - 1) → Bool)) ≃ (Fin (9 * n) → Bool) := {
      toFun := fun p k =>
        if h1 : k.1 < i then p.1 ⟨k.1, h1⟩
        else if h2 : k.1 = i then p.2.1
        else p.2.2 ⟨k.1 - i - 1, by omega⟩
      invFun := fun y =>
        (fun j => y ⟨j.1, by omega⟩, y ⟨i, hi⟩, fun j => y ⟨i + 1 + j.1, by omega⟩)
      left_inv := by
        rintro ⟨u, b, r⟩
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · funext j; simp [j.2]
        · simp
        · funext j
          have h1 : ¬ (i + 1 + j.1 < i) := by omega
          have h2 : i + 1 + j.1 ≠ i := by omega
          simp only [dif_neg h1, dif_neg h2]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := by
        intro y; funext k
        by_cases h1 : k.1 < i
        · simp [h1]
        · by_cases h2 : k.1 = i
          · simp only [dif_neg h1, dif_pos h2]; congr 1; exact Fin.ext h2.symm
          · simp only [dif_neg h1, dif_neg h2]; congr 1; apply Fin.ext; dsimp; omega
    }
    have hdrop_i : ∀ (u : Fin i → Bool) (b : Bool) (r : Fin (9 * n - i - 1) → Bool),
        (List.ofFn (eSplit (u, b, r))).drop i = b :: List.ofFn r := by
      intro u b r
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_drop]
      cases j with
      | zero =>
        simp only [add_zero, List.getElem?_cons_zero, List.getElem?_ofFn, dif_pos hi]
        dsimp only [eSplit]
        simp
      | succ j =>
        simp only [List.getElem?_cons_succ]
        by_cases hj : j < 9 * n - i - 1
        · have hk : i + (j + 1) < 9 * n := by omega
          rw [List.getElem?_ofFn, dif_pos hk, List.getElem?_ofFn, dif_pos hj]
          simp only [eSplit, Equiv.coe_fn_mk]
          rw [dif_neg (by omega), dif_neg (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
        · rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega),
            List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]
    have hdrop_succ : ∀ (u : Fin i → Bool) (b : Bool) (r : Fin (9 * n - i - 1) → Bool),
        (List.ofFn (eSplit (u, b, r))).drop (i + 1) = List.ofFn r := by
      intro u b r
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_drop]
      by_cases hj : j < 9 * n - i - 1
      · have hk : i + 1 + j < 9 * n := by omega
        rw [List.getElem?_ofFn, dif_pos hk, List.getElem?_ofFn, dif_pos hj]
        simp only [eSplit, Equiv.coe_fn_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 2; apply Fin.ext; dsimp; omega
      · rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega),
          List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]
    have hHi1 : H (i + 1) =
        𝔼 s : Fin (8 * n) → Bool, 𝔼 r : Fin (9 * n - i - 1) → Bool,
          score ((run g (List.ofFn s)).take i ++
            (run g (List.ofFn s))[i]?.getD false :: List.ofFn r) := by
      dsimp only [H]
      congr 1; ext s
      rw [← expect_equiv eSplit]
      have hlen : i < (run g (List.ofFn s)).length := by rw [hrun_len s]; exact hi
      have htake : (run g (List.ofFn s)).take (i + 1) =
          (run g (List.ofFn s)).take i ++ [(run g (List.ofFn s))[i]?.getD false] := by
        rw [List.take_succ_eq_append_getElem hlen, List.getElem?_eq_getElem hlen, Option.getD_some]
      have hpt : ∀ p : (Fin i → Bool) × Bool × (Fin (9 * n - i - 1) → Bool),
          score ((run g (List.ofFn s)).take (i + 1) ++ (List.ofFn (eSplit p)).drop (i + 1)) =
          score ((run g (List.ofFn s)).take i ++
            (run g (List.ofFn s))[i]?.getD false :: List.ofFn p.2.2) := by
        rintro ⟨u, b, r⟩
        rw [htake, hdrop_succ u b r, List.append_assoc, List.singleton_append]
      simp_rw [hpt]
      rw [expect_prod_snd (α := Fin i → Bool) (f := fun q : Bool × (Fin (9 * n - i - 1) → Bool) =>
        score ((run g (List.ofFn s)).take i ++
          (run g (List.ofFn s))[i]?.getD false :: List.ofFn q.2))]
      exact expect_prod_snd (α := Bool) (f := fun r : Fin (9 * n - i - 1) → Bool =>
        score ((run g (List.ofFn s)).take i ++
          (run g (List.ofFn s))[i]?.getD false :: List.ofFn r))
    have hHi : H i =
        𝔼 s : Fin (8 * n) → Bool, 𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 b : Bool,
          score ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) := by
      dsimp only [H]
      congr 1; ext s
      rw [← expect_equiv eSplit]
      have hpt : ∀ p : (Fin i → Bool) × Bool × (Fin (9 * n - i - 1) → Bool),
          score ((run g (List.ofFn s)).take i ++ (List.ofFn (eSplit p)).drop i) =
          score ((run g (List.ofFn s)).take i ++ p.2.1 :: List.ofFn p.2.2) := by
        rintro ⟨u, b, r⟩
        rw [hdrop_i u b r]
      simp_rw [hpt]
      rw [expect_prod_snd (α := Fin i → Bool) (f := fun q : Bool × (Fin (9 * n - i - 1) → Bool) =>
        score ((run g (List.ofFn s)).take i ++ q.1 :: List.ofFn q.2))]
      exact expect_prod_eq_iter (fun q : Bool × (Fin (9 * n - i - 1) → Bool) =>
        score ((run g (List.ofFn s)).take i ++ q.1 :: List.ofFn q.2))
    have hYaoEq :
        1 / 2 + (H (i + 1) - H i) =
          𝔼 b : Bool, 𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 s : Fin (8 * n) → Bool,
            if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
                then b else !b) = (run g (List.ofFn s))[i]?.getD false
            then (1 : ℚ) else 0 := by
      rw [hHi1, hHi]
      rw [← Finset.expect_sub_distrib, ← Fintype.expect_const (ι := Fin (8 * n) → Bool) ((1 : ℚ) / 2),
        ← Finset.expect_add_distrib]
      have hinner : ∀ s : Fin (8 * n) → Bool,
          (1 : ℚ) / 2 +
            ((𝔼 r : Fin (9 * n - i - 1) → Bool,
                score ((run g (List.ofFn s)).take i ++
                  (run g (List.ofFn s))[i]?.getD false :: List.ofFn r)) -
             (𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 b : Bool,
                score ((run g (List.ofFn s)).take i ++ b :: List.ofFn r))) =
          𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 b : Bool,
            if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
                then b else !b) = (run g (List.ofFn s))[i]?.getD false
            then (1 : ℚ) else 0 := by
        intro s
        rw [← Finset.expect_sub_distrib,
          ← Fintype.expect_const (ι := Fin (9 * n - i - 1) → Bool) ((1 : ℚ) / 2),
          ← Finset.expect_add_distrib]
        congr 1; ext r
        have hpw := yao_pointwise_id
          (fun b => decide (run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]))
          ((run g (List.ofFn s))[i]?.getD false)
        simpa [score, decide_eq_true_eq] using hpw.symm
      simp_rw [hinner]
      rw [expect_comm (α := Fin (8 * n) → Bool) (β := Fin (9 * n - i - 1) → Bool)]
      conv_lhs =>
        arg 2; ext r
        rw [expect_comm (α := Fin (8 * n) → Bool) (β := Bool)]
      exact expect_comm (α := Fin (9 * n - i - 1) → Bool) (β := Bool) _
    have hBound :
        (𝔼 b : Bool, 𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 s : Fin (8 * n) → Bool,
          if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
              then b else !b) = (run g (List.ofFn s))[i]?.getD false
          then (1 : ℚ) else 0) ≤
        1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
      have hbr : ∀ (b : Bool) (r : Fin (9 * n - i - 1) → Bool),
          (𝔼 s : Fin (8 * n) → Bool,
            if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
                then b else !b) = (run g (List.ofFn s))[i]?.getD false
            then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
        intro b r
        obtain ⟨P, hPlen, hPeq⟩ := hWrap i hi b (List.ofFn r) (by simp)
        have hPlen2 : P.1.length ≤ 2 ^ (3 * n + 2) := by
          have hpow4 : 2 ^ 4 ≤ 2 ^ (3 * n + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow2 : 2 ^ (3 * n + 2) = 2 ^ (3 * n + 1) + 2 ^ (3 * n + 1) := by
            rw [pow_succ, mul_two]
          omega
        have hnb : (𝔼 s : Fin (8 * n) → Bool,
            if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
            then (1 : ℚ) else 0) ≤
            1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := hg_nb i hi P hPlen2
        have hcongr : ∀ s : Fin (8 * n) → Bool,
            (if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
                 then b else !b) = (run g (List.ofFn s))[i]?.getD false
             then (1 : ℚ) else 0) =
            (if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
             then (1 : ℚ) else 0) := by
          intro s
          have hplen : ((run g (List.ofFn s)).take i).length = i := by
            rw [List.length_take, hrun_len s, Nat.min_eq_left (le_of_lt hi)]
          have hPeq_s : run P ((run g (List.ofFn s)).take i) =
              [if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
               then b else !b] := hPeq _ hplen
          simp only [hPeq_s, List.singleton_inj]
        simp_rw [hcongr]
        exact hnb
      have hr : ∀ b : Bool,
          (𝔼 r : Fin (9 * n - i - 1) → Bool, 𝔼 s : Fin (8 * n) → Bool,
            if (if run D' ((run g (List.ofFn s)).take i ++ b :: List.ofFn r) = [true]
                then b else !b) = (run g (List.ofFn s))[i]?.getD false
            then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
        intro b
        calc _ ≤ 𝔼 _r : Fin (9 * n - i - 1) → Bool,
              (1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) :=
              Finset.expect_le_expect (fun r _ => hbr b r)
          _ = 1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := Fintype.expect_const _
      calc _ ≤ 𝔼 _b : Bool, (1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) :=
            Finset.expect_le_expect (fun b _ => hr b)
        _ = 1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := Fintype.expect_const _
    rw [← hYaoEq] at hBound
    linarith
  have htel : ∀ m, H m - H 0 = ∑ i ∈ Finset.range m, (H (i + 1) - H i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum : H (9 * n) - H 0 ≤ ((9 * n : ℕ) : ℚ) * (1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) := by
    rw [htel (9 * n)]
    calc ∑ i ∈ Finset.range (9 * n), (H (i + 1) - H i)
        ≤ ∑ _i ∈ Finset.range (9 * n), (1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) :=
          Finset.sum_le_sum (fun i hi => hStep i (Finset.mem_range.mp hi))
      _ = ((9 * n : ℕ) : ℚ) * (1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have heps : ((9 * n : ℕ) : ℚ) * (1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) =
      1 / (32 * (2 : ℚ) ^ n) := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h20 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    field_simp [hn0, h20]
    ring
  rw [heps, hH0, hH9n] at hsum
  linarith

/-- Yao next-bit unpredictability for an `8*n → 9*n` NAND pseudorandom generator (`≤ n^2 / 128`
gates): no `2^(3*n + 2)`-gate predictor predicts bit `i < 9*n` from its `i`-bit prefix with
probability exceeding `1/2 + 1 / (288 * n * 2^n)`. -/
def H1 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w gt =>
      w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  ∀ N : ℕ, ∃ n ≥ N, ∃ g : MultiCircuit,
    isNand (8 * n) g ∧ g.2.length = 9 * n ∧ 128 * g.1.length ≤ n ^ 2 ∧
    ∀ i < 9 * n, ∀ P : MultiCircuit, P.1.length ≤ 2 ^ (3 * n + 2) →
      (𝔼 s : Fin (8 * n) → Bool,
        if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
        then (1 : ℚ) else 0) ≤
        1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)

/-- Compiling a Yao next-bit predictor `MultiCircuit` of size `≤ D'.1.length + 3` from any
distinguisher `D'`, bit position `i < 9*n`, fixed bit `b`, and suffix `r` of length `9*n - i - 1`. -/
def H2 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w gt =>
      w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  ∀ n ≥ 1, ∀ D' : MultiCircuit, ∀ i < 9 * n, ∀ b : Bool, ∀ r : List Bool,
    r.length = 9 * n - i - 1 →
    ∃ P : MultiCircuit, P.1.length ≤ D'.1.length + 3 ∧
      ∀ pref : List Bool, pref.length = i →
        run P pref = [if run D' (pref ++ b :: r) = [true] then b else !b]

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro hNB hWrap N
  obtain ⟨n, hn, g, hgnand, hglen, hgsize, hgnb⟩ := hNB (max N 1)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, hnN, g, hgnand, hglen, hgsize, fun D' hD'len => ?_⟩
  exact yao_hybrid_bound n hn1 g D' hglen hD'len hgnb (hWrap n hn1 D')

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
