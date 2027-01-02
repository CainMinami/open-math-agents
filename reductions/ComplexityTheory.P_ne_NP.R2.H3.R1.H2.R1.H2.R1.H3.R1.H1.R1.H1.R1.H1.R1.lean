import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Blum-Micali (1982) / Goldreich Permutation + Simultaneous Hard-Core Bits Reduction

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1` (Yao next-bit
unpredictability of an `8*n → 9*n` NAND PRG with `≤ n^2 / 128` gates against `2^(3*n + 2)`-gate
predictors) to:
- `H1`: existence of an `8*n → 8*n` NAND bijection `f` (`≤ n^2 / 256` gates) together with `n`
  simultaneous hard-core bits `B : {0,1}^(8*n) → {0,1}^n` (`≤ n^2 / 256` gates).
- `H2`: parallel NAND `MultiCircuit` concatenation compiler `g(x) = f(x) ++ B(x)`.

For `i < 8*n`, `main` proves next-bit unpredictability unconditionally from `Function.Bijective f`
via information-theoretic uniformity (`≤ 1/2`); for `8*n ≤ i < 9*n`, `main` splices `H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

private lemma expect_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    (𝔼 a : α, f (e a)) = (𝔼 b : β, f b) := by
  simp only [Finset.expect, Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma expect_prod_eq_iter_left {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = (𝔼 a : α, 𝔼 b : β, f (a, b)) := by
  simp only [Finset.expect, Finset.card_univ, Fintype.card_prod, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Nat.cast_mul, mul_inv, NNRat.cast_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  congr 1; ext a
  congr 1; ext b
  ring

private lemma expect_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℚ) :
    (𝔼 p : α × β, f p.1) = (𝔼 a : α, f a) := by
  rw [expect_prod_eq_iter_left]
  simp only [Fintype.expect_const]

private lemma expect_bool (f : Bool → ℚ) : (𝔼 b : Bool, f b) = (f false + f true) / 2 := by
  simp only [Finset.expect, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  ring

private lemma expect_singleton_le_half (out : List Bool) :
    (𝔼 b : Bool, if out = [b] then (1 : ℚ) else 0) ≤ 1 / 2 := by
  rw [expect_bool]
  rcases out with _ | ⟨c, rest⟩
  · norm_num
  · cases rest with
    | nil => cases c <;> norm_num
    | cons _ _ => simp

private lemma uniform_prefix_nextbit_le_half (m i : ℕ) (hi : i < m) (F : List Bool → List Bool) :
    (𝔼 y : Fin m → Bool,
      if F ((List.ofFn y).take i) = [(List.ofFn y)[i]?.getD false] then (1 : ℚ) else 0) ≤ 1 / 2 := by
  let eSplit : ((Fin i → Bool) × Bool × (Fin (m - i - 1) → Bool)) ≃ (Fin m → Bool) := {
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
  rw [← expect_equiv eSplit]
  have htake : ∀ (u : Fin i → Bool) (b : Bool) (r : Fin (m - i - 1) → Bool),
      (List.ofFn (eSplit (u, b, r))).take i = List.ofFn u := by
    intro u b r
    apply List.ext_getElem?
    intro j
    by_cases hj : j < i
    · rw [List.getElem?_take_of_lt hj, List.getElem?_ofFn, dif_pos (by omega),
        List.getElem?_ofFn, dif_pos hj]
      simp [eSplit, hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hbit : ∀ (u : Fin i → Bool) (b : Bool) (r : Fin (m - i - 1) → Bool),
      (List.ofFn (eSplit (u, b, r)))[i]?.getD false = b := by
    intro u b r
    rw [List.getElem?_ofFn, dif_pos hi]
    simp [eSplit]
  have hpt : ∀ p : (Fin i → Bool) × Bool × (Fin (m - i - 1) → Bool),
      (if F ((List.ofFn (eSplit p)).take i) = [(List.ofFn (eSplit p))[i]?.getD false]
       then (1 : ℚ) else 0) =
      (if F (List.ofFn p.1) = [p.2.1] then (1 : ℚ) else 0) := by
    rintro ⟨u, b, r⟩
    rw [htake u b r, hbit u b r]
  simp_rw [hpt]
  rw [expect_prod_eq_iter_left]
  have hinner : ∀ u : Fin i → Bool,
      (𝔼 q : Bool × (Fin (m - i - 1) → Bool), if F (List.ofFn u) = [q.1] then (1 : ℚ) else 0) ≤
        1 / 2 := by
    intro u
    rw [expect_prod_fst (β := Fin (m - i - 1) → Bool)
      (f := fun b : Bool => if F (List.ofFn u) = [b] then (1 : ℚ) else 0)]
    exact expect_singleton_le_half (F (List.ofFn u))
  calc (𝔼 u : Fin i → Bool, 𝔼 q : Bool × (Fin (m - i - 1) → Bool),
          if F (List.ofFn u) = [q.1] then (1 : ℚ) else 0)
      ≤ 𝔼 _u : Fin i → Bool, ((1 : ℚ) / 2) := Finset.expect_le_expect (fun u _ => hinner u)
    _ = 1 / 2 := Fintype.expect_const _

private lemma owp_hc_nb_bound (n : ℕ)
    (f B g : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ)
    (hf_len : f.2.length = 8 * n)
    (hf_bij :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      Function.Bijective (fun s : Fin (8 * n) → Bool =>
        fun k : Fin (8 * n) => (run f (List.ofFn s))[k.1]?.getD false))
    (hB_hc :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      ∀ j < n, ∀ P : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ,
        P.1.length ≤ 2 ^ (3 * n + 2) →
        (𝔼 s : Fin (8 * n) → Bool,
          if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
             [(run B (List.ofFn s))[j]?.getD false]
          then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n))
    (hg_eq :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      ∀ x : List Bool, x.length = 8 * n → run g x = run f x ++ run B x) :
    let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := c.1.foldl (fun w gt =>
        w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
      c.2.map (fun i => wires[i]?.getD false)
    ∀ i < 9 * n, ∀ P : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ,
      P.1.length ≤ 2 ^ (3 * n + 2) →
      (𝔼 s : Fin (8 * n) → Bool,
        if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
        then (1 : ℚ) else 0) ≤
        1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
  intro run i hi P hPlen
  have hf_run_len : ∀ s : Fin (8 * n) → Bool, (run f (List.ofFn s)).length = 8 * n := by
    intro s; simp [run, hf_len]
  have hg_s : ∀ s : Fin (8 * n) → Bool,
      run g (List.ofFn s) = run f (List.ofFn s) ++ run B (List.ofFn s) := by
    intro s; exact hg_eq (List.ofFn s) (by simp)
  by_cases hlt : i < 8 * n
  · let eF : (Fin (8 * n) → Bool) ≃ (Fin (8 * n) → Bool) := Equiv.ofBijective _ hf_bij
    have hofFn_eF : ∀ s : Fin (8 * n) → Bool, List.ofFn (eF s) = run f (List.ofFn s) := by
      intro s
      apply List.ext_getElem?
      intro u
      by_cases hu : u < 8 * n
      · rw [List.getElem?_ofFn, dif_pos hu]
        have hlen : u < (run f (List.ofFn s)).length := by rw [hf_run_len s]; exact hu
        rw [List.getElem?_eq_getElem hlen]
        change some ((run f (List.ofFn s))[u]?.getD false) = _
        simp [List.getElem?_eq_getElem hlen]
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by rw [hf_run_len s]; omega)]
    have hcongr : ∀ s : Fin (8 * n) → Bool,
        (if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
         then (1 : ℚ) else 0) =
        (if run P ((List.ofFn (eF s)).take i) = [(List.ofFn (eF s))[i]?.getD false]
         then (1 : ℚ) else 0) := by
      intro s
      rw [hg_s s, List.take_append_of_le_length (by rw [hf_run_len s]; omega),
        List.getElem?_append_left (by rw [hf_run_len s]; exact hlt), hofFn_eF s]
    simp_rw [hcongr]
    rw [expect_equiv eF (fun y =>
      if run P ((List.ofFn y).take i) = [(List.ofFn y)[i]?.getD false] then (1 : ℚ) else 0)]
    have hhalf := uniform_prefix_nextbit_le_half (8 * n) i hlt (run P)
    have hnonneg : (0 : ℚ) ≤ 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by positivity
    linarith
  · let j := i - 8 * n
    have hj : j < n := by omega
    have hcongr : ∀ s : Fin (8 * n) → Bool,
        (if run P ((run g (List.ofFn s)).take i) = [(run g (List.ofFn s))[i]?.getD false]
         then (1 : ℚ) else 0) =
        (if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
            [(run B (List.ofFn s))[j]?.getD false]
         then (1 : ℚ) else 0) := by
      intro s
      rw [hg_s s, List.take_append, List.take_of_length_le (by rw [hf_run_len s]; omega),
        hf_run_len s, List.getElem?_append_right (by rw [hf_run_len s]; omega), hf_run_len s]
    simp_rw [hcongr]
    exact hB_hc j hj P hPlen

/-- Existence of a sub-exponentially secure `8*n → 8*n` NAND permutation `f` (`≤ n^2 / 256` gates)
together with `n` simultaneous hard-core bits `B : {0,1}^(8*n) → {0,1}^n` (`≤ n^2 / 256` gates):
given `f(s)` and the first `j < n` bits of `B(s)`, no `2^(3*n + 2)`-gate predictor predicts
`B(s)[j]` with probability exceeding `1/2 + 1 / (288 * n * 2^n)`. -/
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
  ∀ N : ℕ, ∃ n ≥ N, ∃ f B : MultiCircuit,
    isNand (8 * n) f ∧ f.2.length = 8 * n ∧ 256 * f.1.length ≤ n ^ 2 ∧
    Function.Bijective (fun s : Fin (8 * n) → Bool =>
      fun k : Fin (8 * n) => (run f (List.ofFn s))[k.1]?.getD false) ∧
    isNand (8 * n) B ∧ B.2.length = n ∧ 256 * B.1.length ≤ n ^ 2 ∧
    ∀ j < n, ∀ P : MultiCircuit, P.1.length ≤ 2 ^ (3 * n + 2) →
      (𝔼 s : Fin (8 * n) → Bool,
        if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
           [(run B (List.ofFn s))[j]?.getD false]
        then (1 : ℚ) else 0) ≤
        1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)

/-- Parallel NAND `MultiCircuit` concatenation compiler: given valid `8*n`-input NAND circuits
`f` (`8*n` outputs) and `B` (`n` outputs), builds a valid `8*n`-input NAND circuit `g` of size
`f.1.length + B.1.length` computing `run f x ++ run B x`. -/
def H2 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w gt =>
      w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  ∀ n : ℕ, ∀ f B : MultiCircuit,
    isNand (8 * n) f → f.2.length = 8 * n →
    isNand (8 * n) B → B.2.length = n →
    ∃ g : MultiCircuit,
      isNand (8 * n) g ∧ g.2.length = 9 * n ∧ g.1.length = f.1.length + B.1.length ∧
      ∀ x : List Bool, x.length = 8 * n → run g x = run f x ++ run B x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hOWP hCat N
  obtain ⟨n, hn, f, B, hfnand, hflen, hfsize, hfbij, hBnand, hBlen, hBsize, hBhc⟩ := hOWP N
  obtain ⟨g, hgnand, hglen, hgsize, hgeq⟩ := hCat n f B hfnand hflen hBnand hBlen
  refine ⟨n, hn, g, hgnand, hglen, by omega, ?_⟩
  exact owp_hc_nb_bound n f B g hflen hfbij hBhc hgeq

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
