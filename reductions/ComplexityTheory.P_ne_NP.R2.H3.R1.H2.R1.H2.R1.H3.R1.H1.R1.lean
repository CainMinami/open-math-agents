import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Blum-Micali (1984) / Yao (1982) 8-Step PRG Stretch Expansion Reduction

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H1` (existence of a sub-exponentially
secure length-doubling `8*n → 16*n` NAND PRG with `≤ n^2 / 16` gates fooling `2^(3*n)`-gate circuits
within `1 / (4 * 2^n)`) to:
- `H1`: existence of a sub-exponentially secure `1/8`-stretch `8*n → 9*n` NAND PRG with `≤ n^2 / 128`
  gates fooling `2^(3*n + 1)`-gate circuits within `1 / (32 * 2^n)`.
- `H2`: 8-fold Blum-Micali `MultiCircuit` iteration (`isNand`, `16*n` outputs, `≤ n^2 / 16` gates).
- `H3`: single-step hybrid `MultiCircuit` wrapper (`≤ 2^(3*n + 1)` gates).

The complete 8-step telescoping hybrid argument (`8 * 1/(32 * 2^n) = 1/(4 * 2^n)`) is proved inline
in `bm_hybrid_bound` and `theorem main`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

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

private lemma expect_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℚ) :
    (𝔼 p : α × β, f p.1) = (𝔼 a : α, f a) := by
  rw [expect_prod_eq_iter]
  simp only [Fintype.expect_const]

private lemma expect_prod_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℚ) :
    (𝔼 p : α × β, f p.2) = (𝔼 b : β, f b) := by
  rw [expect_prod_eq_iter]
  simp only [Fintype.expect_const]

private lemma expect_prod_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f g : α × β → ℚ) (c : ℚ)
    (h : ∀ b : β, (𝔼 a : α, f (a, b)) ≤ (𝔼 a : α, g (a, b)) + c) :
    (𝔼 p : α × β, f p) ≤ (𝔼 p : α × β, g p) + c := by
  rw [expect_prod_eq_iter f, expect_prod_eq_iter g]
  have h1 : (𝔼 b : β, 𝔼 a : α, f (a, b)) ≤ 𝔼 b : β, ((𝔼 a : α, g (a, b)) + c) :=
    Finset.expect_le_expect (fun b _ => h b)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h1
  exact h1

private lemma bm_hybrid_bound (n : ℕ)
    (g G D : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ)
    (hg_len : g.2.length = 9 * n)
    (hG_eq :
      let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := C.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        C.2.map (fun i => wires[i]?.getD false)
      let bmIter : ℕ → List Bool → List Bool :=
        Nat.rec (fun st => st)
          (fun _ rec st => let out := run g st; out.take n ++ rec (out.drop n))
      ∀ x : List Bool, x.length = 8 * n → run G x = bmIter 8 x)
    (hg_sec :
      let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := C.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        C.2.map (fun i => wires[i]?.getD false)
      ∀ D' : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, D'.1.length ≤ 2 ^ (3 * n + 1) →
        (𝔼 s : Fin (8 * n) → Bool, if run D' (run g (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
          (𝔼 y : Fin (9 * n) → Bool, if run D' (List.ofFn y) = [true] then (1 : ℚ) else 0) +
            1 / (32 * (2 : ℚ) ^ n))
    (hWrap :
      let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := C.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        C.2.map (fun i => wires[i]?.getD false)
      let bmIter : ℕ → List Bool → List Bool :=
        Nat.rec (fun st => st)
          (fun _ rec st => let out := run g st; out.take n ++ rec (out.drop n))
      ∀ t < 8, ∀ pref : List Bool, pref.length = t * n →
        ∃ D' : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, D'.1.length ≤ 2 ^ (3 * n + 1) ∧
          ∀ y : List Bool, y.length = 9 * n →
            run D' y = run D (pref ++ y.take n ++ bmIter (7 - t) (y.drop n))) :
    let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := C.1.foldl (fun w gt =>
        w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
      C.2.map (fun i => wires[i]?.getD false)
    (𝔼 s : Fin (8 * n) → Bool, if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
      (𝔼 y : Fin (16 * n) → Bool, if run D (List.ofFn y) = [true] then (1 : ℚ) else 0) +
        1 / (4 * (2 : ℚ) ^ n) := by
  intro run
  let bmIter : ℕ → List Bool → List Bool :=
    Nat.rec (fun st => st)
      (fun _ rec st => let out := run g st; out.take n ++ rec (out.drop n))
  let S := Fin (8 * n) → Bool
  let score : List Bool → ℚ := fun tbl => if run D tbl = [true] then 1 else 0
  let eps : ℚ := 1 / (32 * (2 : ℚ) ^ n)
  let Htbl (t : ℕ) (p : S × S) : List Bool :=
    (List.ofFn p.1).take (t * n) ++ bmIter (8 - t) (List.ofFn p.2)
  have hStep : ∀ t < 8,
      (𝔼 p : S × S, score (Htbl t p)) ≤ (𝔼 p : S × S, score (Htbl (t + 1) p)) + eps := by
    intro t ht
    -- Split p = (u, v) into ((mid, v), (pref, suff)) where mid = u[t*n .. (t+1)*n-1]
    let A := (Fin n → Bool) × S
    let B := (Fin (t * n) → Bool) × (Fin ((7 - t) * n) → Bool)
    let eSplit : (S × S) ≃ (A × B) :=
      { toFun := fun p =>
          (((fun i => p.1 ⟨t * n + i.val, by have := i.isLt; nlinarith⟩), p.2),
           ((fun i => p.1 ⟨i.val, by have := i.isLt; nlinarith⟩),
            (fun i => p.1 ⟨(t + 1) * n + i.val, by
              have := i.isLt; have : (t + 1) * n + (7 - t) * n = 8 * n := by
                rw [← add_mul]; congr 1; omega
              omega⟩)))
        invFun := fun q =>
          ((fun k =>
             if h1 : k.val < t * n then q.2.1 ⟨k.val, h1⟩
             else if h2 : k.val < (t + 1) * n then q.1.1 ⟨k.val - t * n, by
               have : (t + 1) * n = t * n + n := by ring
               omega⟩
             else q.2.2 ⟨k.val - (t + 1) * n, by
               have hk := k.isLt
               have : (t + 1) * n + (7 - t) * n = 8 * n := by
                 rw [← add_mul]; congr 1; omega
               omega⟩),
           q.1.2)
        left_inv := fun ⟨u, v⟩ => by
          ext k
          · by_cases h1 : k.val < t * n
            · simp [h1]
            · by_cases h2 : k.val < (t + 1) * n
              · simp [h1, h2, show t * n + (k.val - t * n) = k.val by omega]
              · simp [h1, h2, show (t + 1) * n + (k.val - (t + 1) * n) = k.val by omega]
          · rfl
        right_inv := fun ⟨⟨mid, v⟩, ⟨pref, suff⟩⟩ => by
          ext i
          · have h1 : ¬ (t * n + i.val < t * n) := by omega
            have h2 : t * n + i.val < (t + 1) * n := by have := i.isLt; nlinarith
            simp [h1, h2]
          · rfl
          · simp [i.isLt]
          · have h1 : ¬ ((t + 1) * n + i.val < t * n) := by nlinarith
            have h2 : ¬ ((t + 1) * n + i.val < (t + 1) * n) := by omega
            simp [h1, h2] }
    rw [← expect_equiv eSplit.symm, ← expect_equiv eSplit.symm]
    apply expect_prod_le
    intro ⟨prefFn, suffFn⟩
    let pref : List Bool := List.ofFn prefFn
    have hpref_len : pref.length = t * n := by simp [pref]
    obtain ⟨D', hD'len, hD'spec⟩ := hWrap t ht pref hpref_len
    have hTake_t : ∀ a : A, (List.ofFn (eSplit.symm (a, (prefFn, suffFn))).1).take (t * n) = pref := by
      intro ⟨mid, v⟩
      apply List.ext_getElem?
      intro i
      by_cases hi : i < t * n
      · rw [List.getElem?_take_of_lt hi]
        have hi8 : i < 8 * n := by nlinarith
        simp only [List.getElem?_ofFn, hi, hi8, ↓reduceDIte, pref]
        change some (if h1 : i < t * n then prefFn ⟨i, h1⟩ else _) = some (prefFn ⟨i, hi⟩)
        rw [dif_pos hi]
      · rw [List.getElem?_eq_none (by simp [Nat.min_eq_left (show t * n ≤ 8 * n by nlinarith)]; omega),
          List.getElem?_eq_none (by simp [pref]; omega)]
    have hTake_t1 : ∀ a : A,
        (List.ofFn (eSplit.symm (a, (prefFn, suffFn))).1).take ((t + 1) * n) = pref ++ List.ofFn a.1 := by
      intro ⟨mid, v⟩
      apply List.ext_getElem?
      intro i
      by_cases hi : i < (t + 1) * n
      · rw [List.getElem?_take_of_lt hi]
        have hi8 : i < 8 * n := by nlinarith
        simp only [List.getElem?_ofFn, hi8, ↓reduceDIte]
        change some (if h1 : i < t * n then prefFn ⟨i, h1⟩
          else if h2 : i < (t + 1) * n then mid ⟨i - t * n, _⟩ else _) = _
        by_cases h1 : i < t * n
        · rw [dif_pos h1, List.getElem?_append_left (by simp [pref]; omega)]
          simp [pref, h1]
        · rw [dif_neg h1, dif_pos hi, List.getElem?_append_right (by simp [pref]; omega), hpref_len]
          have hsub : i - t * n < n := by
            have hmul : (t + 1) * n = t * n + n := by ring
            omega
          simp [hsub]
      · rw [List.getElem?_eq_none (by simp [Nat.min_eq_left (show (t + 1) * n ≤ 8 * n by nlinarith)]; omega),
          List.getElem?_eq_none (by
            simp [pref]
            have hmul : (t + 1) * n = t * n + n := by ring
            omega)]
    have hLHS_pt : ∀ a : A,
        score (Htbl t (eSplit.symm (a, (prefFn, suffFn)))) =
          (if run D' (run g (List.ofFn a.2)) = [true] then (1 : ℚ) else 0) := by
      intro a
      have hg_out_len : (run g (List.ofFn a.2)).length = 9 * n := by simp [run, hg_len]
      have hspec := hD'spec (run g (List.ofFn a.2)) hg_out_len
      change run D' (run g (List.ofFn a.2)) =
        run D (pref ++ (run g (List.ofFn a.2)).take n ++ bmIter (7 - t) ((run g (List.ofFn a.2)).drop n)) at hspec
      have h8t : 8 - t = (7 - t) + 1 := by omega
      have heq : Htbl t (eSplit.symm (a, (prefFn, suffFn))) =
          pref ++ (run g (List.ofFn a.2)).take n ++ bmIter (7 - t) ((run g (List.ofFn a.2)).drop n) := by
        dsimp only [Htbl]
        rw [hTake_t a, show (eSplit.symm (a, (prefFn, suffFn))).2 = a.2 from rfl, h8t]
        simp [bmIter, List.append_assoc]
      dsimp only [score]
      rw [heq, ← hspec]
    let ePair9 : A ≃ (Fin (9 * n) → Bool) :=
      { toFun := fun a k =>
          if h : k.val < n then a.1 ⟨k.val, h⟩ else a.2 ⟨k.val - n, by have := k.isLt; omega⟩
        invFun := fun y =>
          (fun i => y ⟨i.val, by have := i.isLt; omega⟩,
           fun i => y ⟨n + i.val, by have := i.isLt; omega⟩)
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [i.isLt]
          · simp [show ¬ (n + i.val < n) by omega]
        right_inv := fun y => by
          funext k
          by_cases h : k.val < n
          · simp [h]
          · simp [h, show n + (k.val - n) = k.val by omega] }
    have hRHS_pt : ∀ a : A,
        score (Htbl (t + 1) (eSplit.symm (a, (prefFn, suffFn)))) =
          (if run D' (List.ofFn (ePair9 a)) = [true] then (1 : ℚ) else 0) := by
      intro a
      let y : List Bool := List.ofFn (ePair9 a)
      have hy_len : y.length = 9 * n := by simp [y]
      have hy_eq : y = List.ofFn a.1 ++ List.ofFn a.2 := by
        apply List.ext_getElem?
        intro i
        by_cases h9 : i < 9 * n
        · rw [show y[i]? = some (ePair9 a ⟨i, h9⟩) by simp [y, h9]]
          change some (if h : i < n then a.1 ⟨i, h⟩ else a.2 ⟨i - n, by omega⟩) = _
          by_cases h : i < n
          · rw [dif_pos h, List.getElem?_append_left (by simp; omega)]; simp [h]
          · rw [dif_neg h, List.getElem?_append_right (by simp; omega), List.length_ofFn]
            simp [show i - n < 8 * n by omega]
        · rw [List.getElem?_eq_none (by simp [y]; omega), List.getElem?_eq_none (by simp; omega)]
      have htake : y.take n = List.ofFn a.1 := by rw [hy_eq, List.take_left' (by simp)]
      have hdrop : y.drop n = List.ofFn a.2 := by rw [hy_eq, List.drop_left' (by simp)]
      have hspec := hD'spec y hy_len
      change run D' y = run D (pref ++ y.take n ++ bmIter (7 - t) (y.drop n)) at hspec
      have heq : Htbl (t + 1) (eSplit.symm (a, (prefFn, suffFn))) =
          pref ++ y.take n ++ bmIter (7 - t) (y.drop n) := by
        dsimp only [Htbl]
        rw [hTake_t1 a, show (eSplit.symm (a, (prefFn, suffFn))).2 = a.2 from rfl,
          show 8 - (t + 1) = 7 - t by omega, htake, hdrop]
      dsimp only [score]
      rw [heq, ← hspec]
    simp_rw [hLHS_pt, hRHS_pt]
    rw [expect_prod_snd (fun s : S => if run D' (run g (List.ofFn s)) = [true] then (1 : ℚ) else 0)]
    rw [expect_equiv ePair9 (fun y : Fin (9 * n) → Bool =>
      if run D' (List.ofFn y) = [true] then (1 : ℚ) else 0)]
    exact hg_sec D' hD'len
  have hTele : ∀ t ≤ 8,
      (𝔼 p : S × S, score (Htbl 0 p)) ≤ (𝔼 p : S × S, score (Htbl t p)) + (t : ℚ) * eps := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hStep t (by omega)
      push_cast
      linarith
  have hFinal := hTele 8 le_rfl
  have hH0 : (𝔼 p : S × S, score (Htbl 0 p)) =
      (𝔼 s : S, if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0) := by
    have hpt : ∀ p : S × S, score (Htbl 0 p) =
        (if run D (run G (List.ofFn p.2)) = [true] then (1 : ℚ) else 0) := by
      intro p
      dsimp only [score, Htbl]
      have hG := hG_eq (List.ofFn p.2) (by simp)
      change run G (List.ofFn p.2) = bmIter 8 (List.ofFn p.2) at hG
      simp [hG]
    simp_rw [hpt]
    exact expect_prod_snd (fun s : S => if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0)
  let ePair16 : (S × S) ≃ (Fin (16 * n) → Bool) :=
    { toFun := fun p k =>
        if h : k.val < 8 * n then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - 8 * n, by have := k.isLt; omega⟩
      invFun := fun y =>
        (fun i => y ⟨i.val, by have := i.isLt; omega⟩,
         fun i => y ⟨8 * n + i.val, by have := i.isLt; omega⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · simp [show ¬ (8 * n + i.val < 8 * n) by omega]
      right_inv := fun y => by
        funext k
        by_cases h : k.val < 8 * n
        · simp [h]
        · simp [h, show 8 * n + (k.val - 8 * n) = k.val by omega] }
  have hH8 : (𝔼 p : S × S, score (Htbl 8 p)) =
      (𝔼 y : Fin (16 * n) → Bool, if run D (List.ofFn y) = [true] then (1 : ℚ) else 0) := by
    have hpt : ∀ p : S × S, Htbl 8 p = List.ofFn (ePair16 p) := by
      intro p
      dsimp only [Htbl, bmIter]
      rw [show (List.ofFn p.1).take (8 * n) = List.ofFn p.1 by rw [List.take_of_length_le (by simp)]]
      symm
      apply List.ext_getElem?
      intro i
      by_cases h16 : i < 16 * n
      · simp only [List.getElem?_ofFn, h16, ↓reduceDIte]
        change some (if h : i < 8 * n then p.1 ⟨i, h⟩ else p.2 ⟨i - 8 * n, by omega⟩) = _
        by_cases h : i < 8 * n
        · rw [dif_pos h, List.getElem?_append_left (by simp; omega)]; simp [h]
        · rw [dif_neg h, List.getElem?_append_right (by simp; omega), List.length_ofFn]
          simp [show i - 8 * n < 8 * n by omega]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    simp_rw [hpt]
    exact expect_equiv ePair16 (fun y => score (List.ofFn y))
  rw [hH0, hH8] at hFinal
  have heps : ((8 : ℕ) : ℚ) * eps = 1 / (4 * (2 : ℚ) ^ n) := by
    dsimp only [eps]
    push_cast
    ring
  rw [heps] at hFinal
  exact hFinal

/-- Sub-exponentially secure `1/8`-stretch NAND pseudorandom generator mapping `8 * n` bits to
`9 * n` bits with `≤ n^2 / 128` gates, fooling `2^(3*n + 1)`-gate circuits within `1 / (32 * 2^n)`. -/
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
    ∀ D' : MultiCircuit, D'.1.length ≤ 2 ^ (3 * n + 1) →
      (𝔼 s : Fin (8 * n) → Bool, if run D' (run g (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
        (𝔼 y : Fin (9 * n) → Bool, if run D' (List.ofFn y) = [true] then (1 : ℚ) else 0) +
          1 / (32 * (2 : ℚ) ^ n)

/-- Compiling the 8-fold Blum-Micali iteration of a valid `8*n → 9*n` NAND PRG `g` (`≤ n^2/128` gates)
into a valid length-doubling `8*n → 16*n` NAND PRG `G` (`≤ n^2/16` gates). -/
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
  ∀ n ≥ 10, ∀ g : MultiCircuit,
    isNand (8 * n) g → g.2.length = 9 * n → 128 * g.1.length ≤ n ^ 2 →
    let bmIter : ℕ → List Bool → List Bool :=
      Nat.rec (fun st => st)
        (fun _ rec st => let out := run g st; out.take n ++ rec (out.drop n))
    ∃ G : MultiCircuit, isNand (8 * n) G ∧ G.2.length = 16 * n ∧ 16 * G.1.length ≤ n ^ 2 ∧
      ∀ x : List Bool, x.length = 8 * n → run G x = bmIter 8 x

/-- Compiling a single-step Blum-Micali hybrid distinguisher (`t < 8`) into a `MultiCircuit` of size
`≤ 2^(3*n + 1)` wrapping `D` (`≤ 2^(3*n)` gates) and `7 - t` copies of `g`. -/
def H3 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w gt =>
      w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  ∀ n ≥ 10, ∀ g D : MultiCircuit,
    isNand (8 * n) g → g.2.length = 9 * n → 128 * g.1.length ≤ n ^ 2 →
    D.1.length ≤ 2 ^ (3 * n) →
    let bmIter : ℕ → List Bool → List Bool :=
      Nat.rec (fun st => st)
        (fun _ rec st => let out := run g st; out.take n ++ rec (out.drop n))
    ∀ t < 8, ∀ pref : List Bool, pref.length = t * n →
      ∃ D' : MultiCircuit, D'.1.length ≤ 2 ^ (3 * n + 1) ∧
        ∀ y : List Bool, y.length = 9 * n →
          run D' y = run D (pref ++ y.take n ++ bmIter (7 - t) (y.drop n))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro hPRG hIter hWrap N
  obtain ⟨n, hn, g, hgnand, hglen, hgsize, hgsec⟩ := hPRG (max N 10)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨G, hGnand, hGlen, hGsize, hGeq⟩ := hIter n hn10 g hgnand hglen hgsize
  refine ⟨n, hnN, G, hGnand, hGlen, hGsize, fun D hDlen => ?_⟩
  exact bm_hybrid_bound n g G D hglen hGeq hgsec (hWrap n hn10 g D hgnand hglen hgsize hDlen)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

