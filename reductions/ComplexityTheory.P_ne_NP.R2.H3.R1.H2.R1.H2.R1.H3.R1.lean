import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Goldreich-Goldwasser-Micali (JACM 1986) PRG to PRF Reduction for Natural Proofs

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3` (existence of a sub-exponentially
secure pseudorandom function family with `≤ (n + 1)^4`-bit NAND descriptions, yielding the
Razborov-Rudich natural proofs barrier) to:
- `H1`: existence of a sub-exponentially secure `O(n^2)`-gate length-doubling NAND PRG
  `G : {0,1}^{8n} → {0,1}^{16n}` fooling `2^(3n)`-gate circuits within `1 / (4 * 2^n)`.
- `H2`: compiling depth-`n` GGM PRF evaluation with fixed seed into an `eval`-format NAND
  description `code` of length `≤ (n + 1)^4`.
- `H3`: compiling a single-node GGM hybrid evaluator into a `MultiCircuit` of size `≤ 2^(3n)`.

The full `2^n - 1`-step GGM hybrid argument (marginalization of unused seed bits, big-endian
GGM tree indexing identity, unified-space `Equiv.piSplitAt` single-node averaging step,
level-by-level telescoping `∑_{d=0}^{n-1} 2^d = 2^n - 1`, and depth-`n` uniform-bit identity)
is proved inline in `ggm_security_bound` and `theorem main`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators

private lemma foldl_bits_acc (l : List Bool) (acc : ℕ) :
    l.foldl (fun j b => 2 * j + cond b 1 0) acc =
      acc * 2 ^ l.length + l.foldl (fun j b => 2 * j + cond b 1 0) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    rw [ih (2 * acc + cond b 1 0), ih (2 * 0 + cond b 1 0)]
    ring

private lemma foldl_bits_lt (l : List Bool) :
    l.foldl (fun j b => 2 * j + cond b 1 0) 0 < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    rw [foldl_bits_acc]
    cases b <;> simp <;> omega

private lemma ggmTree_length (runG : List Bool → List Bool) (k d : ℕ) (st : List Bool) :
    ((Nat.rec (fun s => [s.headD false])
      (fun _ rec s => let out := runG s; rec (out.take k) ++ rec (out.drop k))
      d st : List Bool)).length = 2 ^ d := by
  induction d generalizing st with
  | zero => simp
  | succ d ih =>
    dsimp only
    rw [List.length_append, ih, ih, pow_succ, mul_two]

private lemma ggmTree_getElem_addr (runG : List Bool → List Bool) (k d : ℕ)
    (st : List Bool) (addr : List Bool) (hlen : addr.length = d) :
    let ggmTree : ℕ → List Bool → List Bool :=
      Nat.rec (fun s => [s.headD false])
        (fun _ rec s => let out := runG s; rec (out.take k) ++ rec (out.drop k))
    (ggmTree d st)[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false =
      (addr.foldl (fun s b => let out := runG s; if b then out.drop k else out.take k) st).headD false := by
  intro ggmTree
  induction d generalizing st addr with
  | zero =>
    cases addr with
    | nil => simp [ggmTree]
    | cons _ _ => simp at hlen
  | succ d ih =>
    cases addr with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.foldl_cons]
      rw [foldl_bits_acc]
      have hlt : rest.foldl (fun j bit => 2 * j + cond bit 1 0) 0 < 2 ^ d := by
        rw [← hlen]; exact foldl_bits_lt rest
      have hlenL : (ggmTree d ((runG st).take k)).length = 2 ^ d :=
        ggmTree_length runG k d ((runG st).take k)
      change (ggmTree d ((runG st).take k) ++ ggmTree d ((runG st).drop k))[
        (2 * 0 + cond b 1 0) * 2 ^ rest.length + rest.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?.getD false = _
      rw [hlen]
      cases b with
      | false =>
        simp only [cond_false, mul_zero, zero_mul, zero_add, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem?_append_left (by omega : _ < (ggmTree d ((runG st).take k)).length)]
        exact ih ((runG st).take k) rest hlen
      | true =>
        simp only [cond_true, mul_zero, zero_add, one_mul, ↓reduceIte]
        have hge : (ggmTree d ((runG st).take k)).length ≤
            2 ^ d + rest.foldl (fun j bit => 2 * j + cond bit 1 0) 0 := by omega
        rw [List.getElem?_append_right hge, hlenL, Nat.add_sub_cancel_left]
        exact ih ((runG st).drop k) rest hlen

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

private lemma expect_prod_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f g : α × β → ℚ) (c : ℚ)
    (h : ∀ b : β, (𝔼 a : α, f (a, b)) ≤ (𝔼 a : α, g (a, b)) + c) :
    (𝔼 p : α × β, f p) ≤ (𝔼 p : α × β, g p) + c := by
  rw [expect_prod_eq_iter f, expect_prod_eq_iter g]
  have h1 : (𝔼 b : β, 𝔼 a : α, f (a, b)) ≤ 𝔼 b : β, ((𝔼 a : α, g (a, b)) + c) :=
    Finset.expect_le_expect (fun b _ => h b)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h1
  exact h1

private lemma expect_prefix_bool (k M : ℕ) (hkM : k ≤ M) (F : (Fin k → Bool) → ℚ) :
    (𝔼 s : Fin M → Bool, F (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hkM⟩)) =
      (𝔼 r : Fin k → Bool, F r) := by
  let e : (Fin M → Bool) ≃ (Fin k → Bool) × (Fin (M - k) → Bool) :=
    { toFun := fun s =>
        (fun i => s ⟨i.val, lt_of_lt_of_le i.isLt hkM⟩,
         fun j => s ⟨k + j.val, by omega⟩)
      invFun := fun p t =>
        if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - k, by omega⟩
      left_inv := fun s => by
        funext t
        by_cases h : t.val < k
        · simp [h]
        · simp [h, show k + (t.val - k) = t.val by omega]
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · simp [show ¬ (k + i.val < k) by omega] }
  have hEq : (𝔼 s : Fin M → Bool, F (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hkM⟩)) =
      (𝔼 s : Fin M → Bool, F (e s).1) := rfl
  rw [hEq, expect_equiv e (fun p => F p.1), expect_prod_fst F]

private lemma expect_head_bool (m k : ℕ) (hk : 0 < k) (F : List Bool → ℚ) :
    (𝔼 u : Fin m → Fin k → Bool, F (List.ofFn fun i : Fin m => u i ⟨0, hk⟩)) =
      (𝔼 x : Fin m → Bool, F (List.ofFn x)) := by
  let e : (Fin m → Fin k → Bool) ≃ (Fin m → Bool) × (Fin m → Fin (k - 1) → Bool) :=
    { toFun := fun u =>
        (fun i => u i ⟨0, hk⟩, fun i j => u i ⟨j.val + 1, by omega⟩)
      invFun := fun p i t =>
        if h : t.val = 0 then p.1 i else p.2 i ⟨t.val - 1, by omega⟩
      left_inv := fun u => by
        funext i t
        by_cases h : t.val = 0
        · have ht : t = ⟨0, hk⟩ := Fin.ext h
          subst ht; simp
        · simp [h, show t.val - 1 + 1 = t.val by omega]
      right_inv := fun ⟨x, y⟩ => by
        ext i t
        · simp
        · simp }
  have hEq : (𝔼 u : Fin m → Fin k → Bool, F (List.ofFn fun i : Fin m => u i ⟨0, hk⟩)) =
      (𝔼 u : Fin m → Fin k → Bool, F (List.ofFn (e u).1)) := rfl
  rw [hEq, expect_equiv e (fun p => F (List.ofFn p.1)), expect_prod_fst (fun x => F (List.ofFn x))]

private lemma flatMap_double (m : ℕ) (g : ℕ → List Bool) :
    (List.range m).flatMap (fun i => g (2 * i) ++ g (2 * i + 1)) =
      (List.range (2 * m)).flatMap g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      List.range_succ, List.range_succ, List.flatMap_append, List.flatMap_append]
    simp [List.append_assoc]

private lemma range_split (m j : ℕ) (hj : j < m) :
    List.range m = List.range j ++ [j] ++ (List.range (m - 1 - j)).map (· + (j + 1)) := by
  apply List.ext_getElem?
  intro i
  by_cases hm : i < m
  · rw [List.getElem?_range hm]
    by_cases h1 : i < j
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_range h1]
    · by_cases h2 : i = j
      · subst h2
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_range, Nat.sub_self]
        simp
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton, List.getElem?_map,
          List.getElem?_range (show i - (j + 1) < m - 1 - j by omega), Option.map_some]
        congr 1; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private lemma flatMap_length_const (l : List ℕ) (B : ℕ) (F : ℕ → List Bool)
    (hF : ∀ i ∈ l, (F i).length = B) :
    (l.flatMap F).length = l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hF a List.mem_cons_self, ih (fun i hi => hF i (List.mem_cons_of_mem _ hi))]
    ring

private lemma flatMap_replace_slice (m B j : ℕ) (hj : j < m)
    (F : ℕ → List Bool) (sub : List Bool)
    (hF : ∀ i < m, (F i).length = B) :
    let tbl := (List.range m).flatMap F
    ((List.range m).flatMap fun i => if i = j then sub else F i) =
      tbl.take (j * B) ++ sub ++ tbl.drop ((j + 1) * B) := by
  intro tbl
  have hsp := range_split m j hj
  let P := (List.range j).flatMap F
  let S := ((List.range (m - 1 - j)).map (· + (j + 1))).flatMap F
  have hP_len : P.length = j * B := by
    have := flatMap_length_const (List.range j) B F
      (fun i hi => hF i (lt_trans (List.mem_range.mp hi) hj))
    simpa [P] using this
  have hFj_len : (F j).length = B := hF j hj
  have htbl : tbl = P ++ F j ++ S := by
    dsimp only [tbl, P, S]
    rw [hsp, List.flatMap_append, List.flatMap_append]
    simp
  have hrep : ((List.range m).flatMap fun i => if i = j then sub else F i) = P ++ sub ++ S := by
    rw [hsp, List.flatMap_append, List.flatMap_append]
    have h1 : (List.range j).flatMap (fun i => if i = j then sub else F i) = P := by
      apply List.flatMap_congr
      intro i hi
      have : i < j := List.mem_range.mp hi
      simp [show i ≠ j by omega]
    have h2 : ((List.range (m - 1 - j)).map (· + (j + 1))).flatMap
        (fun i => if i = j then sub else F i) = S := by
      apply List.flatMap_congr
      intro i hi
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      simp [show t + (j + 1) ≠ j by omega]
    rw [h1, h2]
    simp
  have htake : tbl.take (j * B) = P := by
    rw [htbl, List.append_assoc, List.take_left' hP_len]
  have hdrop : tbl.drop ((j + 1) * B) = S := by
    rw [htbl, List.drop_left' (by rw [List.length_append, hP_len, hFj_len]; ring)]
  rw [hrep, htake, hdrop]

private lemma range_flatMap_singleton (m : ℕ) (f : Fin m → Bool) :
    ((List.range m).flatMap fun i => if hi : i < m then [f ⟨i, hi⟩] else []) = List.ofFn f := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · have hsp := range_split m i hi
    have hlen : ((List.range i).flatMap fun k => if hk : k < m then [f ⟨k, hk⟩] else []).length = i := by
      have := flatMap_length_const (List.range i) 1
        (fun k => if hk : k < m then [f ⟨k, hk⟩] else [])
        (fun k hk => by simp [lt_trans (List.mem_range.mp hk) hi])
      simpa using this
    rw [hsp, List.flatMap_append, List.flatMap_append, List.append_assoc,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp [hi]
  · have hlen := flatMap_length_const (List.range m) 1
      (fun k => if hk : k < m then [f ⟨k, hk⟩] else [])
      (fun k hk => by simp [List.mem_range.mp hk])
    rw [List.getElem?_eq_none (by simp [hlen]; omega), List.getElem?_eq_none (by simp; omega)]

private lemma ggm_security_bound (n : ℕ) (hn : 1 ≤ n)
    (G c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ)
    (hGlen : G.2.length = 16 * n)
    (hPRG : ∀ D : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, D.1.length ≤ 2 ^ (3 * n) →
      let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := C.1.foldl (fun w g =>
          w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
        C.2.map (fun i => wires[i]?.getD false)
      (𝔼 s : Fin (8 * n) → Bool, if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
        (𝔼 y : Fin (16 * n) → Bool, if run D (List.ofFn y) = [true] then (1 : ℚ) else 0) +
          1 / (4 * (2 : ℚ) ^ n))
    (hHybrid :
      let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := C.1.foldl (fun w g =>
          w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
        C.2.map (fun i => wires[i]?.getD false)
      let ggmTree : ℕ → List Bool → List Bool :=
        Nat.rec (fun st => [st.headD false])
          (fun _ rec st => let out := run G st; rec (out.take (8 * n)) ++ rec (out.drop (8 * n)))
      ∀ (d : ℕ), d < n → ∀ (j : ℕ), j < 2 ^ d → ∀ (bg : List Bool), bg.length = 2 ^ n →
        ∃ D : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, D.1.length ≤ 2 ^ (3 * n) ∧
          ∀ y : List Bool, y.length = 16 * n →
            run D y = run c (bg.take (j * 2 ^ (n - d)) ++
              (ggmTree (n - 1 - d) (y.take (8 * n)) ++ ggmTree (n - 1 - d) (y.drop (8 * n))) ++
              bg.drop ((j + 1) * 2 ^ (n - d)))) :
    let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := C.1.foldl (fun w g =>
        w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
      C.2.map (fun i => wires[i]?.getD false)
    let ggmTree : ℕ → List Bool → List Bool :=
      Nat.rec (fun st => [st.headD false])
        (fun _ rec st => let out := run G st; rec (out.take (8 * n)) ++ rec (out.drop (8 * n)))
    (𝔼 r : Fin (8 * n) → Bool, if run c (ggmTree n (List.ofFn r)) = [true] then (1 : ℚ) else 0) ≤
      (𝔼 x : Fin (2 ^ n) → Bool, if run c (List.ofFn x) = [true] then (1 : ℚ) else 0) + 1 / 4 := by
  intro run ggmTree
  let S := Fin (8 * n) → Bool
  let eps : ℚ := 1 / (4 * (2 : ℚ) ^ n)
  let score : List Bool → ℚ := fun tbl => if run c tbl = [true] then 1 else 0
  let Htbl (d : ℕ) (u : Fin (2 ^ d) → S) : List Bool :=
    (List.range (2 ^ d)).flatMap fun i =>
      if hi : i < 2 ^ d then ggmTree (n - d) (List.ofFn (u ⟨i, hi⟩)) else []
  let Mtbl (d j : ℕ) (ω : Fin (2 ^ d) → S × S) : List Bool :=
    (List.range (2 ^ d)).flatMap fun i =>
      if hi : i < 2 ^ d then
        if i < j then
          ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).1) ++
            ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).2)
        else
          ggmTree (n - d) (List.ofFn (ω ⟨i, hi⟩).1)
      else []
  -- Step 1: Single-node hybrid inequality M(d, j) ≤ M(d, j + 1) + eps
  have hNode : ∀ (d : ℕ), d < n → ∀ (j : ℕ), j < 2 ^ d →
      (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d j ω)) ≤
        (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d (j + 1) ω)) + eps := by
    intro d hd j hj
    let jFin : Fin (2 ^ d) := ⟨j, hj⟩
    let splitE := Equiv.piSplitAt jFin (fun _ : Fin (2 ^ d) => S × S)
    rw [← expect_equiv splitE.symm, ← expect_equiv splitE.symm]
    apply expect_prod_le
    intro rest
    let bg : List Bool := Mtbl d j (splitE.symm ((fun _ => false, fun _ => false), rest))
    have hbg_len : bg.length = 2 ^ n := by
      have hlen := flatMap_length_const (List.range (2 ^ d)) (2 ^ (n - d))
        (fun i => if hi : i < 2 ^ d then
          if i < j then
            ggmTree (n - 1 - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).1) ++
              ggmTree (n - 1 - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).2)
          else
            ggmTree (n - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).1)
        else [])
        (fun i hi => by
          have him : i < 2 ^ d := List.mem_range.mp hi
          rw [dif_pos him]
          split_ifs
          · rw [List.length_append, ggmTree_length, ggmTree_length, ← mul_two, ← pow_succ,
              show n - 1 - d + 1 = n - d by omega]
          · exact ggmTree_length _ _ _ _)
      dsimp only [bg, Mtbl]
      rw [hlen, List.length_range, ← pow_add, show d + (n - d) = n by omega]
    obtain ⟨D, hDlen, hDspec⟩ := hHybrid d hd j hj bg hbg_len
    have hslice : ∀ (p : S × S) (sub : List Bool),
        let ω := splitE.symm (p, rest)
        ((List.range (2 ^ d)).flatMap fun i =>
          if i = j then sub
          else if hi : i < 2 ^ d then
            if i < j then
              ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).1) ++
                ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).2)
            else
              ggmTree (n - d) (List.ofFn (ω ⟨i, hi⟩).1)
          else []) =
        bg.take (j * 2 ^ (n - d)) ++ sub ++ bg.drop ((j + 1) * 2 ^ (n - d)) := by
      intro p sub ω
      have hcongr :
          ((List.range (2 ^ d)).flatMap fun i =>
            if i = j then sub
            else if hi : i < 2 ^ d then
              if i < j then
                ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).1) ++
                  ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).2)
              else
                ggmTree (n - d) (List.ofFn (ω ⟨i, hi⟩).1)
            else []) =
          ((List.range (2 ^ d)).flatMap fun i =>
            if i = j then sub
            else if hi : i < 2 ^ d then
              if i < j then
                ggmTree (n - 1 - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).1) ++
                  ggmTree (n - 1 - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).2)
              else
                ggmTree (n - d) (List.ofFn ((splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, hi⟩).1)
            else []) := by
        apply List.flatMap_congr
        intro i hi
        by_cases hij : i = j
        · simp [hij]
        · have him : i < 2 ^ d := List.mem_range.mp hi
          have hne : (⟨i, him⟩ : Fin (2 ^ d)) ≠ jFin := fun h => hij (congrArg Fin.val h)
          have hsame : ω ⟨i, him⟩ = (splitE.symm ((fun _ => false, fun _ => false), rest)) ⟨i, him⟩ := by
            dsimp only [ω, splitE]
            simp [Equiv.piSplitAt_symm_apply, hne]
          simp [hij, him, hsame]
      rw [hcongr]
      exact flatMap_replace_slice (2 ^ d) (2 ^ (n - d)) j hj _ sub (fun i him => by
        rw [dif_pos him]
        split_ifs
        · rw [List.length_append, ggmTree_length, ggmTree_length, ← mul_two, ← pow_succ,
            show n - 1 - d + 1 = n - d by omega]
        · exact ggmTree_length _ _ _ _)
    have hnd : n - d = (n - 1 - d) + 1 := by omega
    have hLHS_pt : ∀ p : S × S,
        score (Mtbl d j (splitE.symm (p, rest))) =
          (if run D (run G (List.ofFn p.1)) = [true] then (1 : ℚ) else 0) := by
      intro p
      have hG_len : (run G (List.ofFn p.1)).length = 16 * n := by simp [run, hGlen]
      have hEq : Mtbl d j (splitE.symm (p, rest)) =
          bg.take (j * 2 ^ (n - d)) ++
            (ggmTree (n - 1 - d) ((run G (List.ofFn p.1)).take (8 * n)) ++
              ggmTree (n - 1 - d) ((run G (List.ofFn p.1)).drop (8 * n))) ++
            bg.drop ((j + 1) * 2 ^ (n - d)) := by
        rw [← hslice p]
        apply List.flatMap_congr
        intro i hi
        have him : i < 2 ^ d := List.mem_range.mp hi
        by_cases hij : i = j
        · subst hij
          have hget : splitE.symm (p, rest) jFin = p := by
            dsimp only [splitE]; simp [Equiv.piSplitAt_symm_apply]
          simp only [him, ↓reduceDIte, Nat.lt_irrefl, ↓reduceIte]
          change ggmTree (n - d) (List.ofFn (splitE.symm (p, rest) jFin).1) = _
          rw [hget, hnd]
        · simp [hij, him]
      have hspec := hDspec (run G (List.ofFn p.1)) hG_len
      change run D (run G (List.ofFn p.1)) = run c _ at hspec
      dsimp only [score]
      rw [hEq, ← hspec]
    let ePair16 : (S × S) ≃ (Fin (16 * n) → Bool) :=
      { toFun := fun p t =>
          if h : t.val < 8 * n then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - 8 * n, by omega⟩
        invFun := fun y =>
          (fun i => y ⟨i.val, by omega⟩, fun i => y ⟨8 * n + i.val, by omega⟩)
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [i.isLt]
          · simp [show ¬ (8 * n + i.val < 8 * n) by omega]
        right_inv := fun y => by
          funext t
          by_cases h : t.val < 8 * n
          · simp [h]
          · simp [h, show 8 * n + (t.val - 8 * n) = t.val by omega] }
    have hRHS_pt : ∀ p : S × S,
        score (Mtbl d (j + 1) (splitE.symm (p, rest))) =
          (if run D (List.ofFn (ePair16 p)) = [true] then (1 : ℚ) else 0) := by
      intro p
      let y : List Bool := List.ofFn (ePair16 p)
      have hy_len : y.length = 16 * n := by simp [y]
      have hy_eq : y = List.ofFn p.1 ++ List.ofFn p.2 := by
        apply List.ext_getElem?
        intro i
        by_cases h16 : i < 16 * n
        · rw [show y[i]? = some (ePair16 p ⟨i, h16⟩) by simp [y, h16]]
          change some (if h : i < 8 * n then p.1 ⟨i, h⟩ else p.2 ⟨i - 8 * n, by omega⟩) = _
          by_cases h : i < 8 * n
          · rw [dif_pos h, List.getElem?_append_left (by simp; omega)]
            simp [h]
          · rw [dif_neg h, List.getElem?_append_right (by simp; omega), List.length_ofFn]
            simp [show i - 8 * n < 8 * n by omega]
        · rw [List.getElem?_eq_none (by simp [y]; omega), List.getElem?_eq_none (by simp; omega)]
      have htake : y.take (8 * n) = List.ofFn p.1 := by
        rw [hy_eq, List.take_left' (by simp)]
      have hdrop : y.drop (8 * n) = List.ofFn p.2 := by
        rw [hy_eq, List.drop_left' (by simp)]
      have hEq : Mtbl d (j + 1) (splitE.symm (p, rest)) =
          bg.take (j * 2 ^ (n - d)) ++
            (ggmTree (n - 1 - d) (y.take (8 * n)) ++ ggmTree (n - 1 - d) (y.drop (8 * n))) ++
            bg.drop ((j + 1) * 2 ^ (n - d)) := by
        rw [← hslice p, htake, hdrop]
        apply List.flatMap_congr
        intro i hi
        have him : i < 2 ^ d := List.mem_range.mp hi
        by_cases hij : i = j
        · subst hij
          have hget : splitE.symm (p, rest) jFin = p := by
            dsimp only [splitE]; simp [Equiv.piSplitAt_symm_apply]
          simp only [him, ↓reduceDIte, Nat.lt_succ_self, ↓reduceIte]
          change ggmTree (n - 1 - d) (List.ofFn (splitE.symm (p, rest) jFin).1) ++
            ggmTree (n - 1 - d) (List.ofFn (splitE.symm (p, rest) jFin).2) = _
          rw [hget]
        · have hlt_iff : (i < j + 1) ↔ (i < j) := by omega
          simp [hij, him, hlt_iff]
      have hspec := hDspec y hy_len
      change run D y = run c _ at hspec
      dsimp only [score]
      rw [hEq, ← hspec]
    simp_rw [hLHS_pt, hRHS_pt]
    rw [expect_prod_fst (fun s : S => if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0)]
    rw [expect_equiv ePair16 (fun y : Fin (16 * n) → Bool =>
      if run D (List.ofFn y) = [true] then (1 : ℚ) else 0)]
    exact hPRG D hDlen
  -- Step 2: Level step H(d) ≤ H(d + 1) + 2^d * eps
  have hLevel : ∀ (d : ℕ), d < n →
      (𝔼 u : Fin (2 ^ d) → S, score (Htbl d u)) ≤
        (𝔼 u : Fin (2 ^ (d + 1)) → S, score (Htbl (d + 1) u)) + (2 ^ d : ℚ) * eps := by
    intro d hd
    have hTele : ∀ t : ℕ, t ≤ 2 ^ d →
        (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d 0 ω)) ≤
          (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d t ω)) + (t : ℚ) * eps := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hNode d hd t (by omega)
        push_cast
        linarith
    have hMain := hTele (2 ^ d) le_rfl
    -- Connect M(d, 0) = H(d)
    have hM0 : (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d 0 ω)) =
        (𝔼 u : Fin (2 ^ d) → S, score (Htbl d u)) := by
      let eProd : (Fin (2 ^ d) → S × S) ≃ (Fin (2 ^ d) → S) × (Fin (2 ^ d) → S) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      have hpt : ∀ ω : Fin (2 ^ d) → S × S, Mtbl d 0 ω = Htbl d (eProd ω).1 := by
        intro ω
        dsimp only [Mtbl, Htbl, eProd]
        apply List.flatMap_congr
        intro i hi
        have him : i < 2 ^ d := List.mem_range.mp hi
        simp [him]
      simp_rw [hpt]
      rw [expect_equiv eProd (fun p => score (Htbl d p.1)), expect_prod_fst (fun u => score (Htbl d u))]
    -- Connect M(d, 2^d) = H(d + 1)
    let eLvl : (Fin (2 ^ d) → S × S) ≃ (Fin (2 ^ (d + 1)) → S) :=
      { toFun := fun ω t =>
          if t.val % 2 = 0 then (ω ⟨t.val / 2, by
            have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
            have ht := t.isLt; omega⟩).1
          else (ω ⟨t.val / 2, by
            have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
            have ht := t.isLt; omega⟩).2
        invFun := fun u i =>
          (u ⟨2 * i.val, by have hi := i.isLt; rw [pow_succ, mul_two]; omega⟩,
           u ⟨2 * i.val + 1, by have hi := i.isLt; rw [pow_succ, mul_two]; omega⟩)
        left_inv := fun ω => by
          funext i
          ext <;> simp [show (2 * i.val) % 2 = 0 by omega,
            show (2 * i.val) / 2 = i.val by omega,
            show (2 * i.val + 1) / 2 = i.val by omega]
        right_inv := fun u => by
          funext t
          by_cases h : t.val % 2 = 0
          · simp [h, show 2 * (t.val / 2) = t.val by omega]
          · simp [h, show 2 * (t.val / 2) + 1 = t.val by omega] }
    have hM2d : (𝔼 ω : Fin (2 ^ d) → S × S, score (Mtbl d (2 ^ d) ω)) =
        (𝔼 u : Fin (2 ^ (d + 1)) → S, score (Htbl (d + 1) u)) := by
      have hpt : ∀ ω : Fin (2 ^ d) → S × S, Mtbl d (2 ^ d) ω = Htbl (d + 1) (eLvl ω) := by
        intro ω
        dsimp only [Mtbl, Htbl]
        have h1 :
            ((List.range (2 ^ d)).flatMap fun i =>
              if hi : i < 2 ^ d then
                if i < 2 ^ d then
                  ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).1) ++
                    ggmTree (n - 1 - d) (List.ofFn (ω ⟨i, hi⟩).2)
                else
                  ggmTree (n - d) (List.ofFn (ω ⟨i, hi⟩).1)
              else []) =
            ((List.range (2 ^ d)).flatMap fun i =>
              (if h0 : 2 * i < 2 ^ (d + 1) then
                ggmTree (n - (d + 1)) (List.ofFn (eLvl ω ⟨2 * i, h0⟩)) else []) ++
              (if h1 : 2 * i + 1 < 2 ^ (d + 1) then
                ggmTree (n - (d + 1)) (List.ofFn (eLvl ω ⟨2 * i + 1, h1⟩)) else [])) := by
          apply List.flatMap_congr
          intro i hi
          have him : i < 2 ^ d := List.mem_range.mp hi
          have h0 : 2 * i < 2 ^ (d + 1) := by rw [pow_succ, mul_two]; omega
          have h1' : 2 * i + 1 < 2 ^ (d + 1) := by rw [pow_succ, mul_two]; omega
          have hsub : n - 1 - d = n - (d + 1) := by omega
          have he0 : eLvl ω ⟨2 * i, h0⟩ = (ω ⟨i, him⟩).1 := by
            dsimp only [eLvl]
            simp [show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]
          have he1 : eLvl ω ⟨2 * i + 1, h1'⟩ = (ω ⟨i, him⟩).2 := by
            dsimp only [eLvl]
            simp [show (2 * i + 1) / 2 = i by omega]
          simp [him, h0, h1', hsub, he0, he1]
        rw [h1]
        exact (flatMap_double (2 ^ d) (fun i =>
          if hi : i < 2 ^ (d + 1) then ggmTree (n - (d + 1)) (List.ofFn (eLvl ω ⟨i, hi⟩)) else [])).trans
          (by rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]])
      simp_rw [hpt]
      exact expect_equiv eLvl (fun u => score (Htbl (d + 1) u))
    rw [hM0, hM2d] at hMain
    simpa using hMain
  -- Step 3: Telescope over d = 0 .. n
  have hAll : ∀ d : ℕ, d ≤ n →
      (𝔼 u : Fin (2 ^ 0) → S, score (Htbl 0 u)) ≤
        (𝔼 u : Fin (2 ^ d) → S, score (Htbl d u)) + ((2 : ℚ) ^ d - 1) * eps := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hLevel d (by omega)
      have hstep : ((2 : ℚ) ^ (d + 1) - 1) * eps = ((2 : ℚ) ^ d - 1) * eps + (2 : ℚ) ^ d * eps := by
        rw [pow_succ]; ring
      linarith
  have hFinal := hAll n le_rfl
  -- Connect H(0) to single root seed r : S
  have hH0 : (𝔼 u : Fin (2 ^ 0) → S, score (Htbl 0 u)) =
      (𝔼 r : S, score (ggmTree n (List.ofFn r))) := by
    let e0 : (Fin (2 ^ 0) → S) ≃ S :=
      { toFun := fun u => u ⟨0, by norm_num⟩
        invFun := fun r _ => r
        left_inv := fun u => by
          funext i
          have hi : i.val = 0 := by have := i.isLt; simp at this; omega
          have hfin : (⟨0, by norm_num⟩ : Fin (2 ^ 0)) = i := Fin.ext hi.symm
          exact congrArg u hfin
        right_inv := fun _ => rfl }
    have hpt : ∀ u : Fin (2 ^ 0) → S, Htbl 0 u = ggmTree n (List.ofFn (e0 u)) := by
      intro u
      simp [Htbl, e0]
    simp_rw [hpt]
    exact expect_equiv e0 (fun r => score (ggmTree n (List.ofFn r)))
  -- Connect H(n) to uniform x : Fin (2^n) → Bool
  have hHn : (𝔼 u : Fin (2 ^ n) → S, score (Htbl n u)) =
      (𝔼 x : Fin (2 ^ n) → Bool, score (List.ofFn x)) := by
    have hk : 0 < 8 * n := by omega
    have hpt : ∀ u : Fin (2 ^ n) → S,
        Htbl n u = List.ofFn (fun i : Fin (2 ^ n) => u i ⟨0, hk⟩) := by
      intro u
      dsimp only [Htbl]
      rw [Nat.sub_self, ← range_flatMap_singleton]
      apply List.flatMap_congr
      intro i hi
      have him : i < 2 ^ n := List.mem_range.mp hi
      rw [dif_pos him, dif_pos him]
      change [(List.ofFn (u ⟨i, him⟩)).headD false] = _
      have hhead : (List.ofFn (u ⟨i, him⟩)).headD false = u ⟨i, him⟩ ⟨0, hk⟩ := by
        cases hL : List.ofFn (u ⟨i, him⟩) with
        | nil =>
          have := congrArg List.length hL
          simp at this; omega
        | cons b rest =>
          have h0 := congrArg (fun l => l[0]?) hL
          simp [hk] at h0
          simpa using h0.symm
      rw [hhead]
    simp_rw [hpt]
    exact expect_head_bool (2 ^ n) (8 * n) hk score
  rw [hH0, hHn] at hFinal
  have hEpsBound : ((2 : ℚ) ^ n - 1) * eps ≤ 1 / 4 := by
    dsimp only [eps]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℚ) < 4 * (2 : ℚ) ^ n)]
    linarith
  dsimp only [score] at hFinal
  linarith

/-- Sub-exponentially secure `O(n^2)`-gate length-doubling NAND pseudorandom generator
mapping `8 * n` bits to `16 * n` bits, fooling `2^(3 * n)`-gate circuits within `1 / (4 * 2^n)`. -/
def H1 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  ∀ N : ℕ, ∃ n ≥ N, ∃ G : MultiCircuit,
    isNand (8 * n) G ∧ G.2.length = 16 * n ∧ 16 * G.1.length ≤ n ^ 2 ∧
    ∀ D : MultiCircuit, D.1.length ≤ 2 ^ (3 * n) →
      (𝔼 s : Fin (8 * n) → Bool, if run D (run G (List.ofFn s)) = [true] then (1 : ℚ) else 0) ≤
        (𝔼 y : Fin (16 * n) → Bool, if run D (List.ofFn y) = [true] then (1 : ℚ) else 0) +
          1 / (4 * (2 : ℚ) ^ n)

/-- Compiling depth-`n` Goldreich-Goldwasser-Micali PRF evaluation of a valid `O(n^2)`-gate
NAND PRG `G` with fixed seed `s` into an `eval`-format NAND circuit `code` of length `≤ (n + 1)^4`. -/
def H2 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  let eval := fun (input : List Bool × List Bool) =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ (n : ℕ), 600 ≤ n → ∀ (G : MultiCircuit),
    isNand (8 * n) G → G.2.length = 16 * n → 16 * G.1.length ≤ n ^ 2 →
    ∀ (s : Fin (8 * n) → Bool), ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
      ∀ addr : List Bool, addr.length = n →
        eval (code, addr) =
          (addr.foldl (fun st b =>
            let out := run G st; if b then out.drop (8 * n) else out.take (8 * n))
            (List.ofFn s)).headD false

/-- Compiling a single-node GGM hybrid distinguisher into a `MultiCircuit` of size `≤ 2^(3 * n)`. -/
def H3 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let isNand := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ o ∈ c.2, o < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      (c.1[i]).1 = (fun a b => !(a && b)) ∧ (c.1[i]).2.1 < n + i ∧ (c.1[i]).2.2 < n + i
  ∀ (n : ℕ), 600 ≤ n → ∀ (G c : MultiCircuit),
    isNand (8 * n) G → G.2.length = 16 * n → 16 * G.1.length ≤ n ^ 2 →
    c.1.length ≤ 2 ^ (2 * n) →
    let ggmTree : ℕ → List Bool → List Bool :=
      Nat.rec (fun st => [st.headD false])
        (fun _ rec st => let out := run G st; rec (out.take (8 * n)) ++ rec (out.drop (8 * n)))
    ∀ (d : ℕ), d < n → ∀ (j : ℕ), j < 2 ^ d → ∀ (bg : List Bool), bg.length = 2 ^ n →
      ∃ D : MultiCircuit, D.1.length ≤ 2 ^ (3 * n) ∧
        ∀ y : List Bool, y.length = 16 * n →
          run D y = run c (bg.take (j * 2 ^ (n - d)) ++
            (ggmTree (n - 1 - d) (y.take (8 * n)) ++ ggmTree (n - 1 - d) (y.drop (8 * n))) ++
            bg.drop ((j + 1) * 2 ^ (n - d)))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1.H3 := by
  intro hPRG hCode hHyb N
  obtain ⟨n, hn, G, hGnand, hGlen, hGsize, hGsec⟩ := hPRG (max N 600)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn600 : 600 ≤ n := le_trans (le_max_right _ _) hn
  have h8n : 8 * n ≤ (n + 1) ^ 4 := by nlinarith
  let run := fun (C : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
    let wires := C.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    C.2.map (fun i => wires[i]?.getD false)
  let ggmTree : ℕ → List Bool → List Bool :=
    Nat.rec (fun st => [st.headD false])
      (fun _ rec st => let out := run G st; rec (out.take (8 * n)) ++ rec (out.drop (8 * n)))
  let seedOf (s : Fin ((n + 1) ^ 4) → Bool) : Fin (8 * n) → Bool :=
    fun i => s ⟨i.val, lt_of_lt_of_le i.isLt h8n⟩
  let T : (Fin ((n + 1) ^ 4) → Bool) → List Bool :=
    fun s => ggmTree n (List.ofFn (seedOf s))
  refine ⟨n, hnN, T, ?_, ?_⟩
  · intro s
    refine ⟨ggmTree_length (run G) (8 * n) n (List.ofFn (seedOf s)), ?_⟩
    obtain ⟨code, hclen, hceval⟩ := hCode n hn600 G hGnand hGlen hGsize (seedOf s)
    refine ⟨code, hclen, fun addr haddr => ?_⟩
    rw [hceval addr haddr]
    exact (ggmTree_getElem_addr (run G) (8 * n) n (List.ofFn (seedOf s)) addr haddr).symm
  · intro c hclen
    have hMarg := expect_prefix_bool (8 * n) ((n + 1) ^ 4) h8n
      (fun r : Fin (8 * n) → Bool => if run c (ggmTree n (List.ofFn r)) = [true] then (1 : ℚ) else 0)
    change (𝔼 s : Fin ((n + 1) ^ 4) → Bool,
        if run c (ggmTree n (List.ofFn (seedOf s))) = [true] then (1 : ℚ) else 0) ≤ _
    rw [hMarg]
    exact ggm_security_bound n (by omega) G c hGlen hGsec
      (hHyb n hn600 G c hGnand hGlen hGsize hclen)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1

