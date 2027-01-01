import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Vazirani-Vazirani (FOCS 1984) Walsh-Hadamard XOR-Test for Simultaneous Hard-Core Bits

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1` (`n`
simultaneous next-bit hard-core bits `B` for an `8*n → 8*n` NAND bijection `f`) to:
- `H1`: every non-empty XOR linear combination of `B` is unpredictable from `f(s)` alone within
  `1/2 + 1 / (288 * n * 2^(2*n))` by `2^(3*n + 3)`-gate circuits.
- `H2`: suffix-hardwiring + XOR-flip `MultiCircuit` wrapper (`≤ P.1.length + 3` gates).

Proves the exact Boolean Walsh-Hadamard orthogonality identity inline and reduces next-bit
prediction of `B(s)[j]` given `(f(s), B(s).take j)` to a sum of `2^j ≤ 2^n` XOR predictors.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

private def bSign (b : Bool) : ℚ := if b then -1 else 1

private lemma bSign_xor (a b : Bool) : bSign (xor a b) = bSign a * bSign b := by
  cases a <;> cases b <;> norm_num [bSign]

private lemma bSign_eq_iff (a b : Bool) :
    2 * (if a = b then (1 : ℚ) else 0) - 1 = bSign a * bSign b := by
  cases a <;> cases b <;> norm_num [bSign]

private lemma bSign_and_mul (a u y : Bool) :
    bSign (a && u) * bSign (a && y) = bSign (a && xor u y) := by
  cases a <;> cases u <;> cases y <;> norm_num [bSign]

private lemma bSign_foldl_xor {ι : Type*} (l : List ι) (f : ι → Bool) (init : Bool) :
    bSign (l.foldl (fun acc x => xor acc (f x)) init) =
      bSign init * (l.map (fun x => bSign (f x))).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, bSign_xor]
    ring

private lemma bSign_finRange_foldl {m : ℕ} (f : Fin m → Bool) :
    bSign ((List.finRange m).foldl (fun acc k => xor acc (f k)) false) =
      ∏ k : Fin m, bSign (f k) := by
  rw [bSign_foldl_xor]
  have h1 : bSign false = 1 := rfl
  rw [h1, one_mul]
  have hprod : ((List.finRange m).map (fun k => bSign (f k))).prod =
      (Finset.univ : Finset (Fin m)).prod (fun k => bSign (f k)) := by
    have hnd : (List.finRange m).Nodup := List.nodup_finRange m
    have hperm : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
      intro k
      simp [List.mem_finRange]
    rw [← (hperm.map (fun k => bSign (f k))).prod_eq]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  exact hprod

private def bitIp {m : ℕ} (α u : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun acc k => xor acc (α k && u k)) false

private lemma sum_walsh_orth {m : ℕ} (u y : Fin m → Bool) :
    (∑ α : Fin m → Bool, bSign (bitIp α u) * bSign (bitIp α y)) =
      if u = y then (Fintype.card (Fin m → Bool) : ℚ) else 0 := by
  have hrew : ∀ α : Fin m → Bool,
      bSign (bitIp α u) * bSign (bitIp α y) = ∏ k : Fin m, bSign (α k && xor (u k) (y k)) := by
    intro α
    dsimp only [bitIp]
    rw [bSign_finRange_foldl, bSign_finRange_foldl, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    exact bSign_and_mul (α k) (u k) (y k)
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (k : Fin m) (b : Bool) => bSign (b && xor (u k) (y k)))]
  by_cases heq : u = y
  · subst heq
    rw [if_pos rfl]
    have hfac : ∀ k : Fin m, (∑ b : Bool, bSign (b && xor (u k) (u k))) = (2 : ℚ) := by
      intro k
      rw [Fintype.sum_bool]
      cases u k <;> norm_num [bSign]
    simp_rw [hfac]
    simp [Finset.prod_const, Fintype.card_bool, Fintype.card_fin]
  · rw [if_neg heq]
    have ⟨k0, hk0⟩ : ∃ k : Fin m, u k ≠ y k := Function.ne_iff.mp heq
    apply Finset.prod_eq_zero (Finset.mem_univ k0)
    rw [Fintype.sum_bool]
    cases hu : u k0 <;> cases hy : y k0
    · exact absurd (hu.trans hy.symm) hk0
    · norm_num [bSign]
    · norm_num [bSign]
    · exact absurd (hu.trans hy.symm) hk0

private lemma walsh_reconstruct {m : ℕ} (F : (Fin m → Bool) → ℚ) (y : Fin m → Bool) :
    (𝔼 u : Fin m → Bool, F u * ∑ α : Fin m → Bool, bSign (bitIp α u) * bSign (bitIp α y)) = F y := by
  simp_rw [sum_walsh_orth]
  simp only [Finset.expect, Finset.card_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  have hsum : (∑ u : Fin m → Bool, F u * if u = y then (Fintype.card (Fin m → Bool) : ℚ) else 0) =
      F y * (Fintype.card (Fin m → Bool) : ℚ) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro u _ hne; simp [hne]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hsum]
  have hcard : (Fintype.card (Fin m → Bool) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

private lemma expect_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    (𝔼 a : α, 𝔼 b : β, f a b) = (𝔼 b : β, 𝔼 a : α, f a b) := by
  simp only [Finset.expect, Finset.card_univ, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext b
  congr 1; ext a
  ring

private lemma expect_sum_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    (𝔼 a : α, ∑ b : β, f a b) = ∑ b : β, 𝔼 a : α, f a b := by
  simp only [Finset.expect, Finset.card_univ, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Finset.mul_sum]
  exact Finset.sum_comm

private lemma bSign_prefix_mask_eq (n j : ℕ) (hj : j < n) (α : Fin j → Bool) (bs : List Bool) :
    let r : Fin n → Bool := fun k => if h : k.1 < j then α ⟨k.1, h⟩ else decide (k.1 = j)
    let y : Fin j → Bool := fun k => bs[k.1]?.getD false
    bSign ((List.finRange n).foldl (fun acc k => xor acc (r k && bs[k.1]?.getD false)) false) =
      bSign (bitIp α y) * bSign (bs[j]?.getD false) := by
  intro r y
  dsimp only [bitIp]
  rw [bSign_finRange_foldl, bSign_finRange_foldl]
  have hsplit : (∏ k : Fin n, bSign (r k && bs[k.1]?.getD false)) =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j), bSign (r k && bs[k.1]?.getD false)) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < j), bSign (r k && bs[k.1]?.getD false)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  congr 1
  · refine Finset.prod_bij (fun (k : Fin n) (hk : k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j)) =>
        (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin j)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k1 _ k2 _ heq; exact Fin.ext (congrArg (fun x : Fin j => x.1) heq)
    · intro k _
      refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    · intro k hk
      have hlt : k.1 < j := (Finset.mem_filter.mp hk).2
      simp [r, y, hlt]
  · rw [Finset.prod_eq_single (⟨j, hj⟩ : Fin n)]
    · simp [r]
    · intro k hk hne
      have hge : ¬ k.1 < j := (Finset.mem_filter.mp hk).2
      have hne' : k.1 ≠ j := fun h => hne (Fin.ext h)
      simp [r, hge, hne', bSign]
    · intro hnot; simp at hnot

private lemma vv_xor_bound (n : ℕ) (hn : 1 ≤ n)
    (f B P : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ)
    (hf_len : f.2.length = 8 * n) (hB_len : B.2.length = n)
    (j : ℕ) (hj : j < n) (hPlen : P.1.length ≤ 2 ^ (3 * n + 2))
    (hXOR :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      ∀ r : Fin n → Bool, (∃ k : Fin n, r k = true) →
        ∀ Q : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, Q.1.length ≤ 2 ^ (3 * n + 3) →
          (𝔼 s : Fin (8 * n) → Bool,
            if run Q (run f (List.ofFn s)) =
               [(List.finRange n).foldl (fun acc k => xor acc (r k && (run B (List.ofFn s))[k.1]?.getD false)) false]
            then (1 : ℚ) else 0) ≤
            1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)))
    (hWrap :
      let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
        let wires := c.1.foldl (fun w gt =>
          w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
        c.2.map (fun i => wires[i]?.getD false)
      P.2.length = 1 →
      ∀ u : List Bool, u.length = j → ∀ flip : Bool,
        ∃ Q : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ, Q.1.length ≤ P.1.length + 3 ∧
          ∀ x : List Bool, x.length = 8 * n →
            run Q x = [xor ((run P (x ++ u))[0]?.getD false) flip]) :
    let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := c.1.foldl (fun w gt =>
        w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
      c.2.map (fun i => wires[i]?.getD false)
    (𝔼 s : Fin (8 * n) → Bool,
      if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
         [(run B (List.ofFn s))[j]?.getD false]
      then (1 : ℚ) else 0) ≤
      1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
  intro run
  by_cases hP2 : P.2.length = 1
  · have hP_sing : ∀ z : List Bool, run P z = [(run P z)[0]?.getD false] := by
      intro z
      rcases List.length_eq_one_iff.mp hP2 with ⟨o, ho⟩
      simp [run, ho]
    have hB_run_len : ∀ s : Fin (8 * n) → Bool, (run B (List.ofFn s)).length = n := by
      intro s; simp [run, hB_len]
    have hf_run_len : ∀ s : Fin (8 * n) → Bool, (run f (List.ofFn s)).length = 8 * n := by
      intro s; simp [run, hf_len]
    let pOut : List Bool → Bool := fun z => (run P z)[0]?.getD false
    let yOf : (Fin (8 * n) → Bool) → (Fin j → Bool) := fun s k =>
      (run B (List.ofFn s))[k.1]?.getD false
    have hyOf_eq : ∀ s : Fin (8 * n) → Bool,
        List.ofFn (yOf s) = (run B (List.ofFn s)).take j := by
      intro s
      apply List.ext_getElem?
      intro k
      by_cases hk : k < j
      · have hkn : k < (run B (List.ofFn s)).length := by rw [hB_run_len s]; omega
        rw [List.getElem?_ofFn, dif_pos hk, List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hkn]
        simp [yOf, List.getElem?_eq_getElem hkn]
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by rw [List.length_take, hB_run_len s]; omega)]
    let rMask : (Fin j → Bool) → (Fin n → Bool) := fun α k =>
      if h : k.1 < j then α ⟨k.1, h⟩ else decide (k.1 = j)
    let rhsBit : (Fin j → Bool) → (Fin (8 * n) → Bool) → Bool := fun α s =>
      (List.finRange n).foldl
        (fun acc k => xor acc (rMask α k && (run B (List.ofFn s))[k.1]?.getD false)) false
    have hIdent :
        2 * (𝔼 s : Fin (8 * n) → Bool,
          if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
             [(run B (List.ofFn s))[j]?.getD false]
          then (1 : ℚ) else 0) - 1 =
        ∑ α : Fin j → Bool, 𝔼 u : Fin j → Bool, 𝔼 s : Fin (8 * n) → Bool,
          bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
            bSign (rhsBit α s) := by
      have hL :
          2 * (𝔼 s : Fin (8 * n) → Bool,
            if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
               [(run B (List.ofFn s))[j]?.getD false]
            then (1 : ℚ) else 0) - 1 =
          𝔼 s : Fin (8 * n) → Bool,
            bSign (pOut (run f (List.ofFn s) ++ List.ofFn (yOf s))) *
              bSign ((run B (List.ofFn s))[j]?.getD false) := by
        rw [Finset.mul_expect]
        conv_lhs => rhs; rw [← Fintype.expect_const (ι := Fin (8 * n) → Bool) (1 : ℚ)]
        rw [← Finset.expect_sub_distrib]
        congr 1; ext s
        rw [← hyOf_eq s, hP_sing (run f (List.ofFn s) ++ List.ofFn (yOf s))]
        simp only [List.singleton_inj]
        exact bSign_eq_iff (pOut (run f (List.ofFn s) ++ List.ofFn (yOf s)))
          ((run B (List.ofFn s))[j]?.getD false)
      rw [hL]
      have hpt : ∀ s : Fin (8 * n) → Bool,
          bSign (pOut (run f (List.ofFn s) ++ List.ofFn (yOf s))) *
            bSign ((run B (List.ofFn s))[j]?.getD false) =
          𝔼 u : Fin j → Bool, ∑ α : Fin j → Bool,
            bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
              bSign (rhsBit α s) := by
        intro s
        have hw := walsh_reconstruct (fun u : Fin j → Bool =>
          bSign (pOut (run f (List.ofFn s) ++ List.ofFn u))) (yOf s)
        rw [← hw, Finset.expect_mul]
        congr 1; ext u
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro α _
        have hrm := bSign_prefix_mask_eq n j hj α (run B (List.ofFn s))
        change bSign (rhsBit α s) =
          bSign (bitIp α (yOf s)) * bSign ((run B (List.ofFn s))[j]?.getD false) at hrm
        rw [bSign_xor, hrm]
        ring
      simp_rw [hpt]
      rw [expect_comm (α := Fin (8 * n) → Bool) (β := Fin j → Bool)]
      conv_lhs =>
        arg 2; ext u
        rw [expect_sum_comm]
      exact expect_sum_comm _
    have hTermBound : ∀ (α u : Fin j → Bool),
        (𝔼 s : Fin (8 * n) → Bool,
          bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
            bSign (rhsBit α s)) ≤
        2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) := by
      intro α u
      obtain ⟨Q, hQlen, hQeq⟩ := hWrap hP2 (List.ofFn u) (by simp) (bitIp α u)
      have hQlen2 : Q.1.length ≤ 2 ^ (3 * n + 3) := by
        have hpow5 : 2 ^ 5 ≤ 2 ^ (3 * n + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow3 : 2 ^ (3 * n + 3) = 2 ^ (3 * n + 2) + 2 ^ (3 * n + 2) := by
          rw [pow_succ, mul_two]
        omega
      have hr_ne : ∃ k : Fin n, rMask α k = true := by
        refine ⟨⟨j, hj⟩, ?_⟩
        simp [rMask]
      have hQsec :
          (𝔼 s : Fin (8 * n) → Bool,
            if run Q (run f (List.ofFn s)) = [rhsBit α s] then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) :=
        hXOR (rMask α) hr_ne Q hQlen2
      have hEqQ :
          (𝔼 s : Fin (8 * n) → Bool,
            bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
              bSign (rhsBit α s)) =
          2 * (𝔼 s : Fin (8 * n) → Bool,
            if run Q (run f (List.ofFn s)) = [rhsBit α s] then (1 : ℚ) else 0) - 1 := by
        rw [Finset.mul_expect]
        conv_rhs => rhs; rw [← Fintype.expect_const (ι := Fin (8 * n) → Bool) (1 : ℚ)]
        rw [← Finset.expect_sub_distrib]
        congr 1; ext s
        have hQ_s : run Q (run f (List.ofFn s)) =
            [xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)] :=
          hQeq (run f (List.ofFn s)) (hf_run_len s)
        rw [hQ_s]
        simp only [List.singleton_inj]
        exact (bSign_eq_iff (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u))
          (rhsBit α s)).symm
      rw [hEqQ]
      have hdiv : 2 * (1 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))) =
          2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) := by ring
      linarith
    have hAvg : ∀ α : Fin j → Bool,
        (𝔼 u : Fin j → Bool, 𝔼 s : Fin (8 * n) → Bool,
          bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
            bSign (rhsBit α s)) ≤
        2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) := by
      intro α
      calc _ ≤ 𝔼 _u : Fin j → Bool, (2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))) :=
            Finset.expect_le_expect (fun u _ => hTermBound α u)
        _ = 2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) := Fintype.expect_const _
    have hSum :
        (∑ α : Fin j → Bool, 𝔼 u : Fin j → Bool, 𝔼 s : Fin (8 * n) → Bool,
          bSign (xor (pOut (run f (List.ofFn s) ++ List.ofFn u)) (bitIp α u)) *
            bSign (rhsBit α s)) ≤
        2 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
      calc _ ≤ ∑ _α : Fin j → Bool, (2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))) :=
            Finset.sum_le_sum (fun α _ => hAvg α)
        _ = (2 : ℚ) ^ j * (2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℚ) ^ n * (2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))) := by
            have hpow : (2 : ℚ) ^ j ≤ (2 : ℚ) ^ n := by
              exact pow_le_pow_right₀ (by norm_num) (le_of_lt hj)
            have hnn : (0 : ℚ) ≤ 2 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n)) := by positivity
            exact mul_le_mul_of_nonneg_right hpow hnn
        _ = 2 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by
            have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h20 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
            have h22 : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
              rw [two_mul, pow_add]
            rw [h22]
            field_simp [hn0, h20]
    rw [← hIdent] at hSum
    have hdiv : 2 * (1 / (288 * (n : ℚ) * (2 : ℚ) ^ n)) =
        2 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by ring
    linarith
  · have hzero : ∀ s : Fin (8 * n) → Bool,
        (if run P (run f (List.ofFn s) ++ (run B (List.ofFn s)).take j) =
            [(run B (List.ofFn s))[j]?.getD false]
         then (1 : ℚ) else 0) = 0 := by
      intro s
      rw [if_neg]
      intro h
      have hlen := congrArg List.length h
      simp [run] at hlen
      exact hP2 hlen
    simp_rw [hzero]
    rw [Fintype.expect_const]
    have hnn : (0 : ℚ) ≤ 1 / (288 * (n : ℚ) * (2 : ℚ) ^ n) := by positivity
    linarith

/-- Vazirani-Vazirani XOR hard-core condition for an `8*n → 8*n` NAND bijection `f` and `n`-bit
NAND predicate `B`: every non-empty XOR linear combination of `B`'s `n` output bits is
unpredictable from `f(s)` alone within `1/2 + 1 / (288 * n * 2^(2*n))` by `2^(3*n + 3)`-gate
circuits. -/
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
    ∀ r : Fin n → Bool, (∃ k : Fin n, r k = true) →
      ∀ Q : MultiCircuit, Q.1.length ≤ 2 ^ (3 * n + 3) →
        (𝔼 s : Fin (8 * n) → Bool,
          if run Q (run f (List.ofFn s)) =
             [(List.finRange n).foldl (fun acc k => xor acc (r k && (run B (List.ofFn s))[k.1]?.getD false)) false]
          then (1 : ℚ) else 0) ≤
          1 / 2 + 1 / (288 * (n : ℚ) * (2 : ℚ) ^ (2 * n))

/-- Suffix-hardwiring and XOR-flip `MultiCircuit` wrapper: for any 1-output circuit `P`, suffix
`u` of length `j < n`, and bit `flip`, builds a circuit `Q` of size `≤ P.1.length + 3` computing
`[xor ((run P (x ++ u))[0]?.getD false) flip]` on `8*n`-bit inputs `x`. -/
def H2 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w gt =>
      w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  ∀ n ≥ 1, ∀ j < n, ∀ P : MultiCircuit, P.2.length = 1 →
    ∀ u : List Bool, u.length = j → ∀ flip : Bool,
    ∃ Q : MultiCircuit, Q.1.length ≤ P.1.length + 3 ∧
      ∀ x : List Bool, x.length = 8 * n →
        run Q x = [xor ((run P (x ++ u))[0]?.getD false) flip]

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hXOR hWrap N
  obtain ⟨n, hn, f, B, hfnand, hflen, hfsize, hfbij, hBnand, hBlen, hBsize, hBxor⟩ := hXOR (max N 1)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, hnN, f, B, hfnand, hflen, hfsize, hfbij, hBnand, hBlen, hBsize, ?_⟩
  intro j hj P hPlen
  exact vv_xor_bound n hn1 f B P hflen hBlen j hj hPlen hBxor (hWrap n hn1 j hj P)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
