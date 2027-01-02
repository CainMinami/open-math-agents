import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R1.H1

/-!
# 2-Step Blum-Micali PRG Composition (`n -> n + (n + 1) / 2` to `n -> 2 * n`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1.H1` (existence of a length-doubling
non-uniform PRG `x ↦ h₁ x ++ h₂ x` against deterministic polynomial-time advice tests) to
existence of a half-stretch PRG `g : {0,1}^n -> {0,1}^{n + (n + 1) / 2}` (`H1`) via two calls to
`g` (no loop) and a 2-step hybrid argument packing `r₁` into polynomial advice (`advice + X`),
isolating machine-model closure into `H2` (generator) and `H3` (hybrid tests).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1_H1_R1

open Turing Finset

private def finProdEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  invFun u := (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨a + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp only [i.isLt, ↓reduceDIte]
    · simp only [show ¬(a + i.val < a) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv u := by
    ext i
    by_cases h : i.val < a
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

private lemma ofFn_finProdEquiv (a b : ℕ) (x : Fin a → Bool) (y : Fin b → Bool) :
    List.ofFn (finProdEquiv a b (x, y)) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, finProdEquiv, Equiv.coe_fn_mk]
    by_cases h : i < a
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; ext; simp

private lemma card_filter_add (a b : ℕ) (P : List Bool → Bool) :
    (Finset.univ.filter fun u : Fin (a + b) → Bool => P (List.ofFn u) = true).card =
      ∑ x : Fin a → Bool,
        (Finset.univ.filter fun y : Fin b → Bool => P (List.ofFn x ++ List.ofFn y) = true).card := by
  have h1 : (Finset.univ.filter fun u : Fin (a + b) → Bool => P (List.ofFn u) = true).card =
      (Finset.univ.filter fun p : (Fin a → Bool) × (Fin b → Bool) =>
        P (List.ofFn p.1 ++ List.ofFn p.2) = true).card := by
    refine Finset.card_bij (fun u _ => (finProdEquiv a b).symm u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have heq := ofFn_finProdEquiv a b ((finProdEquiv a b).symm u).1 ((finProdEquiv a b).symm u).2
      rw [← heq]
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hu
    · intro u1 _ u2 _ h
      exact (finProdEquiv a b).symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨finProdEquiv a b p, ?_, (finProdEquiv a b).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show p = (p.1, p.2) from rfl, ofFn_finProdEquiv]
      exact hp
  rw [h1]
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

private lemma card_filter_cast {a b : ℕ} (h : a = b) (P : List Bool → Bool) :
    (Finset.univ.filter fun u : Fin a → Bool => P (List.ofFn u) = true).card =
      (Finset.univ.filter fun u : Fin b → Bool => P (List.ofFn u) = true).card := by
  subst h; rfl

private lemma hybrid1_card_eq (g : List Bool → List Bool)
    (test : ℕ × List Bool × List Bool → Bool) (n : ℕ) (hn : 1 ≤ n) (r : List Bool) :
    (Finset.univ.filter fun u : Fin (n + (n + 1) / 2) → Bool =>
      let v := g ((List.ofFn u).take n)
      test (n, v.take n ++ (((List.ofFn u).drop n) ++ (v.drop n)).take n, r) = true).card =
    ∑ r₁ : Fin ((n + 1) / 2) → Bool,
      (Finset.univ.filter fun s₁ : Fin n → Bool =>
        let rpack := List.ofFn r₁ ++ List.replicate (n - (n + 1) / 2) false ++ r
        test (n, (g (List.ofFn s₁)).take n ++
          ((rpack.take ((n + 1) / 2)) ++ (g (List.ofFn s₁)).drop n).take n,
          rpack.drop n) = true).card := by
  have hq : (n + 1) / 2 ≤ n := by omega
  rw [card_filter_add n ((n + 1) / 2) (fun u =>
    let v := g (u.take n)
    test (n, v.take n ++ ((u.drop n) ++ (v.drop n)).take n, r))]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ => ?_
  have ht1 : (List.ofFn s₁ ++ List.ofFn r₁).take n = List.ofFn s₁ := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hd1 : (List.ofFn s₁ ++ List.ofFn r₁).drop n = List.ofFn r₁ := by
    rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append, List.length_ofFn,
        Nat.sub_self, List.drop_zero]
  have ht2 : (List.ofFn r₁ ++ List.replicate (n - (n + 1) / 2) false ++ r).take ((n + 1) / 2) =
      List.ofFn r₁ := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hd2 : (List.ofFn r₁ ++ List.replicate (n - (n + 1) / 2) false ++ r).drop n = r := by
    have hlen : (List.ofFn r₁ ++ List.replicate (n - (n + 1) / 2) false).length = n := by
      simp only [List.length_append, List.length_ofFn, List.length_replicate]; omega
    rw [List.drop_append, List.drop_of_length_le (le_of_eq hlen), List.nil_append, hlen,
        Nat.sub_self, List.drop_zero]
  rw [ht1, hd1, ht2, hd2]

private lemma hybrid2_ratio_eq (test : ℕ × List Bool × List Bool → Bool)
    (n : ℕ) (hn : 1 ≤ n) (r : List Bool) :
    ((∑ r₁ : Fin ((n + 1) / 2) → Bool,
      (Finset.univ.filter fun v : Fin (n + (n + 1) / 2) → Bool =>
        let rpack := List.ofFn r₁ ++ List.replicate (n - (n + 1) / 2) false ++ r
        test (n, (List.ofFn v).take n ++
          ((rpack.take ((n + 1) / 2)) ++ (List.ofFn v).drop n).take n,
          rpack.drop n) = true).card : ℕ) : ℚ) /
      (2 : ℚ) ^ (n + 2 * ((n + 1) / 2)) =
    ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
      test (n, List.ofFn y, r) = true).card : ℚ) / (2 : ℚ) ^ (2 * n) := by
  set q := (n + 1) / 2
  set d := 2 * q - n
  have hq : q ≤ n := by omega
  have hqd : (n - q) + d = q := by omega
  have hqn : q + (n - q) = n := by omega
  have h2n : n + n = 2 * n := by omega
  have hpow_eq : n + 2 * q = 2 * n + d := by omega
  have hsum :
      ∑ r₁ : Fin q → Bool,
        (Finset.univ.filter fun v : Fin (n + q) → Bool =>
          let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ r
          test (n, (List.ofFn v).take n ++
            ((rpack.take q) ++ (List.ofFn v).drop n).take n,
            rpack.drop n) = true).card =
      2 ^ d * (Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        test (n, List.ofFn y, r) = true).card := by
    have hstep1 : ∀ r₁ : Fin q → Bool,
        (Finset.univ.filter fun v : Fin (n + q) → Bool =>
          let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ r
          test (n, (List.ofFn v).take n ++
            ((rpack.take q) ++ (List.ofFn v).drop n).take n,
            rpack.drop n) = true).card =
        ∑ r₂ : Fin n → Bool,
          (Finset.univ.filter fun r₃ : Fin q → Bool =>
            test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃).take n, r) = true).card := by
      intro r₁
      have ht2 : (List.ofFn r₁ ++ List.replicate (n - q) false ++ r).take q = List.ofFn r₁ := by
        rw [List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hd2 : (List.ofFn r₁ ++ List.replicate (n - q) false ++ r).drop n = r := by
        have hlen : (List.ofFn r₁ ++ List.replicate (n - q) false).length = n := by
          simp only [List.length_append, List.length_ofFn, List.length_replicate]; omega
        rw [List.drop_append, List.drop_of_length_le (le_of_eq hlen), List.nil_append, hlen,
            Nat.sub_self, List.drop_zero]
      simp only [ht2, hd2]
      rw [card_filter_add n q (fun v => test (n, v.take n ++ (List.ofFn r₁ ++ v.drop n).take n, r))]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      congr 1; ext r₃
      have htk : (List.ofFn r₂ ++ List.ofFn r₃).take n = List.ofFn r₂ := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdr : (List.ofFn r₂ ++ List.ofFn r₃).drop n = List.ofFn r₃ := by
        rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append, List.length_ofFn,
            Nat.sub_self, List.drop_zero]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htk, hdr]
    have hstep2 : ∀ (r₁ : Fin q → Bool) (r₂ : Fin n → Bool),
        (Finset.univ.filter fun r₃ : Fin q → Bool =>
          test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃).take n, r) = true).card =
        2 ^ d * (Finset.univ.filter fun r₃a : Fin (n - q) → Bool =>
          test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃a), r) = true).card := by
      intro r₁ r₂
      rw [card_filter_cast hqd.symm (fun w => test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ w).take n, r)),
          card_filter_add (n - q) d (fun w => test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ w).take n, r))]
      have htake : ∀ (r₃a : Fin (n - q) → Bool) (r₃b : Fin d → Bool),
          (List.ofFn r₁ ++ (List.ofFn r₃a ++ List.ofFn r₃b)).take n = List.ofFn r₁ ++ List.ofFn r₃a := by
        intro r₃a r₃b
        have hlen : (List.ofFn r₁ ++ List.ofFn r₃a).length = n := by
          simp only [List.length_append, List.length_ofFn]; omega
        rw [← List.append_assoc, List.take_append_of_le_length (le_of_eq hlen.symm),
            List.take_of_length_le (le_of_eq hlen)]
      have hconst : ∀ r₃a : Fin (n - q) → Bool,
          (Finset.univ.filter fun r₃b : Fin d → Bool =>
            test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ (List.ofFn r₃a ++ List.ofFn r₃b)).take n, r) = true).card =
          if test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃a), r) = true then 2 ^ d else 0 := by
        intro r₃a
        simp only [htake]
        by_cases h : test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃a), r) = true
        · simp [h]
        · simp [h]
      simp_rw [hconst]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    calc
      ∑ r₁ : Fin q → Bool,
          (Finset.univ.filter fun v : Fin (n + q) → Bool =>
            let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ r
            test (n, (List.ofFn v).take n ++
              ((rpack.take q) ++ (List.ofFn v).drop n).take n,
              rpack.drop n) = true).card
          = ∑ r₁ : Fin q → Bool, ∑ r₂ : Fin n → Bool,
              2 ^ d * (Finset.univ.filter fun r₃a : Fin (n - q) → Bool =>
                test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃a), r) = true).card := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [hstep1 r₁]
            refine Finset.sum_congr rfl fun r₂ _ => hstep2 r₁ r₂
      _ = 2 ^ d * ∑ r₂ : Fin n → Bool, ∑ r₁ : Fin q → Bool,
            (Finset.univ.filter fun r₃a : Fin (n - q) → Bool =>
              test (n, List.ofFn r₂ ++ (List.ofFn r₁ ++ List.ofFn r₃a), r) = true).card := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
      _ = 2 ^ d * ∑ r₂ : Fin n → Bool,
            (Finset.univ.filter fun w : Fin n → Bool =>
              test (n, List.ofFn r₂ ++ List.ofFn w, r) = true).card := by
            congr 1
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [← card_filter_add q (n - q) (fun w => test (n, List.ofFn r₂ ++ w, r))]
            exact card_filter_cast hqn (fun w => test (n, List.ofFn r₂ ++ w, r))
      _ = 2 ^ d * (Finset.univ.filter fun y : Fin (2 * n) → Bool =>
            test (n, List.ofFn y, r) = true).card := by
            rw [← card_filter_add n n (fun y => test (n, y, r))]
            exact congrArg (2 ^ d * ·) (card_filter_cast h2n (fun y => test (n, y, r)))
  rw [hsum, hpow_eq, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hd_ne : ((2 : ℚ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  field_simp [hd_ne]

private lemma avg_fin_bool_lt (n q : ℕ) (A B : (Fin q → Bool) → ℕ) (ε : ℚ)
    (hpt : ∀ r₁ : Fin q → Bool, (A r₁ : ℚ) / (2 : ℚ) ^ n < (B r₁ : ℚ) / (2 : ℚ) ^ (n + q) + ε) :
    ((∑ r₁ : Fin q → Bool, A r₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n + q) <
      ((∑ r₁ : Fin q → Bool, B r₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n + 2 * q) + ε := by
  have hsum : ∑ r₁ : Fin q → Bool, ((A r₁ : ℚ) / (2 : ℚ) ^ n) <
      ∑ r₁ : Fin q → Bool, ((B r₁ : ℚ) / (2 : ℚ) ^ (n + q) + ε) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r₁ _ => hpt r₁)
  have h2q_pos : (0 : ℚ) < (2 : ℚ) ^ q := pow_pos (by norm_num) q
  have hdiv := div_lt_div_of_pos_right hsum h2q_pos
  have hL : (∑ r₁ : Fin q → Bool, ((A r₁ : ℚ) / (2 : ℚ) ^ n)) / (2 : ℚ) ^ q =
      ((∑ r₁ : Fin q → Bool, A r₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n + q) := by
    rw [← Finset.sum_div, div_div, ← pow_add, Nat.cast_sum]
  have hR : (∑ r₁ : Fin q → Bool, ((B r₁ : ℚ) / (2 : ℚ) ^ (n + q) + ε)) / (2 : ℚ) ^ q =
      ((∑ r₁ : Fin q → Bool, B r₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n + 2 * q) + ε := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, add_div, ← Finset.sum_div,
        div_div, ← pow_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    have h2q_ne : ((2 : ℚ) ^ q) ≠ 0 := ne_of_gt h2q_pos
    rw [mul_div_cancel_left₀ _ h2q_ne, show n + q + q = n + 2 * q by omega]
  rwa [hL, hR] at hdiv

/-- Existence of a half-stretch (`n -> n + (n + 1) / 2`) non-uniform pseudorandom generator against
deterministic polynomial-time tests with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) ∧
    (∀ x, (g x).length = x.length + (x.length + 1) / 2) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, g (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n <
        ((Finset.univ.filter fun y : Fin (n + (n + 1) / 2) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (n + (n + 1) / 2) +
          (1 / (n : ℚ) ^ k) / 4

/-- Polynomial-time `TM2` closure of the two length-preserving halves `h₁ g` and `h₂ g` formed by
two-step Blum-Micali composition of a half-stretch PRG `g`. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => (g ((g x).take x.length)).take x.length)) ∧
    Nonempty (TM2ComputableInPolyTime id id (fun x =>
      (((g x).drop x.length) ++ ((g ((g x).take x.length)).drop x.length)).take x.length))

/-- Polynomial-time `TM2` closure of the two hybrid distinguishers `test₁ g test` and `test₂ test`
for the two-step Blum-Micali PRG composition. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (g : List Bool → List Bool) (test : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) (fun p =>
      let v := g (p.2.1.take p.1)
      test (p.1, v.take p.1 ++ ((p.2.1.drop p.1) ++ (v.drop p.1)).take p.1, p.2.2))) ∧
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) (fun p =>
      test (p.1, p.2.1.take p.1 ++ ((p.2.2.take ((p.1 + 1) / 2)) ++ p.2.1.drop p.1).take p.1,
        p.2.2.drop p.1)))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨g, hg, hglen, hgsec⟩ := h1
  obtain ⟨hh1, hh2⟩ := h2 g hg
  let h₁ : List Bool → List Bool := fun x => (g ((g x).take x.length)).take x.length
  let h₂ : List Bool → List Bool := fun x =>
    (((g x).drop x.length) ++ ((g ((g x).take x.length)).drop x.length)).take x.length
  have hlen1 : ∀ x, (h₁ x).length = x.length := by
    intro x
    have hl1 : ((g x).take x.length).length = x.length := by
      rw [List.length_take, hglen x]; omega
    dsimp only [h₁]
    rw [List.length_take, hglen _, hl1]; omega
  have hlen2 : ∀ x, (h₂ x).length = x.length := by
    intro x
    have hl1 : ((g x).take x.length).length = x.length := by
      rw [List.length_take, hglen x]; omega
    dsimp only [h₂]
    rw [List.length_take, List.length_append, List.length_drop, List.length_drop, hglen x, hglen _, hl1]
    omega
  refine ⟨h₁, h₂, hh1, hh2, hlen1, hlen2, ?_⟩
  intro test advice cT _ k
  obtain ⟨ht1, ht2⟩ := h3 g test hg ⟨cT⟩
  obtain ⟨N₁, hN₁pos, hsec1⟩ := hgsec _ advice ht1 k
  obtain ⟨N₂, hN₂pos, hsec2⟩ := hgsec _ (advice + Polynomial.X) ht2 k
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁pos (le_max_left _ _), fun n hn r => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 1 ≤ n := by omega
  set q := (n + 1) / 2
  have hq : q ≤ n := by omega
  have hstep1 := hsec1 n hn1 r
  have hlhs_eq :
      (Finset.univ.filter fun x : Fin n → Bool =>
        test (n, h₁ (List.ofFn x) ++ h₂ (List.ofFn x), List.ofFn r) = true).card =
      (Finset.univ.filter fun x : Fin n → Bool =>
        let v := g ((g (List.ofFn x)).take n)
        test (n, v.take n ++ (((g (List.ofFn x)).drop n) ++ (v.drop n)).take n, List.ofFn r) = true).card := by
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h₁, h₂, List.length_ofFn]
  have hstep2_pt : ∀ r₁ : Fin q → Bool,
      ((Finset.univ.filter fun s₁ : Fin n → Bool =>
        let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
        test (n, (g (List.ofFn s₁)).take n ++
          ((rpack.take q) ++ (g (List.ofFn s₁)).drop n).take n,
          rpack.drop n) = true).card : ℚ) / 2 ^ n <
      ((Finset.univ.filter fun v : Fin (n + q) → Bool =>
        let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
        test (n, (List.ofFn v).take n ++
          ((rpack.take q) ++ (List.ofFn v).drop n).take n,
          rpack.drop n) = true).card : ℚ) / 2 ^ (n + q) +
        (1 / (n : ℚ) ^ k) / 4 := by
    intro r₁
    have heval : (advice + Polynomial.X).eval n = n + advice.eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_X]; omega
    let rpackList : List Bool := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
    have hrpack_len : rpackList.length = (advice + Polynomial.X).eval n := by
      dsimp only [rpackList]
      simp only [List.length_append, List.length_ofFn, List.length_replicate, heval]
      omega
    let rpackFn : Fin ((advice + Polynomial.X).eval n) → Bool :=
      fun i => rpackList[i.val]'(by omega)
    have hrpack_ofFn : List.ofFn rpackFn = rpackList := by
      apply List.ext_getElem
      · simp [hrpack_len]
      · intro i hi1 hi2
        simp [rpackFn]
    have hspec := hsec2 n hn2 rpackFn
    simpa only [hrpack_ofFn] using hspec
  have havg_lt := avg_fin_bool_lt n q
    (fun r₁ => (Finset.univ.filter fun s₁ : Fin n → Bool =>
      let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
      test (n, (g (List.ofFn s₁)).take n ++
        ((rpack.take q) ++ (g (List.ofFn s₁)).drop n).take n,
        rpack.drop n) = true).card)
    (fun r₁ => (Finset.univ.filter fun v : Fin (n + q) → Bool =>
      let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
      test (n, (List.ofFn v).take n ++
        ((rpack.take q) ++ (List.ofFn v).drop n).take n,
        rpack.drop n) = true).card)
    ((1 / (n : ℚ) ^ k) / 4)
    hstep2_pt
  have hhyb1 := hybrid1_card_eq g test n hn_pos (List.ofFn r)
  have hhyb2 := hybrid2_ratio_eq test n hn_pos (List.ofFn r)
  rw [hlhs_eq]
  have hcomb :
      ((Finset.univ.filter fun x : Fin n → Bool =>
        let v := g ((g (List.ofFn x)).take n)
        test (n, v.take n ++ (((g (List.ofFn x)).drop n) ++ (v.drop n)).take n, List.ofFn r) = true).card : ℚ) / 2 ^ n <
      ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) +
        ((1 / (n : ℚ) ^ k) / 4 + (1 / (n : ℚ) ^ k) / 4) := by
    have h1' :
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let v := g ((g (List.ofFn x)).take n)
          test (n, v.take n ++ (((g (List.ofFn x)).drop n) ++ (v.drop n)).take n, List.ofFn r) = true).card : ℚ) / 2 ^ n <
        ((∑ r₁ : Fin q → Bool,
          (Finset.univ.filter fun s₁ : Fin n → Bool =>
            let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
            test (n, (g (List.ofFn s₁)).take n ++
              ((rpack.take q) ++ (g (List.ofFn s₁)).drop n).take n,
              rpack.drop n) = true).card : ℕ) : ℚ) / (2 : ℚ) ^ (n + q) +
          (1 / (n : ℚ) ^ k) / 4 := by
      simpa only [hhyb1] using hstep1
    have h2' :
        ((∑ r₁ : Fin q → Bool,
          (Finset.univ.filter fun s₁ : Fin n → Bool =>
            let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
            test (n, (g (List.ofFn s₁)).take n ++
              ((rpack.take q) ++ (g (List.ofFn s₁)).drop n).take n,
              rpack.drop n) = true).card : ℕ) : ℚ) / (2 : ℚ) ^ (n + q) <
        ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) +
          (1 / (n : ℚ) ^ k) / 4 := by
      have hhyb2' :
          ((∑ r₁ : Fin q → Bool,
            (Finset.univ.filter fun v : Fin (n + q) → Bool =>
              let rpack := List.ofFn r₁ ++ List.replicate (n - q) false ++ List.ofFn r
              test (n, (List.ofFn v).take n ++
                ((rpack.take q) ++ (List.ofFn v).drop n).take n,
                rpack.drop n) = true).card : ℕ) : ℚ) / (2 : ℚ) ^ (n + 2 * q) =
          ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
            test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (2 * n) := hhyb2
      rwa [hhyb2'] at havg_lt
    linarith
  have hhalf : (1 / (n : ℚ) ^ k) / 4 + (1 / (n : ℚ) ^ k) / 4 = (1 / (n : ℚ) ^ k) / 2 := by ring
  rwa [hhalf] at hcomb

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R1_H1_R1
