import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1
-- Credit: @Zauberio

/-!
# 2-Bit Hard-Core Predicate for a Length-Preserving One-Way Permutation → Overlapping-Support Sampler Indistinguishability (`R1.H2.R1.H2.R2.H1.R3`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1` to the existence of an injective
length-preserving polynomial-time permutation `f : {0,1}^n → {0,1}^n` together with a 2-bit
hard-core predicate `(h₁, h₂)` such that `(f(s), h₁(s), h₂(s))` is computationally
indistinguishable (with one-sided advantage `< 1/2`) from `(f(s), u₁, u₂)` for uniform `u₁, u₂`.

Setting (for `x.length ≥ 2`, `r = x.take (x.length - 2)`):
* `A(x) = f(r) ++ [h₁(r), h₂(r)]`,
* `B(x) = f(r) ++ x.drop (x.length - 2)`.
Because `f` is injective and length-preserving, `B` is injective on `{0,1}^n`, giving fiber
sum `∑_{y ∈ V} f_B(y)^2 = 2^n`, while `A` ignores the last 2 bits (`|U| ≤ 2^(n - 2)`), so
`4 * |U ∩ V| * ∑ f_B(y)^2 ≤ 4 * 2^(n - 2) * 2^n = (2^n)^2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3

open ComplexityTheory Finset

private lemma take_ofFn_eq {n k : ℕ} (hk : k ≤ n) (s : Fin n → Bool) :
    (List.ofFn s).take k = List.ofFn (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    simp [List.getElem_take, List.getElem_ofFn]

private lemma drop_ofFn_last2 (k : ℕ) (s : Fin (k + 2) → Bool) :
    (List.ofFn s).drop k = [s ⟨k, by omega⟩, s ⟨k + 1, by omega⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 2 := by simpa using h2
    interval_cases i <;>
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_zero,
        List.getElem_cons_succ, add_zero]

private def splitLast2 (k : ℕ) : (Fin (k + 2) → Bool) ≃ (Fin k → Bool) × (Bool × Bool) where
  toFun s := (fun i => s ⟨i.val, by omega⟩, (s ⟨k, by omega⟩, s ⟨k + 1, by omega⟩))
  invFun p i :=
    if h : i.val < k then p.1 ⟨i.val, h⟩
    else if i.val = k then p.2.1
    else p.2.2
  left_inv s := by
    funext i
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2.symm
    · have hi : i.val = k + 1 := by omega
      congr 1; exact Fin.ext hi.symm
  right_inv p := by
    rcases p with ⟨r, b1, b2⟩
    ext i
    · simp [i.isLt]
    · simp
    · simp

private lemma card_filter_take2 (k : ℕ) (P : List Bool → Bool) :
    (univ.filter fun s : Fin (k + 2) → Bool => P ((List.ofFn s).take k) = true).card =
      4 * (univ.filter fun r : Fin k → Bool => P (List.ofFn r) = true).card := by
  let S1 := univ.filter fun s : Fin (k + 2) → Bool => P ((List.ofFn s).take k) = true
  let S2 := (univ.filter fun r : Fin k → Bool => P (List.ofFn r) = true) ×ˢ
    (univ : Finset (Bool × Bool))
  have hcard : S1.card = S2.card := by
    refine Finset.card_bij (fun s _ => splitLast2 k s) ?_ ?_ ?_
    · intro s hs
      have hp : P ((List.ofFn s).take k) = true := (mem_filter.mp hs).2
      rw [take_ofFn_eq (by omega : k ≤ k + 2) s] at hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, mem_univ _⟩
    · intro s₁ _ s₂ _ heq
      exact (splitLast2 k).injective heq
    · intro q hq
      refine ⟨(splitLast2 k).symm q, ?_, (splitLast2 k).apply_symm_apply q⟩
      have hp : P (List.ofFn q.1) = true := (mem_filter.mp (mem_product.mp hq).1).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [take_ofFn_eq (by omega : k ≤ k + 2)]
      have heq : (fun i : Fin k => (splitLast2 k).symm q ⟨i.val, by omega⟩) = q.1 := by
        funext i; simp [splitLast2, i.isLt]
      rw [heq]
      exact hp
  rw [hcard, Finset.card_product]
  have h4 : (univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [h4, mul_comm]

private lemma card_filter_prod2 (k : ℕ) (Q : List Bool → Bool → Bool → Bool) :
    (univ.filter fun s : Fin (k + 2) → Bool =>
      Q ((List.ofFn s).take k) (s ⟨k, by omega⟩) (s ⟨k + 1, by omega⟩) = true).card =
    (univ.filter fun p : (Fin k → Bool) × (Bool × Bool) =>
      Q (List.ofFn p.1) p.2.1 p.2.2 = true).card := by
  refine Finset.card_bij (fun s _ => splitLast2 k s) ?_ ?_ ?_
  · intro s hs
    have hq := (mem_filter.mp hs).2
    rw [take_ofFn_eq (by omega : k ≤ k + 2) s] at hq
    exact mem_filter.mpr ⟨mem_univ _, hq⟩
  · intro s₁ _ s₂ _ heq
    exact (splitLast2 k).injective heq
  · intro p hp
    refine ⟨(splitLast2 k).symm p, ?_, (splitLast2 k).apply_symm_apply p⟩
    have hq := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [take_ofFn_eq (by omega : k ≤ k + 2)]
    have h1 : (fun i : Fin k => (splitLast2 k).symm p ⟨i.val, by omega⟩) = p.1 := by
      funext i; simp [splitLast2, i.isLt]
    have h2 : (splitLast2 k).symm p ⟨k, by omega⟩ = p.2.1 := by simp [splitLast2]
    have h3 : (splitLast2 k).symm p ⟨k + 1, by omega⟩ = p.2.2 := by simp [splitLast2]
    rw [h1, h2, h3]
    exact hq

private lemma sum_sq_inj {n : ℕ} (b : (Fin n → Bool) → List Bool) (hb : Function.Injective b) :
    ∑ y ∈ univ.image b, (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 2 ^ n := by
  have hterm : ∀ y ∈ univ.image b,
      (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 1 := by
    intro y hy
    obtain ⟨s₀, _, rfl⟩ := mem_image.mp hy
    have hfilt : (univ.filter fun s : Fin n → Bool => b s = b s₀) = {s₀} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hb h, fun h => h ▸ rfl⟩
    rw [hfilt, card_singleton]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hb, Finset.card_univ]
  simp [Fintype.card_fun]

/-- Hard core: existence of an injective length-preserving polynomial-time permutation `f`
with a 2-bit hard-core predicate `(h₁, h₂)` such that `(f(s), h₁(s), h₂(s))` is one-sided
`(1/2)`-indistinguishable from `(f(s), u₁, u₂)` at arbitrarily large lengths. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (h₁ h₂ : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime h₁ ∧ IsPolyTime h₂ ∧
    (∀ x : List Bool, (f x).length = x.length) ∧
    (∀ x y : List Bool, x.length = y.length → f x = f y → x = y) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * 4 * (univ.filter fun s : Fin n → Bool =>
        D (f (List.ofFn s) ++ [h₁ (List.ofFn s), h₂ (List.ofFn s)]) = true).card <
      2 * (univ.filter fun p : (Fin n → Bool) × (Bool × Bool) =>
        D (f (List.ofFn p.1) ++ [p.2.1, p.2.2]) = true).card + 2 ^ (n + 2)

/-- Polynomial-time closure for the hard-core sampler `A` and random-pad sampler `B`. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (h₁ h₂ : List Bool → Bool),
    IsPolyTime f → IsPolyTime h₁ → IsPolyTime h₂ →
    IsPolyTime (fun x : List Bool =>
      if x.length < 2 then x
      else f (x.take (x.length - 2)) ++ [h₁ (x.take (x.length - 2)), h₂ (x.take (x.length - 2))]) ∧
    IsPolyTime (fun x : List Bool =>
      if x.length < 2 then x
      else f (x.take (x.length - 2)) ++ x.drop (x.length - 2))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨f, h₁, h₂, hf, hh₁, hh₂, hflen, hfinj, hhc⟩ hWrap
  obtain ⟨hA_poly, hB_poly⟩ := hWrap f h₁ h₂ hf hh₁ hh₂
  let A : List Bool → List Bool := fun x =>
    if x.length < 2 then x
    else f (x.take (x.length - 2)) ++ [h₁ (x.take (x.length - 2)), h₂ (x.take (x.length - 2))]
  let B : List Bool → List Bool := fun x =>
    if x.length < 2 then x
    else f (x.take (x.length - 2)) ++ x.drop (x.length - 2)
  refine ⟨A, B, hA_poly, hB_poly, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [A]
    split_ifs with h
    · rfl
    · simp [hflen, List.length_take]; omega
  · intro x
    dsimp only [B]
    split_ifs with h
    · rfl
    · simp [hflen, List.length_take, List.length_drop]; try omega
  · refine ⟨2, ?_⟩
    intro n hn a b U V
    have hbinj : Function.Injective b := by
      intro s₁ s₂ heq
      dsimp only [b, B] at heq
      rw [List.length_ofFn, List.length_ofFn, if_neg (by omega : ¬ n < 2),
          if_neg (by omega : ¬ n < 2)] at heq
      have hlen_eq : (f ((List.ofFn s₁).take (n - 2))).length =
          (f ((List.ofFn s₂).take (n - 2))).length := by
        simp [hflen, List.length_take]
      obtain ⟨hft, hdp⟩ := List.append_inj heq hlen_eq
      have htk : (List.ofFn s₁).take (n - 2) = (List.ofFn s₂).take (n - 2) :=
        hfinj _ _ (by simp [List.length_take]) hft
      have hfull : List.ofFn s₁ = List.ofFn s₂ := by
        rw [← List.take_append_drop (n - 2) (List.ofFn s₁),
            ← List.take_append_drop (n - 2) (List.ofFn s₂), htk, hdp]
      exact List.ofFn_injective hfull
    have hsum : ∑ y ∈ V, (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 2 ^ n :=
      sum_sq_inj b hbinj
    have hUsub : U ⊆ univ.image (fun r : Fin (n - 2) → Bool =>
        f (List.ofFn r) ++ [h₁ (List.ofFn r), h₂ (List.ofFn r)]) := by
      intro y hy
      obtain ⟨s, _, rfl⟩ := mem_image.mp hy
      have hAeq : a s = f (List.ofFn (fun i : Fin (n - 2) => s ⟨i.val, by omega⟩)) ++
          [h₁ (List.ofFn (fun i : Fin (n - 2) => s ⟨i.val, by omega⟩)),
           h₂ (List.ofFn (fun i : Fin (n - 2) => s ⟨i.val, by omega⟩))] := by
        dsimp only [a, A]
        rw [List.length_ofFn, if_neg (by omega : ¬ n < 2),
            take_ofFn_eq (by omega : n - 2 ≤ n) s]
      rw [hAeq]
      exact mem_image_of_mem _ (mem_univ _)
    have hUcard : U.card ≤ 2 ^ (n - 2) := by
      calc U.card ≤ (univ.image (fun r : Fin (n - 2) → Bool =>
              f (List.ofFn r) ++ [h₁ (List.ofFn r), h₂ (List.ofFn r)])).card :=
            Finset.card_le_card hUsub
        _ ≤ (univ : Finset (Fin (n - 2) → Bool)).card := Finset.card_image_le
        _ = 2 ^ (n - 2) := by simp [Fintype.card_fun]
    have hinter : (U ∩ V).card ≤ 2 ^ (n - 2) :=
      (Finset.card_le_card Finset.inter_subset_left).trans hUcard
    rw [hsum]
    have h4pow : 4 * 2 ^ (n - 2) = 2 ^ n := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← pow_add]
      congr 1; omega
    calc 4 * (U ∩ V).card * 2 ^ n
        ≤ 4 * 2 ^ (n - 2) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hinter)
      _ = 2 ^ n * 2 ^ n := by rw [h4pow]
      _ = (2 ^ n) ^ 2 := (pow_two _).symm
  · intro D hD m
    obtain ⟨k, hk, hgap⟩ := hhc D hD m
    refine ⟨k + 2, by omega, ?_⟩
    have hAcard : (univ.filter fun s : Fin (k + 2) → Bool => D (A (List.ofFn s)) = true).card =
        4 * (univ.filter fun r : Fin k → Bool =>
          D (f (List.ofFn r) ++ [h₁ (List.ofFn r), h₂ (List.ofFn r)]) = true).card := by
      have heq : (univ.filter fun s : Fin (k + 2) → Bool => D (A (List.ofFn s)) = true) =
          (univ.filter fun s : Fin (k + 2) → Bool =>
            D (f ((List.ofFn s).take k) ++ [h₁ ((List.ofFn s).take k), h₂ ((List.ofFn s).take k)]) = true) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, A, List.length_ofFn,
          show ¬ k + 2 < 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
      rw [heq]
      exact card_filter_take2 k (fun xs => D (f xs ++ [h₁ xs, h₂ xs]))
    have hBcard : (univ.filter fun s : Fin (k + 2) → Bool => D (B (List.ofFn s)) = true).card =
        (univ.filter fun p : (Fin k → Bool) × (Bool × Bool) =>
          D (f (List.ofFn p.1) ++ [p.2.1, p.2.2]) = true).card := by
      have heq : (univ.filter fun s : Fin (k + 2) → Bool => D (B (List.ofFn s)) = true) =
          (univ.filter fun s : Fin (k + 2) → Bool =>
            D (f ((List.ofFn s).take k) ++ [s ⟨k, by omega⟩, s ⟨k + 1, by omega⟩]) = true) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, B, List.length_ofFn,
          show ¬ k + 2 < 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega, drop_ofFn_last2]
      rw [heq]
      exact card_filter_prod2 k (fun xs b1 b2 => D (f xs ++ [b1, b2]))
    rw [hAcard, hBcard]
    simpa only [mul_assoc] using hgap

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3
