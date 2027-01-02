import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Prefix-Truncation Reduction: Length-Doubling PRG (`2 * n`) → `2`-Bit Stretch PRG (`n + 2`) (`R1.H2.R1.H2.R2.H1.R2.H1.R2`)

Reduces existence of a `2`-bit-stretch polynomial-time PRG (`|G s| = |s| + 2`) (`R1.H2.R1.H2.R2.H1.R2.H1`)
to existence of a length-doubling polynomial-time PRG (`|G₀ s| = 2 * |s|`) (`H1`) by taking the first
`n + 2` output bits `G(s) := if s.length < 2 then s ++ [false, false] else (G₀ s).take (s.length + 2)`.
For every `n ≥ 2`, `y ↦ y.take (n + 2)` is a `2^(n - 2)`-to-1 surjection from `Fin (2 * n) → Bool`
onto `Fin (n + 2) → Bool`, preserving the exact `< 1 / 2` distinguishing advantage.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R2

open ComplexityTheory Finset

private def finSplitEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun u := (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv u := by
    ext i
    by_cases h : i.val < a
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, Nat.add_sub_of_le (le_of_not_gt h)]
  right_inv p := by
    ext i
    · simp only [i.isLt, ↓reduceDIte]
    · simp only [show ¬(a + i.val < a) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma card_take_prefix (a b : ℕ) (P : List Bool → Bool) :
    (univ.filter fun u : Fin (a + b) → Bool => P ((List.ofFn u).take a) = true).card =
      2 ^ b * (univ.filter fun v : Fin a → Bool => P (List.ofFn v) = true).card := by
  have h1 :
      (univ.filter fun u : Fin (a + b) → Bool => P ((List.ofFn u).take a) = true).card =
      (univ.filter fun p : (Fin a → Bool) × (Fin b → Bool) => P (List.ofFn p.1) = true).card := by
    refine Finset.card_bij (fun u _ => finSplitEquiv a b u) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have htk : (List.ofFn u).take a = List.ofFn (finSplitEquiv a b u).1 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.getElem_take, List.getElem_ofFn, finSplitEquiv, Equiv.coe_fn_mk]
      rwa [← htk]
    · intro u₁ _ u₂ _ h; exact (finSplitEquiv a b).injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨(finSplitEquiv a b).symm p, ?_, (finSplitEquiv a b).apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and]
      have htk : (List.ofFn ((finSplitEquiv a b).symm p)).take a = List.ofFn p.1 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          have hia : i < a := by simp at hi1; omega
          simp only [List.getElem_take, List.getElem_ofFn, finSplitEquiv, Equiv.coe_fn_symm_mk,
            hia, ↓reduceDIte]
      rw [htk]; exact hp
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  dsimp only
  have hinner : ∀ x : Fin a → Bool,
      (∑ _y : Fin b → Bool, if P (List.ofFn x) = true then 1 else 0) =
      2 ^ b * (if P (List.ofFn x) = true then 1 else 0) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← Finset.card_filter]

/-- Existence of a length-doubling polynomial-time PRG (`|G₀ s| = 2 * |s|`) fooling all polytime
distinguishers with advantage `< 1 / 2`. -/
def H1 : Prop :=
  ∃ G₀ : List Bool → List Bool, IsPolyTime G₀ ∧
    (∀ s : List Bool, (G₀ s).length = 2 * s.length) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ max m 2,
      2 * 2 ^ n * (univ.filter fun s : Fin n → Bool => D (G₀ (List.ofFn s)) = true).card <
        2 * (univ.filter fun y : Fin (2 * n) → Bool => D (List.ofFn y) = true).card + 2 ^ (2 * n)

/-- Polynomial-time closure of truncating `G₀` to `s.length + 2` bits and wrapping `D` to inspect
only the first `w.length / 2 + 2` bits. -/
def H2 : Prop :=
  (∀ G₀ : List Bool → List Bool, IsPolyTime G₀ →
    IsPolyTime (fun s : List Bool =>
      if s.length < 2 then s ++ [false, false] else (G₀ s).take (s.length + 2))) ∧
  (∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun w : List Bool => D (w.take (w.length / 2 + 2))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨G₀, hG₀, hlen₀, hsec₀⟩ ⟨hTruncG, hTruncD⟩
  let G : List Bool → List Bool := fun s =>
    if s.length < 2 then s ++ [false, false] else (G₀ s).take (s.length + 2)
  have hGlen : ∀ s : List Bool, (G s).length = s.length + 2 := by
    intro s
    dsimp only [G]
    split_ifs with h
    · simp
    · rw [List.length_take, hlen₀ s]; omega
  refine ⟨G, hTruncG G₀ hG₀, hGlen, fun D hD m => ?_⟩
  obtain ⟨n, hn, hlt⟩ := hsec₀ (fun w => D (w.take (w.length / 2 + 2))) (hTruncD D hD) m
  have hnm : m ≤ n := le_trans (le_max_left m 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right m 2) hn
  refine ⟨n, hnm, ?_⟩
  have hL :
      (univ.filter fun s : Fin n → Bool =>
        D ((G₀ (List.ofFn s)).take ((G₀ (List.ofFn s)).length / 2 + 2)) = true).card =
      (univ.filter fun s : Fin n → Bool => D (G (List.ofFn s)) = true).card := by
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and, G, List.length_ofFn, show ¬(n < 2) by omega,
      ↓reduceIte, hlen₀, show 2 * n / 2 = n by omega]
  have hR :
      (univ.filter fun y : Fin (2 * n) → Bool =>
        D ((List.ofFn y).take ((List.ofFn y).length / 2 + 2)) = true).card =
      2 ^ (n - 2) * (univ.filter fun v : Fin (n + 2) → Bool => D (List.ofFn v) = true).card := by
    have hlen_eq : (n + 2) + (n - 2) = 2 * n := by omega
    have hcast :
        (univ.filter fun y : Fin (2 * n) → Bool =>
          D ((List.ofFn y).take ((List.ofFn y).length / 2 + 2)) = true).card =
        (univ.filter fun u : Fin ((n + 2) + (n - 2)) → Bool =>
          D ((List.ofFn u).take (n + 2)) = true).card := by
      refine Finset.card_bij (fun y _ i => y ⟨i.val, by omega⟩) ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter, mem_univ, true_and, List.length_ofFn,
          show 2 * n / 2 = n by omega] at hy ⊢
        have htk : (List.ofFn (fun i : Fin ((n + 2) + (n - 2)) => y ⟨i.val, by omega⟩)).take (n + 2) =
            (List.ofFn y).take (n + 2) := by
          apply List.ext_getElem <;> simp; omega
        rw [htk]; exact hy
      · intro y₁ _ y₂ _ h
        ext i; exact congrFun h ⟨i.val, by omega⟩
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        refine ⟨fun i => u ⟨i.val, by omega⟩, ?_, by ext i; rfl⟩
        simp only [mem_filter, mem_univ, true_and, List.length_ofFn, show 2 * n / 2 = n by omega]
        have htk : (List.ofFn (fun i : Fin (2 * n) => u ⟨i.val, by omega⟩)).take (n + 2) =
            (List.ofFn u).take (n + 2) := by
          apply List.ext_getElem <;> simp; omega
        rw [htk]; exact hu
    rw [hcast, card_take_prefix (n + 2) (n - 2) D]
  rw [hL, hR] at hlt
  have hpow1 : 2 ^ n = 2 ^ (n - 2) * 4 := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show n - 2 + 2 = n by omega]
  have hpow2 : 2 ^ (2 * n) = 2 ^ (n - 2) * 2 ^ (n + 2) := by
    rw [← pow_add, show n - 2 + (n + 2) = 2 * n by omega]
  rw [hpow1, hpow2] at hlt
  have hpos : 0 < 2 ^ (n - 2) := Nat.pos_of_ne_zero (by positivity)
  have hmul : 2 ^ (n - 2) * (2 * 4 * (univ.filter fun s : Fin n → Bool => D (G (List.ofFn s)) = true).card) <
      2 ^ (n - 2) * (2 * (univ.filter fun v : Fin (n + 2) → Bool => D (List.ofFn v) = true).card + 2 ^ (n + 2)) := by
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R2
