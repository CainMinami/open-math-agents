import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Blum-Micali (1984) 2-Bit Hard-Core Extraction from a Single Hard-Core Bit (`R1.H2.R1.H2.R2.H1.R3.H1.R1`)

Reduces existence of a one-way permutation with two simultaneous hard-core bits (`R1.H2.R1.H2.R2.H1.R3.H1`)
to existence of a one-way permutation `f` with a single hard-core bit `h` having all-large-`n`
distinguishing advantage `< 1 / 4` (`H1`).

Setting `f'(x) := f (f x)`, `h₁(x) := h (f x)`, and `h₂(x) := h x`:
- `f'` is length-preserving and injective on every length `n`.
- Because `f` permutes `Fin n → Bool`, the hybrid `(f(f(s)), h(f(s)), b₂)` is identically distributed
  to `(f(u), h(u), b₂)`, bridging `(f(f(s)), h(f(s)), h(s))` to `(f(f(s)), b₁, b₂)` via two `< 1 / 4`
  steps for total advantage `< 1 / 2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R1

open ComplexityTheory Finset

private lemma perm_fin_of_len_inj (f : List Bool → List Bool)
    (hlen : ∀ x, (f x).length = x.length)
    (hinj : ∀ x y, x.length = y.length → f x = f y → x = y) (n : ℕ) :
    Function.Bijective (fun s : Fin n → Bool =>
      fun i : Fin n => (f (List.ofFn s))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)) := by
  have hInj : Function.Injective (fun s : Fin n → Bool =>
      fun i : Fin n => (f (List.ofFn s))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)) := by
    intro s₁ s₂ heq
    have hlist : f (List.ofFn s₁) = f (List.ofFn s₂) := by
      apply List.ext_getElem
      · rw [hlen, hlen, List.length_ofFn, List.length_ofFn]
      · intro i hi1 _
        have hi : i < n := by rw [hlen, List.length_ofFn] at hi1; exact hi1
        exact congrFun heq ⟨i, hi⟩
    have hof := hinj _ _ (by simp) hlist
    exact List.ofFn_injective hof
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, rfl⟩

private lemma card_perm_reparam (f : List Bool → List Bool)
    (hlen : ∀ x, (f x).length = x.length)
    (hinj : ∀ x y, x.length = y.length → f x = f y → x = y)
    (n : ℕ) (P : List Bool → Bool) :
    (univ.filter fun s : Fin n → Bool => P (f (List.ofFn s)) = true).card =
      (univ.filter fun u : Fin n → Bool => P (List.ofFn u) = true).card := by
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun s i =>
    (f (List.ofFn s))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)
  have hbij := perm_fin_of_len_inj f hlen hinj n
  have hof : ∀ s, List.ofFn (φ s) = f (List.ofFn s) := by
    intro s
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen, List.length_ofFn]
    · intro i _ _; simp [φ]
  refine Finset.card_bij (fun s _ => φ s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rwa [hof s]
  · intro s₁ _ s₂ _ h; exact hbij.1 h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨s, rfl⟩ := hbij.2 u
    exact ⟨s, by simp only [mem_filter, mem_univ, true_and]; rwa [← hof s], rfl⟩

/-- Existence of a one-way permutation `f` with a single hard-core bit `h` having all-large-`n`
distinguishing advantage `< 1 / 4`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (h : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime h ∧
    (∀ x : List Bool, (f x).length = x.length) ∧
    (∀ x y : List Bool, x.length = y.length → f x = f y → x = y) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∃ N : ℕ, ∀ n ≥ N,
      8 * (univ.filter fun s : Fin n → Bool => D (f (List.ofFn s) ++ [h (List.ofFn s)]) = true).card <
        4 * (univ.filter fun p : (Fin n → Bool) × Bool => D (f (List.ofFn p.1) ++ [p.2]) = true).card +
          2 ^ (n + 1)

/-- Polynomial-time closure of iterating `(f, h)` and constructing the three hybrid distinguishers. -/
def H2 : Prop :=
  (∀ (f : List Bool → List Bool) (h : List Bool → Bool), IsPolyTime f → IsPolyTime h →
    IsPolyTime (fun x : List Bool => f (f x)) ∧ IsPolyTime (fun x : List Bool => h (f x))) ∧
  (∀ (f : List Bool → List Bool) (h : List Bool → Bool) (D : List Bool → Bool),
    IsPolyTime f → IsPolyTime h → IsPolyTime D →
    IsPolyTime (fun y : List Bool =>
      let u := y.take (y.length - 1)
      D (f u ++ [h u, y.getLastD false])) ∧
    IsPolyTime (fun z : List Bool => D (z ++ [false])) ∧
    IsPolyTime (fun z : List Bool => D (z ++ [true])))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3.H1 := by
  rintro ⟨f, h, hf, hh, hlen, hinj, hsec⟩ ⟨hIter, hWrap⟩
  obtain ⟨hff, hhf⟩ := hIter f h hf hh
  refine ⟨fun x => f (f x), fun x => h (f x), h, hff, hhf, hh,
    fun x => by rw [hlen, hlen],
    fun x y hxy hfeq => hinj x y hxy (hinj (f x) (f y) (by rw [hlen, hlen, hxy]) hfeq),
    fun D hD m => ?_⟩
  obtain ⟨hD1, hD2f, hD2t⟩ := hWrap f h D hf hh hD
  obtain ⟨N₁, hN₁⟩ := hsec (fun y => let u := y.take (y.length - 1); D (f u ++ [h u, y.getLastD false])) hD1
  obtain ⟨N₂, hN₂⟩ := hsec (fun z => D (z ++ [false])) hD2f
  obtain ⟨N₃, hN₃⟩ := hsec (fun z => D (z ++ [true])) hD2t
  let n := max m (max N₁ (max N₂ N₃))
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hb1 := hN₁ n hn1
  have hb2f := hN₂ n hn2
  have hb2t := hN₃ n hn3
  have htk_last : ∀ (u : List Bool) (b : Bool),
      (u ++ [b]).take ((u ++ [b]).length - 1) = u ∧ (u ++ [b]).getLastD false = b := by
    intro u b
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      exact List.take_left
    · induction u with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simpa [List.getLastD] using ih
  have hL1 :
      (univ.filter fun s : Fin n → Bool =>
        let y := f (List.ofFn s) ++ [h (List.ofFn s)]
        D (f (y.take (y.length - 1)) ++ [h (y.take (y.length - 1)), y.getLastD false]) = true).card =
      (univ.filter fun s : Fin n → Bool =>
        D (f (f (List.ofFn s)) ++ [h (f (List.ofFn s)), h (List.ofFn s)]) = true).card := by
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and, (htk_last _ _).1, (htk_last _ _).2]
  have hR1 :
      (univ.filter fun p : (Fin n → Bool) × Bool =>
        let y := f (List.ofFn p.1) ++ [p.2]
        D (f (y.take (y.length - 1)) ++ [h (y.take (y.length - 1)), y.getLastD false]) = true).card =
      (univ.filter fun u : Fin n → Bool => D ((f (List.ofFn u) ++ [h (List.ofFn u)]) ++ [false]) = true).card +
      (univ.filter fun u : Fin n → Bool => D ((f (List.ofFn u) ++ [h (List.ofFn u)]) ++ [true]) = true).card := by
    have hsimp :
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          let y := f (List.ofFn p.1) ++ [p.2]
          D (f (y.take (y.length - 1)) ++ [h (y.take (y.length - 1)), y.getLastD false]) = true).card =
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          D (f (f (List.ofFn p.1)) ++ [h (f (List.ofFn p.1)), p.2]) = true).card := by
      congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, (htk_last _ _).1, (htk_last _ _).2]
    rw [hsimp, Finset.card_filter, Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool, ← Finset.card_filter, List.append_assoc, List.singleton_append]
    rw [card_perm_reparam f hlen hinj n (fun u => D (f u ++ h u :: [true])),
        card_perm_reparam f hlen hinj n (fun u => D (f u ++ h u :: [false])), add_comm]
  have hR2 :
      (univ.filter fun p : (Fin n → Bool) × Bool =>
        D ((f (List.ofFn p.1) ++ [p.2]) ++ [false]) = true).card +
      (univ.filter fun p : (Fin n → Bool) × Bool =>
        D ((f (List.ofFn p.1) ++ [p.2]) ++ [true]) = true).card =
      (univ.filter fun p : (Fin n → Bool) × (Bool × Bool) =>
        D (f (f (List.ofFn p.1)) ++ [p.2.1, p.2.2]) = true).card := by
    have hrhs :
        (univ.filter fun p : (Fin n → Bool) × (Bool × Bool) =>
          D (f (f (List.ofFn p.1)) ++ [p.2.1, p.2.2]) = true).card =
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          D (f (f (List.ofFn p.1)) ++ [p.2, false]) = true).card +
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          D (f (f (List.ofFn p.1)) ++ [p.2, true]) = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      omega
    rw [hrhs]
    have hswap : ∀ b₂ : Bool,
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          D (f (f (List.ofFn p.1)) ++ [p.2, b₂]) = true).card =
        (univ.filter fun p : (Fin n → Bool) × Bool =>
          D ((f (List.ofFn p.1) ++ [p.2]) ++ [b₂]) = true).card := by
      intro b₂
      rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      simp only [← Finset.card_filter, List.append_assoc, List.singleton_append]
      exact card_perm_reparam f hlen hinj n (fun u => D (f u ++ [b₁, b₂]))
    rw [hswap false, hswap true]
  dsimp only at hb1 hb2f hb2t ⊢
  rw [hL1, hR1] at hb1
  rw [← hR2, pow_succ]
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R1
