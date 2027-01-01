import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of the order-21 branch of the prism H3.R1.H2 split: every non-abelian group of order 21 is isomorphic to C7 ⋊ C3, and every non-commuting generator pair admits an explicit Theta(8) in the prism on Q itself. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Classifies any non-abelian group Q of order 21 via its unique normal Sylow 7-subgroup and an element of order 3,
-- normalizes the non-commuting generator pair (a, b) into one of 8 canonical pairs in C7 ⋊ C3,
-- and embeds an explicit Theta(8) (l = 3, θ = true) into the prism Cayley graph on Bool × Q via the identity quotient.

open scoped Classical

namespace Erdos64PrismF21

private abbrev F21 := Fin 7 × Fin 3

private def mul21 (u v : F21) : F21 :=
  (⟨(u.1.val + (2 ^ u.2.val) * v.1.val) % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨(u.2.val + v.2.val) % 3, Nat.mod_lt _ (by decide)⟩)

private abbrev M := Bool × F21

private def adj0 (α β : F21) (u v : M) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
  (u.1 == false && v.1 == false && (v.2 == mul21 α u.2 || u.2 == mul21 α v.2)) ||
  (u.1 == true  && v.1 == true  && (v.2 == mul21 β u.2 || u.2 == mul21 β v.2))

private def u_c73_1 : Bool → M
  | false => (false, 0, 0)
  | true  => (false, 1, 1)
private def w_c73_1 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 1, 0)
  | 0, 2 => (false, 2, 0)
  | 0, 3 => (true, 2, 0)
  | 0, 4 => (true, 4, 1)
  | 0, 5 => (false, 4, 1)
  | 0, 6 => (false, 3, 1)
  | 0, 7 => (false, 2, 1)
  | 0, 8 => (false, 1, 1)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 0, 2)
  | 1, 3 => (false, 0, 2)
  | 1, 4 => (false, 1, 2)
  | 1, 5 => (false, 2, 2)
  | 1, 6 => (true, 2, 2)
  | 1, 7 => (true, 1, 1)
  | 1, 8 => (false, 1, 1)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 6, 0)
  | 2, 2 => (true, 6, 0)
  | 2, 3 => (true, 3, 2)
  | 2, 4 => (true, 5, 1)
  | 2, 5 => (false, 5, 1)
  | 2, 6 => (false, 6, 1)
  | 2, 7 => (false, 0, 1)
  | 2, 8 => (false, 1, 1)
  | _, _ => (false, 0, 0)

private def u_c73_2 : Bool → M
  | false => (false, 0, 0)
  | true  => (false, 1, 1)
private def w_c73_2 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 1, 0)
  | 0, 2 => (false, 2, 0)
  | 0, 3 => (true, 2, 0)
  | 0, 4 => (true, 4, 1)
  | 0, 5 => (false, 4, 1)
  | 0, 6 => (false, 3, 1)
  | 0, 7 => (false, 2, 1)
  | 0, 8 => (false, 1, 1)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 0, 2)
  | 1, 3 => (false, 0, 2)
  | 1, 4 => (false, 1, 2)
  | 1, 5 => (false, 2, 2)
  | 1, 6 => (true, 2, 2)
  | 1, 7 => (true, 1, 1)
  | 1, 8 => (false, 1, 1)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 6, 0)
  | 2, 2 => (true, 6, 0)
  | 2, 3 => (true, 3, 2)
  | 2, 4 => (true, 5, 1)
  | 2, 5 => (false, 5, 1)
  | 2, 6 => (false, 6, 1)
  | 2, 7 => (false, 0, 1)
  | 2, 8 => (false, 1, 1)
  | _, _ => (false, 0, 0)

private def u_c37_1 : Bool → M
  | false => (true, 0, 0)
  | true  => (true, 1, 1)
private def w_c37_1 : Fin 3 → ℕ → M
  | 0, 0 => (true, 0, 0)
  | 0, 1 => (true, 6, 0)
  | 0, 2 => (true, 5, 0)
  | 0, 3 => (false, 5, 0)
  | 0, 4 => (false, 6, 2)
  | 0, 5 => (false, 3, 1)
  | 0, 6 => (true, 3, 1)
  | 0, 7 => (true, 2, 1)
  | 0, 8 => (true, 1, 1)
  | 1, 0 => (true, 0, 0)
  | 1, 1 => (false, 0, 0)
  | 1, 2 => (false, 0, 2)
  | 1, 3 => (true, 0, 2)
  | 1, 4 => (true, 1, 2)
  | 1, 5 => (true, 2, 2)
  | 1, 6 => (false, 2, 2)
  | 1, 7 => (false, 1, 1)
  | 1, 8 => (true, 1, 1)
  | 2, 0 => (true, 0, 0)
  | 2, 1 => (true, 1, 0)
  | 2, 2 => (true, 2, 0)
  | 2, 3 => (true, 3, 0)
  | 2, 4 => (false, 3, 0)
  | 2, 5 => (false, 6, 1)
  | 2, 6 => (true, 6, 1)
  | 2, 7 => (true, 0, 1)
  | 2, 8 => (true, 1, 1)
  | _, _ => (false, 0, 0)

private def u_c37_2 : Bool → M
  | false => (true, 0, 0)
  | true  => (true, 1, 1)
private def w_c37_2 : Fin 3 → ℕ → M
  | 0, 0 => (true, 0, 0)
  | 0, 1 => (true, 6, 0)
  | 0, 2 => (true, 5, 0)
  | 0, 3 => (false, 5, 0)
  | 0, 4 => (false, 6, 2)
  | 0, 5 => (false, 3, 1)
  | 0, 6 => (true, 3, 1)
  | 0, 7 => (true, 2, 1)
  | 0, 8 => (true, 1, 1)
  | 1, 0 => (true, 0, 0)
  | 1, 1 => (false, 0, 0)
  | 1, 2 => (false, 0, 2)
  | 1, 3 => (true, 0, 2)
  | 1, 4 => (true, 1, 2)
  | 1, 5 => (true, 2, 2)
  | 1, 6 => (false, 2, 2)
  | 1, 7 => (false, 1, 1)
  | 1, 8 => (true, 1, 1)
  | 2, 0 => (true, 0, 0)
  | 2, 1 => (true, 1, 0)
  | 2, 2 => (true, 2, 0)
  | 2, 3 => (true, 3, 0)
  | 2, 4 => (false, 3, 0)
  | 2, 5 => (false, 6, 1)
  | 2, 6 => (true, 6, 1)
  | 2, 7 => (true, 0, 1)
  | 2, 8 => (true, 1, 1)
  | _, _ => (false, 0, 0)

private def u_c33_11 : Bool → M
  | false => (false, 0, 0)
  | true  => (true, 2, 0)
private def w_c33_11 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 0, 1)
  | 0, 2 => (true, 0, 1)
  | 0, 3 => (true, 3, 0)
  | 0, 4 => (true, 1, 2)
  | 0, 5 => (false, 1, 2)
  | 0, 6 => (false, 4, 1)
  | 0, 7 => (false, 2, 0)
  | 0, 8 => (true, 2, 0)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 1, 1)
  | 1, 3 => (true, 3, 2)
  | 1, 4 => (false, 3, 2)
  | 1, 5 => (false, 6, 0)
  | 1, 6 => (false, 5, 1)
  | 1, 7 => (true, 5, 1)
  | 1, 8 => (true, 2, 0)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 0, 2)
  | 2, 2 => (true, 0, 2)
  | 2, 3 => (true, 3, 1)
  | 2, 4 => (true, 1, 0)
  | 2, 5 => (false, 1, 0)
  | 2, 6 => (false, 4, 2)
  | 2, 7 => (true, 4, 2)
  | 2, 8 => (true, 2, 0)
  | _, _ => (false, 0, 0)

private def u_c33_12 : Bool → M
  | false => (false, 0, 0)
  | true  => (true, 3, 0)
private def w_c33_12 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 0, 1)
  | 0, 2 => (true, 0, 1)
  | 0, 3 => (true, 1, 0)
  | 0, 4 => (true, 5, 2)
  | 0, 5 => (false, 5, 2)
  | 0, 6 => (false, 6, 1)
  | 0, 7 => (false, 3, 0)
  | 0, 8 => (true, 3, 0)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 5, 1)
  | 1, 3 => (true, 1, 2)
  | 1, 4 => (false, 1, 2)
  | 1, 5 => (false, 2, 0)
  | 1, 6 => (false, 4, 1)
  | 1, 7 => (true, 4, 1)
  | 1, 8 => (true, 3, 0)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 0, 2)
  | 2, 2 => (true, 0, 2)
  | 2, 3 => (true, 5, 0)
  | 2, 4 => (false, 5, 0)
  | 2, 5 => (false, 3, 1)
  | 2, 6 => (false, 6, 2)
  | 2, 7 => (true, 6, 2)
  | 2, 8 => (true, 3, 0)
  | _, _ => (false, 0, 0)

private def u_c33_21 : Bool → M
  | false => (false, 0, 0)
  | true  => (true, 2, 0)
private def w_c33_21 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 0, 1)
  | 0, 2 => (true, 0, 1)
  | 0, 3 => (true, 3, 0)
  | 0, 4 => (true, 1, 2)
  | 0, 5 => (false, 1, 2)
  | 0, 6 => (false, 4, 1)
  | 0, 7 => (false, 2, 0)
  | 0, 8 => (true, 2, 0)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 1, 1)
  | 1, 3 => (true, 3, 2)
  | 1, 4 => (false, 3, 2)
  | 1, 5 => (false, 6, 0)
  | 1, 6 => (false, 5, 1)
  | 1, 7 => (true, 5, 1)
  | 1, 8 => (true, 2, 0)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 0, 2)
  | 2, 2 => (true, 0, 2)
  | 2, 3 => (true, 3, 1)
  | 2, 4 => (true, 1, 0)
  | 2, 5 => (false, 1, 0)
  | 2, 6 => (false, 4, 2)
  | 2, 7 => (true, 4, 2)
  | 2, 8 => (true, 2, 0)
  | _, _ => (false, 0, 0)

private def u_c33_22 : Bool → M
  | false => (false, 0, 0)
  | true  => (true, 3, 0)
private def w_c33_22 : Fin 3 → ℕ → M
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 0, 1)
  | 0, 2 => (true, 0, 1)
  | 0, 3 => (true, 1, 0)
  | 0, 4 => (true, 5, 2)
  | 0, 5 => (false, 5, 2)
  | 0, 6 => (false, 6, 1)
  | 0, 7 => (false, 3, 0)
  | 0, 8 => (true, 3, 0)
  | 1, 0 => (false, 0, 0)
  | 1, 1 => (true, 0, 0)
  | 1, 2 => (true, 5, 1)
  | 1, 3 => (true, 1, 2)
  | 1, 4 => (false, 1, 2)
  | 1, 5 => (false, 2, 0)
  | 1, 6 => (false, 4, 1)
  | 1, 7 => (true, 4, 1)
  | 1, 8 => (true, 3, 0)
  | 2, 0 => (false, 0, 0)
  | 2, 1 => (false, 0, 2)
  | 2, 2 => (true, 0, 2)
  | 2, 3 => (true, 5, 0)
  | 2, 4 => (false, 5, 0)
  | 2, 5 => (false, 3, 1)
  | 2, 6 => (false, 6, 2)
  | 2, 7 => (true, 6, 2)
  | 2, 8 => (true, 3, 0)
  | _, _ => (false, 0, 0)


private lemma u_c73_1_inj : Function.Injective u_c73_1 := by
  intro x y h; cases x <;> cases y <;> simp [u_c73_1] at h ⊢
private lemma w_c73_1_start : ∀ e : Fin 3, w_c73_1 e 0 = u_c73_1 false := by decide
private lemma w_c73_1_end : ∀ e : Fin 3, w_c73_1 e 8 = u_c73_1 true := by decide
private lemma w_c73_1_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (1, 0) (0, 1) (w_c73_1 e i.val) (w_c73_1 e (i.val + 1)) = true := by decide
private lemma w_c73_1_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c73_1 e i.val ≠ u_c73_1 t := by decide
private lemma w_c73_1_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c73_1 e i.val = w_c73_1 d j.val → e = d ∧ i = j := by decide


private lemma u_c73_2_inj : Function.Injective u_c73_2 := by
  intro x y h; cases x <;> cases y <;> simp [u_c73_2] at h ⊢
private lemma w_c73_2_start : ∀ e : Fin 3, w_c73_2 e 0 = u_c73_2 false := by decide
private lemma w_c73_2_end : ∀ e : Fin 3, w_c73_2 e 8 = u_c73_2 true := by decide
private lemma w_c73_2_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (1, 0) (0, 2) (w_c73_2 e i.val) (w_c73_2 e (i.val + 1)) = true := by decide
private lemma w_c73_2_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c73_2 e i.val ≠ u_c73_2 t := by decide
private lemma w_c73_2_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c73_2 e i.val = w_c73_2 d j.val → e = d ∧ i = j := by decide


private lemma u_c37_1_inj : Function.Injective u_c37_1 := by
  intro x y h; cases x <;> cases y <;> simp [u_c37_1] at h ⊢
private lemma w_c37_1_start : ∀ e : Fin 3, w_c37_1 e 0 = u_c37_1 false := by decide
private lemma w_c37_1_end : ∀ e : Fin 3, w_c37_1 e 8 = u_c37_1 true := by decide
private lemma w_c37_1_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 1) (1, 0) (w_c37_1 e i.val) (w_c37_1 e (i.val + 1)) = true := by decide
private lemma w_c37_1_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c37_1 e i.val ≠ u_c37_1 t := by decide
private lemma w_c37_1_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c37_1 e i.val = w_c37_1 d j.val → e = d ∧ i = j := by decide


private lemma u_c37_2_inj : Function.Injective u_c37_2 := by
  intro x y h; cases x <;> cases y <;> simp [u_c37_2] at h ⊢
private lemma w_c37_2_start : ∀ e : Fin 3, w_c37_2 e 0 = u_c37_2 false := by decide
private lemma w_c37_2_end : ∀ e : Fin 3, w_c37_2 e 8 = u_c37_2 true := by decide
private lemma w_c37_2_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 2) (1, 0) (w_c37_2 e i.val) (w_c37_2 e (i.val + 1)) = true := by decide
private lemma w_c37_2_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c37_2 e i.val ≠ u_c37_2 t := by decide
private lemma w_c37_2_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c37_2 e i.val = w_c37_2 d j.val → e = d ∧ i = j := by decide


private lemma u_c33_11_inj : Function.Injective u_c33_11 := by
  intro x y h; cases x <;> cases y <;> simp [u_c33_11] at h ⊢
private lemma w_c33_11_start : ∀ e : Fin 3, w_c33_11 e 0 = u_c33_11 false := by decide
private lemma w_c33_11_end : ∀ e : Fin 3, w_c33_11 e 8 = u_c33_11 true := by decide
private lemma w_c33_11_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 1) (1, 1) (w_c33_11 e i.val) (w_c33_11 e (i.val + 1)) = true := by decide
private lemma w_c33_11_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c33_11 e i.val ≠ u_c33_11 t := by decide
private lemma w_c33_11_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c33_11 e i.val = w_c33_11 d j.val → e = d ∧ i = j := by decide


private lemma u_c33_12_inj : Function.Injective u_c33_12 := by
  intro x y h; cases x <;> cases y <;> simp [u_c33_12] at h ⊢
private lemma w_c33_12_start : ∀ e : Fin 3, w_c33_12 e 0 = u_c33_12 false := by decide
private lemma w_c33_12_end : ∀ e : Fin 3, w_c33_12 e 8 = u_c33_12 true := by decide
private lemma w_c33_12_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 1) (1, 2) (w_c33_12 e i.val) (w_c33_12 e (i.val + 1)) = true := by decide
private lemma w_c33_12_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c33_12 e i.val ≠ u_c33_12 t := by decide
private lemma w_c33_12_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c33_12 e i.val = w_c33_12 d j.val → e = d ∧ i = j := by decide


private lemma u_c33_21_inj : Function.Injective u_c33_21 := by
  intro x y h; cases x <;> cases y <;> simp [u_c33_21] at h ⊢
private lemma w_c33_21_start : ∀ e : Fin 3, w_c33_21 e 0 = u_c33_21 false := by decide
private lemma w_c33_21_end : ∀ e : Fin 3, w_c33_21 e 8 = u_c33_21 true := by decide
private lemma w_c33_21_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 2) (1, 1) (w_c33_21 e i.val) (w_c33_21 e (i.val + 1)) = true := by decide
private lemma w_c33_21_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c33_21 e i.val ≠ u_c33_21 t := by decide
private lemma w_c33_21_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c33_21 e i.val = w_c33_21 d j.val → e = d ∧ i = j := by decide


private lemma u_c33_22_inj : Function.Injective u_c33_22 := by
  intro x y h; cases x <;> cases y <;> simp [u_c33_22] at h ⊢
private lemma w_c33_22_start : ∀ e : Fin 3, w_c33_22 e 0 = u_c33_22 false := by decide
private lemma w_c33_22_end : ∀ e : Fin 3, w_c33_22 e 8 = u_c33_22 true := by decide
private lemma w_c33_22_adj : ∀ (e : Fin 3) (i : Fin 8),
    adj0 (0, 2) (1, 2) (w_c33_22 e i.val) (w_c33_22 e (i.val + 1)) = true := by decide
private lemma w_c33_22_ne_u : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ t : Bool, w_c33_22 e i.val ≠ u_c33_22 t := by decide
private lemma w_c33_22_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w_c33_22 e i.val = w_c33_22 d j.val → e = d ∧ i = j := by decide


private abbrev Goal (Q : Type) [Group Q] [Fintype Q] (a b : Q) : Prop :=
  ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
      (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
    Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
    Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
    (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
    (∀ e i, i < 2 ^ l →
      (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
        (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
      W e i = W d j → e = d ∧ i = j)

private lemma pow_mod_eq {Q : Type} [Group Q] {g : Q} {m : ℕ} (hm : g ^ m = 1) (n : ℕ) :
    g ^ n = g ^ (n % m) := by
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hm, one_pow, one_mul]

private lemma y_mul_xpow {Q : Type} [Group Q] {x y : Q} (hyx : y * x = x ^ 2 * y) :
    ∀ i : ℕ, y * x ^ i = x ^ (2 * i) * y := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    calc y * x ^ (i + 1) = (y * x ^ i) * x := by rw [pow_succ, mul_assoc]
      _ = (x ^ (2 * i) * y) * x := by rw [ih]
      _ = x ^ (2 * i) * (y * x) := by rw [mul_assoc]
      _ = x ^ (2 * i) * (x ^ 2 * y) := by rw [hyx]
      _ = (x ^ (2 * i) * x ^ 2) * y := by rw [mul_assoc]
      _ = x ^ (2 * (i + 1)) * y := by rw [← pow_add, show 2 * i + 2 = 2 * (i + 1) by omega]

private lemma ypow_mul_xpow {Q : Type} [Group Q] {x y : Q} (hyx : y * x = x ^ 2 * y) :
    ∀ j i : ℕ, y ^ j * x ^ i = x ^ (2 ^ j * i) * y ^ j := by
  intro j
  induction j with
  | zero => intro i; simp
  | succ j ih =>
    intro i
    calc y ^ (j + 1) * x ^ i = y * (y ^ j * x ^ i) := by rw [pow_succ', mul_assoc]
      _ = y * (x ^ (2 ^ j * i) * y ^ j) := by rw [ih]
      _ = (y * x ^ (2 ^ j * i)) * y ^ j := by rw [mul_assoc]
      _ = (x ^ (2 * (2 ^ j * i)) * y) * y ^ j := by rw [y_mul_xpow hyx]
      _ = x ^ (2 ^ (j + 1) * i) * y ^ (j + 1) := by
        rw [mul_assoc, ← pow_succ', show 2 * (2 ^ j * i) = 2 ^ (j + 1) * i by ring]

private lemma nf_inj {Q : Type} [Group Q] {x y : Q}
    (hx7 : orderOf x = 7) (hy3 : orderOf y = 3) :
    Function.Injective (fun p : F21 => x ^ p.1.val * y ^ p.2.val) := by
  have hx_pow : x ^ 7 = 1 := by rw [← hx7]; exact pow_orderOf_eq_one x
  have hy_pow : y ^ 3 = 1 := by rw [← hy3]; exact pow_orderOf_eq_one y
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  dsimp only at h
  let g : Q := (x ^ i2.val)⁻¹ * x ^ i1.val
  have hg_y : g = y ^ j2.val * (y ^ j1.val)⁻¹ := by
    dsimp only [g]
    calc (x ^ i2.val)⁻¹ * x ^ i1.val
        = (x ^ i2.val)⁻¹ * (x ^ i1.val * y ^ j1.val) * (y ^ j1.val)⁻¹ := by group
      _ = (x ^ i2.val)⁻¹ * (x ^ i2.val * y ^ j2.val) * (y ^ j1.val)⁻¹ := by rw [h]
      _ = y ^ j2.val * (y ^ j1.val)⁻¹ := by group
  have hg7 : g ^ 7 = 1 := by
    have hcomm : Commute (x ^ i2.val)⁻¹ (x ^ i1.val) :=
      ((Commute.pow_pow_self x i2.val i1.val).inv_left)
    dsimp only [g]
    rw [hcomm.mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i2.val 7, mul_comm i1.val 7,
      pow_mul, pow_mul, hx_pow]; simp
  have hg3 : g ^ 3 = 1 := by
    have hcomm : Commute (y ^ j2.val) (y ^ j1.val)⁻¹ :=
      ((Commute.pow_pow_self y j2.val j1.val).inv_right)
    rw [hg_y, hcomm.mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j2.val 3, mul_comm j1.val 3,
      pow_mul, pow_mul, hy_pow]; simp
  have hg1 : g = 1 := by
    calc g = g ^ 7 * (g ^ 3)⁻¹ * (g ^ 3)⁻¹ := by group
      _ = 1 * 1⁻¹ * 1⁻¹ := by rw [hg7, hg3]
      _ = 1 := by group
  have hxi : x ^ i1.val = x ^ i2.val := by
    calc x ^ i1.val = x ^ i2.val * ((x ^ i2.val)⁻¹ * x ^ i1.val) := by group
      _ = x ^ i2.val * 1 := by change x ^ i2.val * g = x ^ i2.val * 1; rw [hg1]
      _ = x ^ i2.val := mul_one _
  have hyj : y ^ j1.val = y ^ j2.val := by
    have hgy1 : y ^ j2.val * (y ^ j1.val)⁻¹ = 1 := hg_y.symm.trans hg1
    calc y ^ j1.val = 1 * y ^ j1.val := (one_mul _).symm
      _ = (y ^ j2.val * (y ^ j1.val)⁻¹) * y ^ j1.val := by rw [hgy1]
      _ = y ^ j2.val := by group
  have hi : i1 = i2 := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x ^ (i2.val - i1.val) = 1 := by
        have hsub : i2.val = i1.val + (i2.val - i1.val) := by omega
        rw [hsub, pow_add] at hxi
        exact mul_left_cancel (hxi.symm.trans (mul_one _).symm)
      have hdvd : orderOf x ∣ i2.val - i1.val := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hx7] at hdvd
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have h1 : x ^ (i1.val - i2.val) = 1 := by
        have hsub : i1.val = i2.val + (i1.val - i2.val) := by omega
        rw [hsub, pow_add] at hxi
        exact mul_left_cancel (hxi.trans (mul_one _).symm)
      have hdvd : orderOf x ∣ i1.val - i2.val := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hx7] at hdvd
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hj : j1 = j2 := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : y ^ (j2.val - j1.val) = 1 := by
        have hsub : j2.val = j1.val + (j2.val - j1.val) := by omega
        rw [hsub, pow_add] at hyj
        exact mul_left_cancel (hyj.symm.trans (mul_one _).symm)
      have hdvd : orderOf y ∣ j2.val - j1.val := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hy3] at hdvd
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have h1 : y ^ (j1.val - j2.val) = 1 := by
        have hsub : j1.val = j2.val + (j1.val - j2.val) := by omega
        rw [hsub, pow_add] at hyj
        exact mul_left_cancel (hyj.trans (mul_one _).symm)
      have hdvd : orderOf y ∣ j1.val - j2.val := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hy3] at hdvd
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  exact Prod.ext hi hj

private lemma embed_f21 (Q : Type) [Group Q] [Fintype Q] (a b x y : Q)
    (hx7 : orderOf x = 7) (hy3 : orderOf y = 3) (hyx : y * x = x ^ 2 * y)
    (α β : F21) (ha : a = x ^ α.1.val * y ^ α.2.val) (hb : b = x ^ β.1.val * y ^ β.2.val)
    (hα : α ≠ (0, 0)) (hβ : β ≠ (0, 0))
    (u0 : Bool → M) (w0 : Fin 3 → ℕ → M)
    (hu0_inj : Function.Injective u0)
    (hw0_start : ∀ e : Fin 3, w0 e 0 = u0 false)
    (hw0_end : ∀ e : Fin 3, w0 e 8 = u0 true)
    (hw0_adj : ∀ (e : Fin 3) (i : Fin 8), adj0 α β (w0 e i.val) (w0 e (i.val + 1)) = true)
    (hw0_ne_u0 : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val → ∀ t : Bool, w0 e i.val ≠ u0 t)
    (hw0_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
      ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j) :
    Goal Q a b := by
  have hx_pow : x ^ 7 = 1 := by rw [← hx7]; exact pow_orderOf_eq_one x
  have hy_pow : y ^ 3 = 1 := by rw [← hy3]; exact pow_orderOf_eq_one y
  let nf : F21 → Q := fun p => x ^ p.1.val * y ^ p.2.val
  have ha' : a = nf α := ha
  have hb' : b = nf β := hb
  have hnf_inj : Function.Injective nf := nf_inj hx7 hy3
  have hnf_mul : ∀ u v : F21, nf u * nf v = nf (mul21 u v) := by
    intro u v
    dsimp only [nf, mul21]
    calc (x ^ u.1.val * y ^ u.2.val) * (x ^ v.1.val * y ^ v.2.val)
        = x ^ u.1.val * (y ^ u.2.val * x ^ v.1.val) * y ^ v.2.val := by group
      _ = x ^ u.1.val * (x ^ (2 ^ u.2.val * v.1.val) * y ^ u.2.val) * y ^ v.2.val := by
          rw [ypow_mul_xpow hyx]
      _ = x ^ (u.1.val + 2 ^ u.2.val * v.1.val) * y ^ (u.2.val + v.2.val) := by
          rw [pow_add, pow_add]; group
      _ = x ^ ((u.1.val + 2 ^ u.2.val * v.1.val) % 7) * y ^ ((u.2.val + v.2.val) % 3) := by
          rw [← pow_mod_eq hx_pow, ← pow_mod_eq hy_pow]
  have ha_ne : a ≠ 1 := by
    intro h
    apply hα
    apply hnf_inj
    dsimp only [nf]
    simpa [ha] using h
  have hb_ne : b ≠ 1 := by
    intro h
    apply hβ
    apply hnf_inj
    dsimp only [nf]
    simpa [hb] using h
  let φ : M → Bool × Q := fun p => (p.1, nf p.2)
  have hφ : Function.Injective φ := by
    rintro ⟨s1, p1⟩ ⟨s2, p2⟩ h
    have hs : s1 = s2 := congrArg Prod.fst h
    have hp : p1 = p2 := hnf_inj (congrArg Prod.snd h)
    exact Prod.ext hs hp
  let G := SimpleGraph.fromRel (fun u v : Bool × Q =>
    (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
    (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))
  have hadj_v : ∀ g : Q, G.Adj (false, g) (true, g) := fun g =>
    ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hadj_a : ∀ g : Q, G.Adj (false, g) (false, a * g) := fun g =>
    ⟨fun h => ha_ne (by
      have hg : g = a * g := congrArg Prod.snd h
      exact mul_right_cancel (hg.symm.trans (one_mul g).symm)),
     Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_b : ∀ g : Q, G.Adj (true, g) (true, b * g) := fun g =>
    ⟨fun h => hb_ne (by
      have hg : g = b * g := congrArg Prod.snd h
      exact mul_right_cancel (hg.symm.trans (one_mul g).symm)),
     Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hφ_adj : ∀ u v : M, adj0 α β u v = true → G.Adj (φ u) (φ v) := by
    rintro ⟨s1, p1⟩ ⟨s2, p2⟩ h
    simp only [adj0, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ((⟨hs, hp⟩ | ⟨⟨hs1, hs2⟩, hstep⟩) | ⟨⟨hs1, hs2⟩, hstep⟩)
    · subst hp
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · exact hadj_v _
      · exact (hadj_v _).symm
      · exact absurd rfl hs
    · subst hs1; subst hs2
      rcases hstep with h1 | h2
      · dsimp only [φ]
        rw [h1, ← hnf_mul, ← ha']
        exact hadj_a _
      · dsimp only [φ]
        rw [h2, ← hnf_mul, ← ha']
        exact (hadj_a _).symm
    · subst hs1; subst hs2
      rcases hstep with h1 | h2
      · dsimp only [φ]
        rw [h1, ← hnf_mul, ← hb']
        exact hadj_b _
      · dsimp only [φ]
        rw [h2, ← hnf_mul, ← hb']
        exact (hadj_b _).symm
  refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 3, true,
    fun t => φ (u0 t), fun e i => φ (w0 e i),
    Function.surjective_id, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp hu0_inj
  · intro e
    have hidx : (![false, false, !true] e) = false := by fin_cases e <;> rfl
    rw [hidx]; exact congrArg φ (hw0_start e)
  · intro e
    have hidx : (![true, true, true] e) = true := by fin_cases e <;> rfl
    rw [hidx]; exact congrArg φ (hw0_end e)
  · intro e i hi
    exact hφ_adj _ _ (hw0_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 t h
    exact hw0_ne_u0 e ⟨i, hi2⟩ hi1 t (hφ h)
  · intro e i hi1 hi2 d j hj1 hj2 h
    have ⟨he, hij⟩ := hw0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hφ h)
    exact ⟨he, congrArg Fin.val hij⟩

private lemma exists_f21_basis (Q : Type) [Group Q] [Fintype Q] (a b : Q)
    (hcard : Nat.card Q = 21) (hnc : ¬ Commute a b) :
    ∃ x y : Q, orderOf x = 7 ∧ orderOf y = 3 ∧ y * x = x ^ 2 * y := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := Q)
  have hPcard : Nat.card P = 7 := by
    have hm := P.card_eq_multiplicity
    rw [hcard] at hm
    have hfac : (21 : ℕ).factorization 7 = 1 := by
      have h21 : (21 : ℕ) = 3 * 7 := by norm_num
      rw [h21, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by decide : Nat.Prime 3).factorization, (by decide : Nat.Prime 7).factorization]
      simp
    rw [hfac, pow_one] at hm
    exact hm
  have hPidx : (P : Subgroup Q).index = 3 := by
    have hmul := Subgroup.card_mul_index (P : Subgroup Q)
    rw [hPcard, hcard] at hmul
    omega
  have hS_dvd : Nat.card (Sylow 7 Q) ∣ 3 := by
    rw [← hPidx]; exact P.card_dvd_index
  have hS_mod : Nat.card (Sylow 7 Q) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 Q
  have hS_pos : 0 < Nat.card (Sylow 7 Q) := Nat.card_pos
  have hS_le : Nat.card (Sylow 7 Q) ≤ 3 := Nat.le_of_dvd (by decide) hS_dvd
  have hS_eq : Nat.card (Sylow 7 Q) = 1 := by
    rw [Nat.ModEq] at hS_mod
    omega
  haveI : Subsingleton (Sylow 7 Q) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hPnorm : (P : Subgroup Q).Normal := P.normal_of_subsingleton
  obtain ⟨x0, hx0⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hPcard])
  let x : Q := x0.1
  have hx7 : orderOf x = 7 := (Subgroup.orderOf_coe x0).trans hx0
  have hx_pow : x ^ 7 = 1 := by rw [← hx7]; exact pow_orderOf_eq_one x
  have hP_surj : ∀ g ∈ (P : Subgroup Q), ∃ k : Fin 7, g = x ^ k.val := by
    let fP : Fin 7 → (P : Subgroup Q) := fun k => ⟨x ^ k.val, Subgroup.pow_mem _ x0.2 _⟩
    have hfP_inj : Function.Injective fP := by
      intro k1 k2 h
      have hval : x ^ k1.val = x ^ k2.val := congrArg Subtype.val h
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : x ^ (k2.val - k1.val) = 1 := by
          have hsub : k2.val = k1.val + (k2.val - k1.val) := by omega
          rw [hsub, pow_add] at hval
          exact mul_left_cancel (hval.symm.trans (mul_one _).symm)
        have hdvd : orderOf x ∣ k2.val - k1.val := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hx7] at hdvd
        have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h1 : x ^ (k1.val - k2.val) = 1 := by
          have hsub : k1.val = k2.val + (k1.val - k2.val) := by omega
          rw [hsub, pow_add] at hval
          exact mul_left_cancel (hval.trans (mul_one _).symm)
        have hdvd : orderOf x ∣ k1.val - k2.val := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hx7] at hdvd
        have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    have hfP_surj : Function.Surjective fP := by
      haveI : Fintype P := Fintype.ofFinite P
      have hfc : Fintype.card P = 7 := by rw [← Nat.card_eq_fintype_card]; exact hPcard
      exact (Fintype.bijective_iff_injective_and_card fP).mpr ⟨hfP_inj, by rw [Fintype.card_fin, hfc]⟩ |>.2
    intro g hg
    obtain ⟨k, hk⟩ := hfP_surj ⟨g, hg⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  obtain ⟨y0, hy0⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hcard]; decide)
  have hy0_pow : y0 ^ 3 = 1 := by rw [← hy0]; exact pow_orderOf_eq_one y0
  have hconj_mem : y0 * x * y0⁻¹ ∈ (P : Subgroup Q) := hPnorm.conj_mem x x0.2 y0
  obtain ⟨k, hk⟩ := hP_surj _ hconj_mem
  have hconj_n : ∀ n : ℕ, y0 ^ n * x * (y0 ^ n)⁻¹ = x ^ (k.val ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc y0 ^ (n + 1) * x * (y0 ^ (n + 1))⁻¹
          = y0 * (y0 ^ n * x * (y0 ^ n)⁻¹) * y0⁻¹ := by rw [pow_succ']; group
        _ = y0 * x ^ (k.val ^ n) * y0⁻¹ := by rw [ih]
        _ = (y0 * x * y0⁻¹) ^ (k.val ^ n) := by rw [conj_pow]
        _ = (x ^ k.val) ^ (k.val ^ n) := by rw [hk]
        _ = x ^ (k.val ^ (n + 1)) := by rw [← pow_mul, pow_succ']
  have hk3_eq : x ^ (k.val ^ 3) = x := by
    have h3 := hconj_n 3
    rw [hy0_pow, inv_one, one_mul, mul_one] at h3
    exact h3.symm
  have hk_cases : k.val = 1 ∨ k.val = 2 ∨ k.val = 4 := by
    have hmod : x ^ (k.val ^ 3 % 7) = x ^ 1 := by
      rw [← pow_mod_eq hx_pow, hk3_eq, pow_one]
    have h1 : k.val ^ 3 % 7 = 1 := by
      by_contra hne
      have hlt : k.val ^ 3 % 7 < 7 := Nat.mod_lt _ (by decide)
      rcases lt_or_gt_of_ne hne with hlt1 | hgt1
      · have hz : k.val ^ 3 % 7 = 0 := by omega
        rw [hz, pow_zero, pow_one] at hmod
        rw [← hmod, orderOf_one] at hx7; omega
      · have hpow1 : x ^ (k.val ^ 3 % 7 - 1) = 1 := by
          have hsub : k.val ^ 3 % 7 = 1 + (k.val ^ 3 % 7 - 1) := by omega
          rw [hsub, pow_add] at hmod
          exact mul_left_cancel (hmod.trans (mul_one _).symm)
        have hdvd : orderOf x ∣ k.val ^ 3 % 7 - 1 := orderOf_dvd_iff_pow_eq_one.mpr hpow1
        rw [hx7] at hdvd
        have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    fin_cases k <;> simp_all
  rcases hk_cases with hk1 | hk2 | hk4
  · -- k = 1 implies Q is abelian, contradicting ¬ Commute a b
    exfalso
    have hxy : y0 * x = x * y0 := by
      rw [hk1, pow_one] at hk
      calc y0 * x = (y0 * x * y0⁻¹) * y0 := by group
        _ = x * y0 := by rw [hk]
    have hcomm_xy : Commute x y0 := hxy.symm
    let nf0 : F21 → Q := fun p => x ^ p.1.val * y0 ^ p.2.val
    have hnf0_surj : Function.Surjective nf0 := by
      have hfc : Fintype.card Q = 21 := by rw [← Nat.card_eq_fintype_card]; exact hcard
      exact (Fintype.bijective_iff_injective_and_card nf0).mpr ⟨nf_inj hx7 hy0, by simp [hfc]⟩ |>.2
    obtain ⟨pa, rfl⟩ := hnf0_surj a
    obtain ⟨pb, rfl⟩ := hnf0_surj b
    apply hnc
    dsimp only [nf0, Commute, SemiconjBy]
    have hc1 : Commute (y0 ^ pa.2.val) (x ^ pb.1.val) := (hcomm_xy.symm.pow_left _).pow_right _
    have hc2 : Commute (x ^ pa.1.val) (x ^ pb.1.val) := Commute.pow_pow_self x _ _
    have hc3 : Commute (y0 ^ pa.2.val) (y0 ^ pb.2.val) := Commute.pow_pow_self y0 _ _
    have hc4 : Commute (x ^ pa.1.val) (y0 ^ pb.2.val) := (hcomm_xy.pow_left _).pow_right _
    calc (x ^ pa.1.val * y0 ^ pa.2.val) * (x ^ pb.1.val * y0 ^ pb.2.val)
        = x ^ pa.1.val * (y0 ^ pa.2.val * x ^ pb.1.val) * y0 ^ pb.2.val := by group
      _ = x ^ pa.1.val * (x ^ pb.1.val * y0 ^ pa.2.val) * y0 ^ pb.2.val := by rw [hc1.eq]
      _ = (x ^ pa.1.val * x ^ pb.1.val) * (y0 ^ pa.2.val * y0 ^ pb.2.val) := by group
      _ = (x ^ pb.1.val * x ^ pa.1.val) * (y0 ^ pb.2.val * y0 ^ pa.2.val) := by rw [hc2.eq, hc3.eq]
      _ = x ^ pb.1.val * (x ^ pa.1.val * y0 ^ pb.2.val) * y0 ^ pa.2.val := by group
      _ = x ^ pb.1.val * (y0 ^ pb.2.val * x ^ pa.1.val) * y0 ^ pa.2.val := by rw [hc4.eq]
      _ = (x ^ pb.1.val * y0 ^ pb.2.val) * (x ^ pa.1.val * y0 ^ pa.2.val) := by group
  · refine ⟨x, y0, hx7, hy0, ?_⟩
    rw [hk2] at hk
    calc y0 * x = (y0 * x * y0⁻¹) * y0 := by group
      _ = x ^ 2 * y0 := by rw [hk]
  · refine ⟨x, y0⁻¹, hx7, by rw [orderOf_inv]; exact hy0, ?_⟩
    rw [hk4] at hk
    have hsq : y0 * x ^ 2 * y0⁻¹ = x := by
      calc y0 * x ^ 2 * y0⁻¹ = (y0 * x * y0⁻¹) ^ 2 := by rw [conj_pow]
        _ = (x ^ 4) ^ 2 := by rw [hk]
        _ = x ^ 8 := by rw [← pow_mul]
        _ = x ^ (8 % 7) := pow_mod_eq hx_pow 8
        _ = x := by simp
    calc y0⁻¹ * x = y0⁻¹ * (y0 * x ^ 2 * y0⁻¹) := by rw [hsq]
      _ = x ^ 2 * y0⁻¹ := by group

private lemma basis_change_x {Q : Type} [Group Q] [Fintype Q] {x y : Q}
    (hx7 : orderOf x = 7) (hyx : y * x = x ^ 2 * y)
    {r : Fin 7} (hr : r.val ≠ 0) :
    orderOf (x ^ r.val) = 7 ∧ y * x ^ r.val = (x ^ r.val) ^ 2 * y := by
  constructor
  · rw [orderOf_pow, hx7]
    have hcop : Nat.gcd 7 r.val = 1 := by
      fin_cases r <;> simp_all
    rw [hcop, Nat.div_one]
  · rw [y_mul_xpow hyx, ← pow_mul, mul_comm 2 r.val]

private lemma basis_change_y {Q : Type} [Group Q] {x y : Q}
    (hx7 : orderOf x = 7) (hy3 : orderOf y = 3) (hyx : y * x = x ^ 2 * y)
    (r : Fin 7) :
    orderOf (x ^ r.val * y) = 3 ∧ (x ^ r.val * y) * x = x ^ 2 * (x ^ r.val * y) := by
  have hx_pow : x ^ 7 = 1 := by rw [← hx7]; exact pow_orderOf_eq_one x
  have hy_pow : y ^ 3 = 1 := by rw [← hy3]; exact pow_orderOf_eq_one y
  have hrel : (x ^ r.val * y) * x = x ^ 2 * (x ^ r.val * y) := by
    calc (x ^ r.val * y) * x = x ^ r.val * (y * x) := by rw [mul_assoc]
      _ = x ^ r.val * (x ^ 2 * y) := by rw [hyx]
      _ = (x ^ r.val * x ^ 2) * y := by rw [mul_assoc]
      _ = (x ^ 2 * x ^ r.val) * y := by rw [(Commute.pow_pow_self x r.val 2).eq]
      _ = x ^ 2 * (x ^ r.val * y) := by rw [mul_assoc]
  refine ⟨?_, hrel⟩
  have hcube : (x ^ r.val * y) ^ 3 = 1 := by
    calc (x ^ r.val * y) ^ 3
        = x ^ r.val * (y * x ^ r.val) * (y * x ^ r.val) * y := by
          rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]; group
      _ = x ^ r.val * (x ^ (2 * r.val) * y) * (x ^ (2 * r.val) * y) * y := by
          rw [y_mul_xpow hyx]
      _ = x ^ (3 * r.val) * (y * x ^ (2 * r.val)) * y ^ 2 := by
          rw [show (3 * r.val : ℕ) = r.val + 2 * r.val by omega, pow_add, pow_two]; group
      _ = x ^ (3 * r.val) * (x ^ (2 * (2 * r.val)) * y) * y ^ 2 := by
          rw [y_mul_xpow hyx]
      _ = x ^ (7 * r.val) * y ^ 3 := by
          rw [show (7 * r.val : ℕ) = 3 * r.val + 2 * (2 * r.val) by omega,
            pow_add, show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; group
      _ = 1 := by rw [pow_mul, hx_pow, one_pow, hy_pow, mul_one]
  have hne : x ^ r.val * y ≠ 1 := by
    intro h
    have hinj := nf_inj hx7 hy3
    have h0 : (r, (1 : Fin 3)) = (0, 0) := hinj (by simpa using h)
    have : (1 : Fin 3) = 0 := congrArg Prod.snd h0
    exact absurd this (by decide)
  have hdvd : orderOf (x ^ r.val * y) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hcube
  have hne1 : orderOf (x ^ r.val * y) ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  have hpos : 0 < orderOf (x ^ r.val * y) := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf (x ^ r.val * y) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (x ^ r.val * y) <;> simp_all

private lemma basis_change_y2 {Q : Type} [Group Q] {x y : Q}
    (hx7 : orderOf x = 7) (hy3 : orderOf y = 3) (hyx : y * x = x ^ 2 * y)
    (r : Fin 7) :
    ∃ r' : Fin 7, (x ^ r.val * y ^ 2)⁻¹ = x ^ r'.val * y := by
  have hx_pow : x ^ 7 = 1 := by rw [← hx7]; exact pow_orderOf_eq_one x
  have hy_pow : y ^ 3 = 1 := by rw [← hy3]; exact pow_orderOf_eq_one y
  have hy2_inv : (y ^ 2)⁻¹ = y := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ, hy_pow]
  have hxr_inv : (x ^ r.val)⁻¹ = x ^ ((7 - r.val) % 7) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, pow_mod_eq hx_pow]
    have : (r.val + (7 - r.val) % 7) % 7 = 0 := by fin_cases r <;> decide
    rw [this, pow_zero]
  refine ⟨⟨(2 * ((7 - r.val) % 7)) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
  calc (x ^ r.val * y ^ 2)⁻¹ = (y ^ 2)⁻¹ * (x ^ r.val)⁻¹ := mul_inv_rev _ _
    _ = y * x ^ ((7 - r.val) % 7) := by rw [hy2_inv, hxr_inv]
    _ = x ^ (2 * ((7 - r.val) % 7)) * y := y_mul_xpow hyx _
    _ = x ^ ((2 * ((7 - r.val) % 7)) % 7) * y := by rw [← pow_mod_eq hx_pow]

end Erdos64PrismF21

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro Q _ _ a b _hgen _hodd hnc _hmet _hmon _hnot1 _hnot2 _hnot3 hcard
  obtain ⟨x, y, hx7, hy3, hyx⟩ := Erdos64PrismF21.exists_f21_basis Q a b hcard hnc
  have hfc : Fintype.card Q = 21 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hsurj : ∀ (x' y' : Q), orderOf x' = 7 → orderOf y' = 3 →
      ∀ g : Q, ∃ i : Fin 7, ∃ j : Fin 3, x' ^ i.val * y' ^ j.val = g := by
    intro x' y' hx' hy' g
    have hs : Function.Surjective (fun p : Erdos64PrismF21.F21 => x' ^ p.1.val * y' ^ p.2.val) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Erdos64PrismF21.nf_inj hx' hy', by simp [hfc]⟩ |>.2
    obtain ⟨⟨i, j⟩, h⟩ := hs g
    exact ⟨i, j, h⟩
  obtain ⟨ia, ja, ha_eq⟩ := hsurj x y hx7 hy3 a
  obtain ⟨ib, jb, hb_eq⟩ := hsurj x y hx7 hy3 b
  -- ha_eq : x ^ ia.val * y ^ ja.val = a
  have ha_eq' : a = x ^ ia.val * y ^ ja.val := ha_eq.symm
  have hb_eq' : b = x ^ ib.val * y ^ jb.val := hb_eq.symm
  have hja_jb : ¬ (ja.val = 0 ∧ jb.val = 0) := by
    rintro ⟨hja0, hjb0⟩
    apply hnc
    rw [ha_eq', hb_eq', hja0, hjb0, pow_zero, mul_one, mul_one]
    exact Commute.pow_pow_self x ia.val ib.val
  by_cases hja0 : ja.val = 0
  · -- Case A: ja = 0, jb ≠ 0
    have hjb0 : jb.val ≠ 0 := fun h => hja_jb ⟨hja0, h⟩
    have hia0 : ia.val ≠ 0 := by
      intro h0
      apply hnc
      rw [ha_eq', h0, hja0, pow_zero, pow_zero, mul_one]
      exact Commute.one_left b
    obtain ⟨hx'7, hyx'⟩ := Erdos64PrismF21.basis_change_x hx7 hyx hia0
    let x' := x ^ ia.val
    have ha_x' : a = x' := by rw [ha_eq', hja0, pow_zero, mul_one]
    obtain ⟨ib', jb', hb'_eq⟩ := hsurj x' y hx'7 hy3 b
    have hjb'0 : jb'.val ≠ 0 := by
      intro h0
      apply hnc
      rw [ha_x', ← hb'_eq, h0, pow_zero, mul_one]
      exact Commute.pow_right (Commute.refl x') ib'.val
    have hjb'_cases : jb'.val = 1 ∨ jb'.val = 2 := by omega
    rcases hjb'_cases with hjb1 | hjb2
    · obtain ⟨hy'3, hy'x'⟩ := Erdos64PrismF21.basis_change_y hx'7 hy3 hyx' ib'
      have hb_y' : b = x' ^ (0 : Fin 7).val * (x' ^ ib'.val * y) ^ (1 : Fin 3).val := by
        simp [← hb'_eq, hjb1]
      exact Erdos64PrismF21.embed_f21 Q a b x' (x' ^ ib'.val * y) hx'7 hy'3 hy'x'
        (1, 0) (0, 1) (by simpa using ha_x') hb_y' (by decide) (by decide)
        Erdos64PrismF21.u_c73_1 Erdos64PrismF21.w_c73_1
        Erdos64PrismF21.u_c73_1_inj Erdos64PrismF21.w_c73_1_start Erdos64PrismF21.w_c73_1_end
        Erdos64PrismF21.w_c73_1_adj Erdos64PrismF21.w_c73_1_ne_u Erdos64PrismF21.w_c73_1_inj
    · obtain ⟨r', hr'⟩ := Erdos64PrismF21.basis_change_y2 hx'7 hy3 hyx' ib'
      obtain ⟨hy'3, hy'x'⟩ := Erdos64PrismF21.basis_change_y hx'7 hy3 hyx' r'
      let y' := x' ^ r'.val * y
      have hy'_pow : y' ^ 3 = 1 := by rw [← hy'3]; exact pow_orderOf_eq_one y'
      have hb_y' : b = x' ^ (0 : Fin 7).val * y' ^ (2 : Fin 3).val := by
        have hbinv : b⁻¹ = y' := by rw [← hb'_eq, hjb2]; exact hr'
        have hb2 : b = y' ^ 2 := by
          calc b = (b⁻¹)⁻¹ := (inv_inv b).symm
            _ = y'⁻¹ := by rw [hbinv]
            _ = y' ^ 2 := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', hy'_pow]
        simpa using hb2
      exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
        (1, 0) (0, 2) (by simpa using ha_x') hb_y' (by decide) (by decide)
        Erdos64PrismF21.u_c73_2 Erdos64PrismF21.w_c73_2
        Erdos64PrismF21.u_c73_2_inj Erdos64PrismF21.w_c73_2_start Erdos64PrismF21.w_c73_2_end
        Erdos64PrismF21.w_c73_2_adj Erdos64PrismF21.w_c73_2_ne_u Erdos64PrismF21.w_c73_2_inj
  · by_cases hjb0 : jb.val = 0
    · -- Case B: ja ≠ 0, jb = 0
      have hib0 : ib.val ≠ 0 := by
        intro h0
        apply hnc
        rw [hb_eq', h0, hjb0, pow_zero, pow_zero, mul_one]
        exact Commute.one_right a
      obtain ⟨hx'7, hyx'⟩ := Erdos64PrismF21.basis_change_x hx7 hyx hib0
      let x' := x ^ ib.val
      have hb_x' : b = x' := by rw [hb_eq', hjb0, pow_zero, mul_one]
      obtain ⟨ia', ja', ha'_eq⟩ := hsurj x' y hx'7 hy3 a
      have hja'0 : ja'.val ≠ 0 := by
        intro h0
        apply hnc
        rw [hb_x', ← ha'_eq, h0, pow_zero, mul_one]
        exact Commute.pow_left (Commute.refl x') ia'.val
      have hja'_cases : ja'.val = 1 ∨ ja'.val = 2 := by omega
      rcases hja'_cases with hja1 | hja2
      · obtain ⟨hy'3, hy'x'⟩ := Erdos64PrismF21.basis_change_y hx'7 hy3 hyx' ia'
        have ha_y' : a = x' ^ (0 : Fin 7).val * (x' ^ ia'.val * y) ^ (1 : Fin 3).val := by
          simp [← ha'_eq, hja1]
        exact Erdos64PrismF21.embed_f21 Q a b x' (x' ^ ia'.val * y) hx'7 hy'3 hy'x'
          (0, 1) (1, 0) ha_y' (by simpa using hb_x') (by decide) (by decide)
          Erdos64PrismF21.u_c37_1 Erdos64PrismF21.w_c37_1
          Erdos64PrismF21.u_c37_1_inj Erdos64PrismF21.w_c37_1_start Erdos64PrismF21.w_c37_1_end
          Erdos64PrismF21.w_c37_1_adj Erdos64PrismF21.w_c37_1_ne_u Erdos64PrismF21.w_c37_1_inj
      · obtain ⟨r', hr'⟩ := Erdos64PrismF21.basis_change_y2 hx'7 hy3 hyx' ia'
        obtain ⟨hy'3, hy'x'⟩ := Erdos64PrismF21.basis_change_y hx'7 hy3 hyx' r'
        let y' := x' ^ r'.val * y
        have hy'_pow : y' ^ 3 = 1 := by rw [← hy'3]; exact pow_orderOf_eq_one y'
        have ha_y' : a = x' ^ (0 : Fin 7).val * y' ^ (2 : Fin 3).val := by
          have hainv : a⁻¹ = y' := by rw [← ha'_eq, hja2]; exact hr'
          have ha2 : a = y' ^ 2 := by
            calc a = (a⁻¹)⁻¹ := (inv_inv a).symm
              _ = y'⁻¹ := by rw [hainv]
              _ = y' ^ 2 := by
                apply inv_eq_of_mul_eq_one_right
                rw [← pow_succ', hy'_pow]
          simpa using ha2
        exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
          (0, 2) (1, 0) ha_y' (by simpa using hb_x') (by decide) (by decide)
          Erdos64PrismF21.u_c37_2 Erdos64PrismF21.w_c37_2
          Erdos64PrismF21.u_c37_2_inj Erdos64PrismF21.w_c37_2_start Erdos64PrismF21.w_c37_2_end
          Erdos64PrismF21.w_c37_2_adj Erdos64PrismF21.w_c37_2_ne_u Erdos64PrismF21.w_c37_2_inj
    · -- Case C: ja ≠ 0, jb ≠ 0
      have hja_cases : ja.val = 1 ∨ ja.val = 2 := by omega
      -- Normalize y' so that a = y' or a = y'^2
      have hstepC : ∀ (y' : Q) (sa : Fin 3),
          orderOf y' = 3 → y' * x = x ^ 2 * y' →
          (sa.val = 1 ∨ sa.val = 2) → a = y' ^ sa.val →
          Erdos64PrismF21.Goal Q a b := by
        intro y' sa hy'3 hy'x hsa ha_y'
        obtain ⟨rb, sb, hb'_eq⟩ := hsurj x y' hx7 hy'3 b
        have hrb0 : rb.val ≠ 0 := by
          intro h0
          apply hnc
          rw [ha_y', ← hb'_eq, h0, pow_zero, one_mul]
          exact Commute.pow_pow_self y' sa.val sb.val
        have hsb0 : sb.val ≠ 0 := by
          intro h0
          -- If sb = 0 then b = x^rb, contradicting jb ≠ 0!
          have hb_x : (fun p : Erdos64PrismF21.F21 => x ^ p.1.val * y ^ p.2.val) (rb, 0) =
              (fun p : Erdos64PrismF21.F21 => x ^ p.1.val * y ^ p.2.val) (ib, jb) := by
            dsimp only
            rw [show (0 : Fin 3).val = 0 from rfl, pow_zero, mul_one, ← hb_eq']
            rw [h0, pow_zero, mul_one] at hb'_eq
            exact hb'_eq
          have hpair := Erdos64PrismF21.nf_inj hx7 hy3 hb_x
          have : (0 : Fin 3) = jb := congrArg Prod.snd hpair
          exact hjb0 (congrArg Fin.val this.symm)
        obtain ⟨hx'7, hy'x'⟩ := Erdos64PrismF21.basis_change_x hx7 hy'x hrb0
        let x' := x ^ rb.val
        have ha_nf : a = x' ^ (0 : Fin 7).val * y' ^ sa.val := by simpa using ha_y'
        have hb_nf : b = x' ^ (1 : Fin 7).val * y' ^ sb.val := by simpa [x'] using hb'_eq.symm
        have hsb_cases : sb.val = 1 ∨ sb.val = 2 := by omega
        rcases hsa with hsa1 | hsa2 <;> rcases hsb_cases with hsb1 | hsb2
        · exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
            (0, 1) (1, 1) (by simpa [hsa1] using ha_nf) (by simpa [hsb1] using hb_nf)
            (by decide) (by decide)
            Erdos64PrismF21.u_c33_11 Erdos64PrismF21.w_c33_11
            Erdos64PrismF21.u_c33_11_inj Erdos64PrismF21.w_c33_11_start Erdos64PrismF21.w_c33_11_end
            Erdos64PrismF21.w_c33_11_adj Erdos64PrismF21.w_c33_11_ne_u Erdos64PrismF21.w_c33_11_inj
        · exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
            (0, 1) (1, 2) (by simpa [hsa1] using ha_nf) (by simpa [hsb2] using hb_nf)
            (by decide) (by decide)
            Erdos64PrismF21.u_c33_12 Erdos64PrismF21.w_c33_12
            Erdos64PrismF21.u_c33_12_inj Erdos64PrismF21.w_c33_12_start Erdos64PrismF21.w_c33_12_end
            Erdos64PrismF21.w_c33_12_adj Erdos64PrismF21.w_c33_12_ne_u Erdos64PrismF21.w_c33_12_inj
        · exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
            (0, 2) (1, 1) (by simpa [hsa2] using ha_nf) (by simpa [hsb1] using hb_nf)
            (by decide) (by decide)
            Erdos64PrismF21.u_c33_21 Erdos64PrismF21.w_c33_21
            Erdos64PrismF21.u_c33_21_inj Erdos64PrismF21.w_c33_21_start Erdos64PrismF21.w_c33_21_end
            Erdos64PrismF21.w_c33_21_adj Erdos64PrismF21.w_c33_21_ne_u Erdos64PrismF21.w_c33_21_inj
        · exact Erdos64PrismF21.embed_f21 Q a b x' y' hx'7 hy'3 hy'x'
            (0, 2) (1, 2) (by simpa [hsa2] using ha_nf) (by simpa [hsb2] using hb_nf)
            (by decide) (by decide)
            Erdos64PrismF21.u_c33_22 Erdos64PrismF21.w_c33_22
            Erdos64PrismF21.u_c33_22_inj Erdos64PrismF21.w_c33_22_start Erdos64PrismF21.w_c33_22_end
            Erdos64PrismF21.w_c33_22_adj Erdos64PrismF21.w_c33_22_ne_u Erdos64PrismF21.w_c33_22_inj
      rcases hja_cases with hja1 | hja2
      · obtain ⟨hy'3, hy'x⟩ := Erdos64PrismF21.basis_change_y hx7 hy3 hyx ia
        exact hstepC (x ^ ia.val * y) 1 hy'3 hy'x (Or.inl rfl) (by simpa [hja1] using ha_eq')
      · obtain ⟨r', hr'⟩ := Erdos64PrismF21.basis_change_y2 hx7 hy3 hyx ia
        obtain ⟨hy'3, hy'x⟩ := Erdos64PrismF21.basis_change_y hx7 hy3 hyx r'
        let y' := x ^ r'.val * y
        have hy'_pow : y' ^ 3 = 1 := by rw [← hy'3]; exact pow_orderOf_eq_one y'
        have ha2 : a = y' ^ (2 : Fin 3).val := by
          have hainv : a⁻¹ = y' := by rw [ha_eq', hja2]; exact hr'
          calc a = (a⁻¹)⁻¹ := (inv_inv a).symm
            _ = y'⁻¹ := by rw [hainv]
            _ = y' ^ 2 := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', hy'_pow]
        exact hstepC y' 2 hy'3 hy'x (Or.inr rfl) ha2
