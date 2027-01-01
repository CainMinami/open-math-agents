import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3
-- Credit: @Zauberio

/-!
# Exact Splice-Averaging Principle (`R4.H1.R4.H2.R3.H3.R3.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H4`:
letting `d = n.sqrt / 2` and `L = 2*d*d`, the map
`(A, bg) ↦ (splice A bg, fun k => bg (2*d + k))` is an explicit bijection
`Equiv ((Fin L → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin L → Bool))`.
Hence summing `|{A | P (splice A bg, r) = true}|` over all `(bg, r)` equals
`2^L * |{z | P z = true}|`. If every `(bg, r)` slice has density `< q`, then the total
density `|s| / 2^(n + m)` is strictly less than `q`.
-/

namespace OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H4

open Finset

private lemma two_d_add_two_d_sq_le (n : ℕ) :
    2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) ≤ n := by
  set d := n.sqrt / 2
  have hle : 2 * d ≤ n.sqrt := Nat.mul_div_le n.sqrt 2
  have hsq : (2 * d) * (2 * d) ≤ n :=
    le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le n)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · nlinarith

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H4 := by
  intro n m P q
  dsimp only
  intro hslice s hs
  set d := n.sqrt / 2
  set L := 2 * d * d
  have hbound : 2 * d + L ≤ n := two_d_add_two_d_sq_le n
  let splice : (Fin L → Bool) → (Fin n → Bool) → (Fin n → Bool) := fun A bg j =>
    if h : 2 * d ≤ j.val ∧ j.val < 2 * d + L then A ⟨j.val - 2 * d, by omega⟩ else bg j
  let extract : (Fin n → Bool) → (Fin L → Bool) := fun x k =>
    x ⟨2 * d + k.val, by omega⟩
  let e : ((Fin L → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin L → Bool)) :=
    { toFun := fun p => (splice p.1 p.2, extract p.2)
      invFun := fun p => (extract p.1, splice p.2 p.1)
      left_inv := by
        rintro ⟨A, bg⟩
        ext k
        · simp only [extract, splice]
          rw [dif_pos (by omega)]
          congr 1
          apply Fin.ext
          dsimp only
          omega
        · simp only [extract, splice]
          by_cases h : 2 * d ≤ k.val ∧ k.val < 2 * d + L
          · rw [dif_pos h]
            congr 1
            apply Fin.ext
            dsimp only
            omega
          · rw [dif_neg h, dif_neg h]
      right_inv := by
        rintro ⟨x, mid⟩
        ext k
        · simp only [extract, splice]
          by_cases h : 2 * d ≤ k.val ∧ k.val < 2 * d + L
          · rw [dif_pos h]
            congr 1
            apply Fin.ext
            dsimp only
            omega
          · rw [dif_neg h, dif_neg h]
        · simp only [extract, splice]
          rw [dif_pos (by omega)]
          congr 1
          apply Fin.ext
          dsimp only
          omega }
  let e3 : (((Fin L → Bool) × (Fin n → Bool)) × (Fin m → Bool)) ≃
      (((Fin n → Bool) × (Fin m → Bool)) × (Fin L → Bool)) :=
    { toFun := fun p => ((splice p.1.1 p.1.2, p.2), extract p.1.2)
      invFun := fun p => ((extract p.1.1, splice p.2 p.1.1), p.1.2)
      left_inv := by
        rintro ⟨⟨A, bg⟩, r⟩
        have h := e.left_inv (A, bg)
        exact Prod.ext h rfl
      right_inv := by
        rintro ⟨⟨x, r⟩, mid⟩
        have h1 : splice (extract x) (splice mid x) = x := congrArg Prod.fst (e.right_inv (x, mid))
        have h2 : extract (splice mid x) = mid := congrArg Prod.snd (e.right_inv (x, mid))
        exact Prod.ext (Prod.ext h1 rfl) h2 }
  let S_all : Finset ((Fin n → Bool) × (Fin m → Bool)) :=
    univ.filter fun z => P z = true
  have hs_le : s.card ≤ S_all.card := by
    apply Finset.card_le_card
    intro z hz
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs z hz
  -- Double counting via e3
  let LHS_set : Finset (((Fin L → Bool) × (Fin n → Bool)) × (Fin m → Bool)) :=
    univ.filter fun p => P (splice p.1.1 p.1.2, p.2) = true
  let RHS_set : Finset (((Fin n → Bool) × (Fin m → Bool)) × (Fin L → Bool)) :=
    univ.filter fun p => P p.1 = true
  have hcard_eq : LHS_set.card = RHS_set.card := by
    apply Finset.card_bij (fun p _ => e3 p)
    · intro p hp
      simp only [LHS_set, RHS_set, Finset.mem_filter, Finset.mem_univ, true_and, e3] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact e3.injective h
    · intro q' hq'
      refine ⟨e3.symm q', ?_, e3.apply_symm_apply q'⟩
      simp only [LHS_set, RHS_set, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      change P (splice (extract q'.1.1) (splice q'.2 q'.1.1), q'.1.2) = true
      have hx : splice (extract q'.1.1) (splice q'.2 q'.1.1) = q'.1.1 :=
        congrArg Prod.fst (e.right_inv (q'.1.1, q'.2))
      rw [hx]
      exact hq'
  have hRHS : RHS_set.card = S_all.card * 2 ^ L := by
    have hprod : RHS_set = S_all ×ˢ (univ : Finset (Fin L → Bool)) := by
      ext ⟨z, mid⟩
      simp [RHS_set, S_all]
    rw [hprod, Finset.card_product]
    simp [Fintype.card_pi, Fintype.card_bool]
  have hLHS : LHS_set.card =
      ∑ p : (Fin n → Bool) × (Fin m → Bool),
        (univ.filter fun A : Fin L → Bool => P (splice A p.1, p.2) = true).card := by
    have hbij :
        LHS_set.card =
        ((univ : Finset ((Fin n → Bool) × (Fin m → Bool))).sigma fun p =>
          univ.filter fun A : Fin L → Bool => P (splice A p.1, p.2) = true).card := by
      apply Finset.card_bij (fun x _ => ⟨(x.1.2, x.2), x.1.1⟩)
      · intro x hx
        simp only [LHS_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
        rcases x₁ with ⟨⟨A₁, bg₁⟩, r₁⟩
        rcases x₂ with ⟨⟨A₂, bg₂⟩, r₂⟩
        simp only at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        rfl
      · intro y hy
        rcases y with ⟨⟨bg, r⟩, A⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
        exact ⟨((A, bg), r), by simpa [LHS_set] using hy, rfl⟩
    rw [hbij, Finset.card_sigma]
  have h2L : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
  have h2nm : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  have hterm : ∀ p : (Fin n → Bool) × (Fin m → Bool),
      ((univ.filter fun A : Fin L → Bool => P (splice A p.1, p.2) = true).card : ℚ) <
        q * (2 : ℚ) ^ L := by
    intro ⟨bg, r⟩
    have h := hslice bg r
    rwa [div_lt_iff₀ h2L] at h
  have hne : (univ : Finset ((Fin n → Bool) × (Fin m → Bool))).Nonempty :=
    ⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩
  have hsum_lt :
      ∑ p : (Fin n → Bool) × (Fin m → Bool),
        ((univ.filter fun A : Fin L → Bool => P (splice A p.1, p.2) = true).card : ℚ) <
      ∑ _p : (Fin n → Bool) × (Fin m → Bool), q * (2 : ℚ) ^ L :=
    Finset.sum_lt_sum_of_nonempty hne (fun p _ => hterm p)
  have hsum_lhs_eq : (LHS_set.card : ℚ) =
      ∑ p : (Fin n → Bool) × (Fin m → Bool),
        ((univ.filter fun A : Fin L → Bool => P (splice A p.1, p.2) = true).card : ℚ) := by
    rw [hLHS]; push_cast; rfl
  have hsum_rhs_eq :
      (∑ _p : (Fin n → Bool) × (Fin m → Bool), q * (2 : ℚ) ^ L) =
        (2 : ℚ) ^ (n + m) * (q * (2 : ℚ) ^ L) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_u : ((univ : Finset ((Fin n → Bool) × (Fin m → Bool))).card : ℚ) =
        (2 : ℚ) ^ (n + m) := by
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, pow_add]
    rw [hcard_u]
  have hS_lt : (S_all.card : ℚ) * (2 : ℚ) ^ L < (2 : ℚ) ^ (n + m) * (q * (2 : ℚ) ^ L) := by
    have h1 : (S_all.card : ℚ) * (2 : ℚ) ^ L = (LHS_set.card : ℚ) := by
      rw [hcard_eq, hRHS]; push_cast; rfl
    rw [h1, hsum_lhs_eq, ← hsum_rhs_eq]
    exact hsum_lt
  have hS_lt' : (S_all.card : ℚ) < (2 : ℚ) ^ (n + m) * q := by
    have h2 : (S_all.card : ℚ) * (2 : ℚ) ^ L < ((2 : ℚ) ^ (n + m) * q) * (2 : ℚ) ^ L := by
      linarith
    exact lt_of_mul_lt_mul_right h2 h2L.le
  have hs_lt' : (s.card : ℚ) < q * (2 : ℚ) ^ (n + m) := by
    have hs_q : (s.card : ℚ) ≤ (S_all.card : ℚ) := by exact_mod_cast hs_le
    linarith
  rwa [div_lt_iff₀ h2nm]

end OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H4 :=
  OMA.Proof_R4_H1_R4_H2_R3_H3_R3_H4.h4_main
