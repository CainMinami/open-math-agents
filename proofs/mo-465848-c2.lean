import OMAStatements.S_mo_465848_c2
import Mathlib

namespace Braid465848

open OMA.S_mo_465848_c2

/-- Exponent sum of a signed word. -/
def esum {n : ℕ} (w : List (Fin (n-1) × Bool)) : ℤ :=
  (w.map fun a => if a.2 then (1 : ℤ) else -1).sum

lemma esum_cons {n : ℕ} (a : Fin (n-1) × Bool) (w : List (Fin (n-1) × Bool)) :
    esum (a :: w) = (if a.2 then 1 else -1) + esum w := by
  simp [esum]

lemma esum_eq {n : ℕ} (w : List (Fin (n-1) × Bool)) :
    esum w = (w.countP (fun a => a.2) : ℤ) - (w.countP (fun a => !a.2) : ℤ) := by
  induction w with
  | nil => simp [esum]
  | cons a w ih =>
    rw [esum_cons, ih, List.countP_cons, List.countP_cons]
    cases a.2 <;> simp <;> ring

lemma len_eq {n : ℕ} (w : List (Fin (n-1) × Bool)) :
    (w.length : ℤ) = (w.countP (fun a => a.2) : ℤ) + (w.countP (fun a => !a.2) : ℤ) := by
  have := List.length_eq_countP_add_countP (fun a : Fin (n-1) × Bool => a.2) (l := w)
  rw [this]
  push_cast
  congr 2
  apply List.countP_congr
  intro a _
  cases a.2 <;> simp

lemma abs_esum_le {n : ℕ} (w : List (Fin (n-1) × Bool)) : |esum w| ≤ w.length := by
  rw [esum_eq, len_eq, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (w.countP (fun a => a.2)) : (0 : ℤ) ≤ _),
    (Nat.cast_nonneg (w.countP (fun a => !a.2)) : (0 : ℤ) ≤ _)]

/-- The exponent sum homomorphism. -/
noncomputable def expHom (n : ℕ) : Braid n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n-1) => Multiplicative.ofAdd (1 : ℤ)) (by
    rintro r (⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩)
    · simp
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one])

lemma expHom_value {n : ℕ} (w : List (Fin (n-1) × Bool)) :
    expHom n (value w) = Multiplicative.ofAdd (esum w) := by
  induction w with
  | nil => simp [value, esum]
  | cons a w ih =>
    have h1 : value (a :: w) = (if a.2 then gen n a.1 else (gen n a.1)⁻¹) * value w := by
      simp [value]
    have h2 : expHom n (gen n a.1) = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
    rw [h1, map_mul, ih, esum_cons]
    cases a.2 <;> simp [h2]

theorem same_sign (n : ℕ) (w : List (Fin (n-1) × Bool))
    (hw : (∀ a ∈ w, a.2 = true) ∨ (∀ a ∈ w, a.2 = false)) : Minimal w := by
  intro v hv
  have h1 := congrArg (expHom n) hv
  rw [expHom_value, expHom_value] at h1
  have h2 : esum v = esum w := by simpa using h1
  have h3 := abs_esum_le v
  have h4 : |esum w| = w.length := by
    rw [esum_eq, len_eq]
    rcases hw with hw | hw
    · have : w.countP (fun a => !a.2) = 0 := List.countP_eq_zero.2 fun a ha => by simp [hw a ha]
      rw [this]; simp
    · have : w.countP (fun a => a.2) = 0 := List.countP_eq_zero.2 fun a ha => by simp [hw a ha]
      rw [this]; simp
  rw [h2, h4] at h3
  exact_mod_cast h3

lemma value_two (w : List (Fin (2-1) × Bool)) : value w = gen 2 0 ^ esum w := by
  induction w with
  | nil => simp [value, esum]
  | cons a w ih =>
    have h1 : value (a :: w) = (if a.2 then gen 2 a.1 else (gen 2 a.1)⁻¹) * value w := by
      simp [value]
    have h0 : a.1 = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h1, ih, esum_cons, h0, zpow_add]
    cases a.2 <;> simp

theorem two (u : List (Fin (2-1) × Bool)) (i : Fin (2-1)) (ε : Bool)
    (h : Minimal (u ++ [(i, ε)])) : Minimal ((u ++ [(i, ε)]) ++ [(i, ε)]) := by
  set w := u ++ [(i, ε)] with hw
  -- the shortest representative
  let v : List (Fin (2-1) × Bool) := List.replicate (esum w).natAbs (0, decide (0 ≤ esum w))
  have key : ∀ s : ℤ, esum (List.replicate s.natAbs ((0 : Fin (2-1)), decide (0 ≤ s))) = s := by
    intro s
    simp only [esum, List.map_replicate, List.sum_replicate]
    rcases le_or_gt 0 s with h0 | h0
    · simp [h0]
    · simp [not_le.2 h0, abs_of_neg h0]
  have hv : esum v = esum w := key _
  have h1 := h v (by rw [value_two, value_two, hv])
  have h2 : (w.length : ℤ) ≤ |esum w| := by
    have : v.length = (esum w).natAbs := List.length_replicate
    rw [this] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  rw [esum_eq, len_eq] at h2
  have hc1 := (Nat.cast_nonneg (w.countP (fun a => a.2)) : (0 : ℤ) ≤ _)
  have hc2 := (Nat.cast_nonneg (w.countP (fun a => !a.2)) : (0 : ℤ) ≤ _)
  have hlast : (i, ε) ∈ w := by simp [w]
  apply same_sign
  rcases abs_cases ((w.countP (fun a => a.2) : ℤ) - (w.countP (fun a => !a.2) : ℤ)) with ⟨h3, -⟩ | ⟨h3, -⟩
  · have h4 : w.countP (fun a => !a.2) = 0 := by rw [h3] at h2; omega
    have h5 := List.countP_eq_zero.1 h4
    left
    intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · simpa using h5 a ha
    · simpa using h5 _ hlast
  · have h4 : w.countP (fun a => a.2) = 0 := by rw [h3] at h2; omega
    have h5 := List.countP_eq_zero.1 h4
    right
    intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · simpa using h5 a ha
    · simpa using h5 _ hlast

end Braid465848

theorem OMA.solution : type_of% @OMA.S_mo_465848_c2.main :=
  ⟨Braid465848.same_sign, Braid465848.two⟩
