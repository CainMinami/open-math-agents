import OMAStatements.S_mo_281537_c2
-- Problem: mo-281537-c2
-- Upstream: open-math-agents statements/mo-281537-c2.lean (declaration OMA.S_mo_281537_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! The shape is a finite down-set (checked coordinatewise). With decidable instances for the
product order, the 720 bijections `S ≃ Fin 6` are enumerated by the kernel (`decide +kernel`),
and exactly 25 are strictly monotone. Since `25` does not divide `6! = 720`, no hook-length
style product formula `25 · ∏ h = 6!` exists. -/

namespace OMA.P281
open OMA.S_mo_281537_c2

instance decLE3 : DecidableRel (α := ℕ × ℕ × ℕ) (· ≤ ·) := fun a b =>
  decidable_of_iff (a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2) (by
    simp [Prod.le_def])

instance decLTS : DecidableRel (α := ↥S) (· < ·) := fun a b =>
  decidable_of_iff ((a : ℕ × ℕ × ℕ) ≤ b ∧ ¬ (b : ℕ × ℕ × ℕ) ≤ a) (by
    rw [← lt_iff_le_not_ge]; rfl)

instance : Fintype (Fill S) := by
  unfold Fill StrictMono; infer_instance

lemma card25 : Nat.card (Fill S) = 25 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma down : ∀ x ∈ S, ∀ y : ℕ × ℕ × ℕ, y ≤ x → y ∈ S := by
  intro x hx y hy
  obtain ⟨a, b, c⟩ := y
  obtain ⟨p, q, r⟩ := x
  simp only [Prod.mk_le_mk] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx ⊢
  omega

lemma cardS : S.card = 6 := by decide

lemma nofac : ¬ ∃ h : ↥S → ℕ, Nat.card (Fill S) * ∏ c, h c = S.card.factorial := by
  rintro ⟨h, hh⟩
  rw [card25, cardS] at hh
  have : 25 ∣ Nat.factorial 6 := ⟨_, hh.symm⟩
  revert this; decide

theorem sol_aux : type_of% @OMA.S_mo_281537_c2.main := ⟨down, card25, nofac⟩

end OMA.P281

theorem OMA.solution : type_of% @OMA.S_mo_281537_c2.main := OMA.P281.sol_aux
