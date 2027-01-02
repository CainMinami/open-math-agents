import OMAStatements.S_mo_444089_c2
import Mathlib

namespace P444089

variable {K : Type} [Field K]

theorem two_ne (h : ringChar K ≠ 2) : (2 : K) ≠ 0 := Ring.two_ne_zero h

/-- one equation `y² - y₀² = a` in the coordinates `u = y - y₀` -/
theorem one (h2 : (2 : K) ≠ 0) (a y₀ y : K) (ha : a ≠ 0) :
    y ^ 2 - y₀ ^ 2 = a ↔ y - y₀ ≠ 0 ∧ y₀ = (a / (y - y₀) - (y - y₀)) / 2 ∧
      y = (a / (y - y₀) + (y - y₀)) / 2 := by
  constructor
  · intro h
    have hu : y - y₀ ≠ 0 := by
      intro h0
      apply ha
      rw [← h]
      have : y = y₀ := sub_eq_zero.1 h0
      rw [this, sub_self]
    have hq : a / (y - y₀) = y + y₀ := by
      rw [div_eq_iff hu, ← h]; ring
    refine ⟨hu, ?_, ?_⟩ <;> rw [hq] <;> field_simp <;> ring
  · rintro ⟨hu, h1, h3⟩
    have e : y + y₀ = a / (y - y₀) := by
      have := congrArg₂ (· + ·) h1 h3
      have h4 : (a / (y - y₀) - (y - y₀)) / 2 + (a / (y - y₀) + (y - y₀)) / 2 = a / (y - y₀) := by
        field_simp; ring
      rw [h4] at this
      linear_combination this
    have : y ^ 2 - y₀ ^ 2 = (y - y₀) * (y + y₀) := by ring
    rw [this, e, mul_div_cancel₀ _ hu]

end P444089

open P444089 in
theorem OMA.solution : type_of% @OMA.S_mo_444089_c2.main := by
  intro K _ _ hK
  have h2 := two_ne hK
  refine ⟨fun n a ha y₀ y => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · constructor
    · intro h
      refine ⟨fun i => y i - y₀, fun i => ((one h2 _ _ _ (ha i)).1 (h i)).1, fun i k => ?_,
        fun i => ((one h2 _ _ _ (ha i)).1 (h i)).2⟩
      have hi := ((one h2 _ _ _ (ha i)).1 (h i)).2.1
      have hk := ((one h2 _ _ _ (ha k)).1 (h k)).2.1
      have := hi.symm.trans hk
      field_simp at this ⊢
      linear_combination this
    · rintro ⟨u, hu, -, hy⟩ i
      obtain ⟨h1, h3⟩ := hy i
      have hui : y i - y₀ = u i := by
        have := hu i
        rw [h1, h3]; field_simp; ring
      refine (one h2 _ _ _ (ha i)).2 ⟨by rw [hui]; exact hu i, ?_, ?_⟩ <;> rw [hui]
      exacts [h1, h3]
  · field_simp; ring
  · classical
    let e : {p : K × K // p.2 ^ 2 - p.1 ^ 2 = a} ≃ Kˣ :=
      { toFun := fun p => Units.mk0 (p.1.2 - p.1.1) ((one h2 _ _ _ ha).1 p.2).1
        invFun := fun u => ⟨((a / u - u) / 2, (a / u + u) / 2), by
          refine (one h2 _ _ _ ha).2 ?_
          have : (a / (u : K) + u) / 2 - (a / u - u) / 2 = u := by field_simp; ring
          rw [this]
          exact ⟨u.ne_zero, rfl, rfl⟩⟩
        left_inv := fun p => by
          obtain ⟨-, h1, h3⟩ := (one h2 _ _ _ ha).1 p.2
          apply Subtype.ext
          simp only [Units.val_mk0]
          exact Prod.ext h1.symm h3.symm
        right_inv := fun u => by
          ext
          simp only [Units.val_mk0]
          field_simp; ring }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units]
