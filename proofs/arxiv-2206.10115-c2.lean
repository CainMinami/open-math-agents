import OMAStatements.S_arxiv_2206_10115_c2
import Mathlib

namespace ArxivBNSatomic

variable {R : Type} [Ring R] [IsDomain R]

theorem unit_of_right_inv {y r : R} (h : y * r = 1) : IsUnit y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : r * y = 1 := by
    apply mul_left_cancel₀ hy
    rw [← mul_assoc, h, one_mul, mul_one]
  exact ⟨⟨y, r, h, h2⟩, rfl⟩

theorem unit_of_left_inv {y r : R} (h : r * y = 1) : IsUnit y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : y * r = 1 := by
    apply mul_right_cancel₀ hy
    rw [mul_assoc, h, one_mul, mul_one]
  exact ⟨⟨y, r, h2, h⟩, rfl⟩

theorem mem_span_op {b x : R} : x ∈ Submodule.span Rᵐᵒᵖ {b} ↔ ∃ r : R, x = b * r := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.unop, by rw [← MulOpposite.op_unop r, op_smul_eq_mul, MulOpposite.unop_op]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨MulOpposite.op r, op_smul_eq_mul _ _⟩

theorem exists_atom_left (hR : IsNoetherian Rᵐᵒᵖ R) {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ b d : R, Irreducible b ∧ a = b * d := by
  let S : Set (Submodule Rᵐᵒᵖ R) :=
    {I | ∃ c d : R, ¬ IsUnit c ∧ a = c * d ∧ I = Submodule.span Rᵐᵒᵖ {c}}
  have hne : S.Nonempty := ⟨_, a, 1, hu, (mul_one a).symm, rfl⟩
  obtain ⟨M, ⟨b, d, hb, had, rfl⟩, hmax⟩ := (set_has_maximal_iff_noetherian).2 hR S hne
  refine ⟨b, d, ?_, had⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha (by simp [had])
  refine ⟨hb, ?_⟩
  intro x y hxy
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hxS : Submodule.span Rᵐᵒᵖ {x} ∈ S := ⟨x, y * d, hx, by rw [had, hxy, mul_assoc], rfl⟩
  have hle : Submodule.span Rᵐᵒᵖ {b} ≤ Submodule.span Rᵐᵒᵖ {x} := by
    rw [Submodule.span_singleton_le_iff_mem, mem_span_op]
    exact ⟨y, hxy⟩
  have heq : Submodule.span Rᵐᵒᵖ {b} = Submodule.span Rᵐᵒᵖ {x} := by
    by_contra hne'
    exact hmax _ hxS (lt_of_le_of_ne hle hne')
  have hxmem : x ∈ Submodule.span Rᵐᵒᵖ {b} := by
    rw [heq]
    exact Submodule.mem_span_singleton_self x
  obtain ⟨r, hr⟩ := mem_span_op.1 hxmem
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hb0 (by simp [hxy])
  have : y * r = 1 := by
    apply mul_left_cancel₀ hx0
    rw [mul_one, ← mul_assoc, ← hxy, ← hr]
  exact hy (unit_of_right_inv this)

end ArxivBNSatomic

open ArxivBNSatomic in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10115_c2.main := by
  intro R _ _ hL hR
  have hwf : WellFoundedGT (Submodule R R) := isNoetherian_iff'.1 hL
  suffices H : ∀ I : Submodule R R, ∀ a : R, I = Submodule.span R {a} → a ≠ 0 → ¬ IsUnit a →
      ∃ xs : List R, xs ≠ [] ∧ (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a by
    intro a ha hu
    exact H _ a rfl ha hu
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  intro a hI ha hu
  obtain ⟨b, d, hb, rfl⟩ := exists_atom_left hR ha hu
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  by_cases hdu : IsUnit d
  · refine ⟨[b * d], by simp, ?_, by simp⟩
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact (irreducible_mul_isUnit hdu).2 hb
  · have hlt : I < Submodule.span R {d} := by
      rw [hI]
      refine lt_of_le_of_ne ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨b, rfl⟩
      · intro heq
        have hdm : d ∈ Submodule.span R {b * d} := by
          rw [heq]
          exact Submodule.mem_span_singleton_self d
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hdm
        rw [smul_eq_mul] at hr
        have : r * b = 1 := by
          apply mul_right_cancel₀ hd0
          rw [one_mul, mul_assoc, hr]
        exact hb.not_isUnit (unit_of_left_inv this)
    obtain ⟨xs, hxs, hirr, hprod⟩ := ih _ hlt d rfl hd0 hdu
    refine ⟨b :: xs, by simp, ?_, by simp [hprod]⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb
    · exact hirr x hx
