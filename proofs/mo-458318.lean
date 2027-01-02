import OMAStatements.S_mo_458318
import Mathlib

open OMA.S_mo_458318 QuadExt in
theorem OMA.solution : type_of% @OMA.S_mo_458318.main := by
  suffices C : _ from ⟨C, ?_, ?_, ?_⟩
  · intros
    norm_num [mul, conj, one, negOne, QuadExt.norm]
  · intro K E _ _ D χ h
    have aux y : χ (D.tau y) = χ y ↔ χ (D.iota (D.norm y)) = true := by
      simp [D.iota_norm, h.2, c2Mul]
      exact eq_comm
    have kn y : D.chiEK (D.norm y) = true := (D.chiEK_ker _).2 ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := D.chiEK_nontriv
    refine ⟨fun hr => ⟨⟨_, (hr z).trans hz⟩, fun y => (aux y).2 ((hr _).trans (kn y))⟩,
      fun hi => or_iff_not_imp_left.2 fun hn x => ?_,
      fun hr y => (aux y).2 (hr.elim (· _) fun hr => (hr _).trans (kn y))⟩
    have hk x (hx : D.chiEK x = true) : χ (D.iota x) = true := by
      obtain ⟨y, rfl⟩ := (D.chiEK_ker x).1 hx
      exact (aux y).1 (hi y)
    obtain ⟨w, hw⟩ := not_forall.1 hn
    cases hx : D.chiEK x
    · have := hk (x * w) (by rw [D.chiEK_char.2, hx, eq_false_of_ne_true (mt (hk w) hw)]; rfl)
      rw [D.iota_mul, h.2] at this
      simpa [c2Mul, hw] using this
    · exact hk x hx
  · intro K E _ _ D d H α
    have hr : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : K, D.norm α = d * (c * c) := by
      have h x : H.symE (D.iota x) α = D.chiEK x ↔ H.symK x (D.norm α * d) = true := by
        simp [(H.symK_right x).2, H.proj_formula, H.chiEK_eq_symK, c2Mul]
      simp only [h, H.symK_nondeg]
      rw [(mul_left_surjective d).exists]
      exact exists_congr fun c => by simp [mul_comm, mul_left_comm]
    have ht : (∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : K, D.norm α = c * c := by
      simp only [H.proj_formula, H.symK_nondeg]
    exact ⟨hr, ht, by rw [(C _ _ D _ (H.symE_left α)).2, hr, ht]⟩
  · intro K _ d t hd ⟨a, b⟩ hα
    unfold QuadExt.norm
    have hn : a * a - d * (b * b) ≠ 0 := fun h => by
      have := hd (a / b)
      grind [zero, mul_self_eq_zero]
    constructor <;> constructor
    · rintro ⟨⟨x, y⟩, -, h, hs⟩
      simp only [conj, mul, negOne, mk.injEq] at h hs
      have g : a * x + d * (b * y) = 0 := by
        apply mul_left_cancel₀ t
        grind
      exact ⟨a * y + b * x, by grind⟩
    · rintro ⟨c, hc, he⟩
      refine ⟨⟨-b / c, a / c / d⟩, ?_⟩
      simp only [ne_eq, conj, mul, negOne, zero, mk.injEq]
      have := hd 0
      grind
    · rintro ⟨⟨x, y⟩, -, h, hs⟩
      simp only [conj, mul, one, mk.injEq] at h hs
      have g : a * y + b * x = 0 := by
        apply mul_left_cancel₀ t
        grind
      exact ⟨a * x + d * (b * y), by grind⟩
    · rintro ⟨c, hc, he⟩
      refine ⟨⟨a / c, -b / c⟩, ?_⟩
      simp only [ne_eq, conj, mul, one, zero, mk.injEq]
      grind
