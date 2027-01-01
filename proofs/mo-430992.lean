import OMAStatements.S_mo_430992
import Mathlib

/-! New: the Moufang identities are proved in any abelian group with a biadditive product that is left and right alternative (`V`): linearize both laws and
add six instances. Left alternativity is checked on coordinates, right alternativity follows by conjugation, and the third Moufang identity is the
second one for the opposite product. -/

open OMA.S_mo_430992 Quaternion

theorem V {R} [AddCommGroup R] [Mul R] (D : ∀ a b c : R, a * (b + c) = a * b + a * c ∧ (b + c) * a = b * a + c * a) (l : ∀ a b : R, a * a * b = a * (a * b)) (r : ∀ a b : R, a * b * b = a * (b * b)) (x y z : R) : z * x * (y * z) = z * (x * y * z) ∧ z * (x * (z * y)) = z * x * z * y ∧ z * x * z = z * (x * z) := by
  have L a b c := l (a + b) c
  have U a b c := r c (a + b)
  simp only [D, l, r] at L U
  have f (a b : R) : a * b * a = a * (b * a) := by grind
  have X a b c := congrArg (z * ·) (L a b c)
  have X' a b c := congrArg (z * ·) (U a b c)
  simp only [D] at X X'
  have t x y : z * (x * (z * y)) = z * x * z * y := by
    have := U x y (z * z)
    have := X' x y z
    have := L (z * x) z y
    have := U x (z * y) z
    grind
  refine ⟨?_, t x y, f z x⟩
  have := X y x z
  have := X' x z y
  have := U x (y * z) z
  grind

variable (ε : ℝ) (x y z : CD)

theorem J : cdConj (cdMul ε x y) = cdMul ε (cdConj y) (cdConj x) := by
  ext <;> simp [cdMul, cdConj] <;> ring

theorem A : cdMul ε (cdMul ε x x) y = cdMul ε x (cdMul ε x y) := by
  ext <;> simp only [cdMul, re_add, re_mul, re_smul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star, imI_add, imJ_add, imK_add, imI_smul, imJ_smul, imK_smul, smul_eq_mul] <;> ring

theorem C : cdConj (cdConj x) = x := by simp [cdConj]

theorem B : cdMul ε (cdMul ε x y) y = cdMul ε x (cdMul ε y y) := by
  have := congrArg cdConj (A ε (cdConj y) (cdConj x))
  simpa [J, C, eq_comm] using this

theorem Z : cdNorm (-1) x = 0 ↔ x = (0, 0) := by
  simp [cdNorm, hNormSq, Prod.ext_iff, Quaternion.ext_iff]
  constructor
  · intro
    and_intros <;> nlinarith
  simp +contextual

theorem D : cdMul ε x (y + z) = cdMul ε x y + cdMul ε x z ∧ cdMul ε (y + z) x = cdMul ε y x + cdMul ε z x := by
  constructor <;> ext <;> simp [cdMul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_430992.main := by
  have W ε := @V CD _ ⟨cdMul ε⟩ (D ε) (A ε) (B ε)
  refine ⟨fun ε x y ↦ ?_, J, fun ε x y ↦ ⟨A ε x y, B ε x y, (W ε y x x).2.2⟩, fun ε x y z ↦ ⟨(W ε x y z).1, (W ε x y z).2.1, (@V CD _ ⟨fun a b ↦ cdMul ε b a⟩ (fun a b c ↦ (D ε a b c).symm) (fun a b ↦ (B ε b a).symm) (fun a b ↦ (A ε b a).symm) y x z).2.1⟩, ?_, ?_, fun x ↦ ⟨?_, Z x⟩, ?_, ?_, ?_⟩
  · simp [cdNorm, cdMul, hNormSq]
    ring
  · intro ε x
    ext <;> simp [cdMul, cdAdd, cdSub, cdSmul, cdTrace, cdNorm, cdOne, hNormSq, re_one, imI_one, imJ_one, imK_one] <;> ring
  · simp [cdMul, Prod.ext_iff, Quaternion.ext_iff]
    norm_num [e1, e2, e4]
  · simp only [cdNorm, hNormSq]
    nlinarith
  · intro x h
    have h : cdNorm (-1) x ≠ 0 := mt (Z x).1 h
    constructor <;> ext <;> simp [cdMul, cdSmul, cdConj, cdOne, re_one, imI_one, imJ_one, imK_one] <;> field_simp <;> simp [cdNorm, hNormSq] <;> ring
  · simp [cdMul, cdNorm, cdSmul, hNormSq, cdOne, Prod.ext_iff, Quaternion.ext_iff]
    norm_num
  · simp [Quaternion.finrank_eq_four]
