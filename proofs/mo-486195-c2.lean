import OMAStatements.S_mo_486195_c2
import Mathlib

namespace MO486195B

open OMA.S_mo_486195_c2

/-- The left-zero magma on `ℕ`. -/
def LZ : Type := ℕ
instance : Mul LZ := ⟨fun a _ => a⟩
/-- The right-zero magma on `ℕ`. -/
def RZ : Type := ℕ
instance : Mul RZ := ⟨fun _ b => b⟩

def toLZ : ℕ → LZ := id
def toRZ : ℕ → RZ := id

lemma LZ_law : ∀ a b : LZ, a = a * b := fun _ _ => rfl
lemma RZ_law : ∀ a b : RZ, a * b = b := fun _ _ => rfl

lemma eval_of {M : Type} [Mul M] (v : ℕ → M) (a : ℕ) : eval v (FreeMagma.of a) = v a := rfl

lemma eval_mul {M : Type} [Mul M] (v : ℕ → M) (t u : FreeMagma ℕ) :
    eval v (t * u) = eval v t * eval v u := by
  unfold eval; exact map_mul _ t u

lemma eval_mul' {M : Type} [Mul M] (v : ℕ → M) (t u : FreeMagma ℕ) :
    eval v (FreeMagma.mul t u) = eval v t * eval v u := eval_mul v t u

lemma two_vars {M : Type} [Mul M] (a b : M) :
    ∃ v : ℕ → M, v 0 = a ∧ v 1 = b :=
  ⟨fun i => if i = 0 then a else b, by simp, by simp⟩

lemma left_law {M : Type} [Mul M]
    (h : Sat M (FreeMagma.of 0, FreeMagma.of 0 * FreeMagma.of 1)) (a b : M) : a = a * b := by
  obtain ⟨v, h0, h1⟩ := two_vars a b
  have := h v
  simp only [eval_mul, eval_of, h0, h1] at this
  exact this

lemma right_law {M : Type} [Mul M]
    (h : Sat M (FreeMagma.of 0 * FreeMagma.of 1, FreeMagma.of 1)) (a b : M) : a * b = b := by
  obtain ⟨v, h0, h1⟩ := two_vars a b
  have := h v
  simp only [eval_mul, eval_of, h0, h1] at this
  exact this

lemma eval_left {M : Type} [Mul M] (hM : ∀ a b : M, a = a * b) (v : ℕ → M) :
    ∀ t : FreeMagma ℕ, eval v t = v (leftmost t)
  | .of a => rfl
  | .mul t u => by
      rw [eval_mul', ← hM, eval_left hM v t]; rfl

lemma eval_right {M : Type} [Mul M] (hM : ∀ a b : M, a * b = b) (v : ℕ → M) :
    ∀ t : FreeMagma ℕ, eval v t = v (rightmost t)
  | .of a => rfl
  | .mul t u => by
      rw [eval_mul', hM, eval_right hM v u]; rfl

lemma LZ_sat : Sat LZ (FreeMagma.of 0, FreeMagma.of 0 * FreeMagma.of 1) := by
  intro v; simp only [eval_mul, eval_of]; rfl

lemma RZ_sat : Sat RZ (FreeMagma.of 0 * FreeMagma.of 1, FreeMagma.of 1) := by
  intro v; simp only [eval_mul, eval_of]; rfl

lemma charL (t u : FreeMagma ℕ) :
    Implies {(FreeMagma.of 0, FreeMagma.of 0 * FreeMagma.of 1)} (t, u) ↔
      leftmost t = leftmost u := by
  constructor
  · intro h
    have hs := h LZ (by intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact LZ_sat)
    have : eval toLZ t = eval toLZ u := hs _
    rw [eval_left LZ_law, eval_left LZ_law] at this
    exact this
  · intro h M _ hS v
    have hM := left_law (hS _ (Set.mem_singleton _))
    show eval v t = eval v u
    rw [eval_left hM, eval_left hM, h]

lemma charR (t u : FreeMagma ℕ) :
    Implies {(FreeMagma.of 0 * FreeMagma.of 1, FreeMagma.of 1)} (t, u) ↔
      rightmost t = rightmost u := by
  constructor
  · intro h
    have hs := h RZ (by intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact RZ_sat)
    have : eval toRZ t = eval toRZ u := hs _
    rw [eval_right RZ_law, eval_right RZ_law] at this
    exact this
  · intro h M _ hS v
    have hM := right_law (hS _ (Set.mem_singleton _))
    show eval v t = eval v u
    rw [eval_right hM, eval_right hM, h]

end MO486195B

open OMA.S_mo_486195_c2 MO486195B in
theorem OMA.solution : type_of% @OMA.S_mo_486195_c2.main := by
  intro x y
  refine ⟨?_, ?_, ?_, charL, charR⟩
  · intro M _ hS v
    have hL := left_law (hS _ (by simp [x, y]))
    have hR := right_law (hS _ (by simp [x, y]))
    show v 0 = v 1
    rw [hL (v 0) (v 1), hR]
  · rw [charL]; decide
  · rw [charR]; decide
