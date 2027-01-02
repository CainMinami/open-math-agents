import OMAStatements.S_mo_203065_c2

open OMA.S_mo_203065_c2
namespace OddLine
open Submodule

variable {A : Type} [Ring A] [Algebra ℂ A]

lemma obstruction (G : Grading A) (x y : G.odd)
    (hne : x.val * y.val ≠ y.val * x.val) : ¬ lifts G := by
  rintro ⟨s, hs, h⟩
  have entry (u v : G.odd) :
      s u * s v * (1 + u.val * v.val) = s (u + v) := by
    simpa [Matrix.mul_apply, R, mul_add, mul_assoc,
      Commute.left_comm (G.commEO _ (hs v).1 _ u.2)] using congr_fun₂ (h u v) 0 0
  have e := entry y x
  rw [add_comm y x, G.commEE _ (hs y).1 _ (hs x).1, ← entry x y] at e
  have hu (z : G.odd) : IsUnit (s z) :=
    let ⟨_, d, _, h⟩ := hs z
    isUnit_iff_exists.2 ⟨d, h⟩
  exact hne (add_left_cancel (((hu x).mul (hu y)).mul_left_cancel e.symm))

lemma projective (G : Grading A) (x y : A) (hx : x ∈ G.odd) (hy : y ∈ G.odd) :
    evenUnit G (1 + x * y) ∧ R x * R y = (1 + x * y) • R (x + y) := by
  have a : x * y * x = 0 := by simp [G.anti x hx y hy, mul_assoc, G.sq x hx]
  have b : x * y * y = 0 := by simp [mul_assoc, G.sq y hy]
  have d := G.oo x hx y hy
  refine ⟨⟨add_mem G.unit_mem d, 1 - x * y, sub_mem G.unit_mem d, ?_⟩, ?_⟩
  · simp [add_mul, mul_sub, sub_mul, mul_add, ← mul_assoc, a]
  · simp [R, add_mul, mul_add, a, b, add_comm]

/- Left multiplication by e₁, e₂ and e₁e₂ in the exterior algebra on two generators,
   in the ordered basis 1, e₁, e₂, e₁e₂. -/
abbrev T := Matrix (Fin 4) (Fin 4) ℂ
def X : T := .single 1 0 1 + .single 3 2 1
def Y : T := .single 2 0 1 - .single 3 1 1
def Z : T := .single 3 0 1

lemma bil (f : T →ₗ[ℂ] T →ₗ[ℂ] T) {S U : Set T} {P : Submodule ℂ T} (h : ∀ s ∈ S, ∀ t ∈ U, f s t ∈ P) :
    ∀ x ∈ span ℂ S, ∀ y ∈ span ℂ U, f x y ∈ P := by
  rwa [← map₂_le, map₂_span_span, span_le, Set.image2_subset_iff]

def exterior : Grading T where
  even := .span ℂ {1, Z}
  odd := .span ℂ {X, Y}
  separate x h k := by
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 h
    obtain ⟨c, d, h⟩ := mem_span_pair.1 k
    have ha := congr_fun₂ h 0 0
    have hb := congr_fun₂ h 3 0
    simp [X, Y, Z] at ha hb
    simp [← ha, ← hb]
  unit_mem := subset_span (.inl rfl)
  ee := bil (.mul ℂ T) (by simp [Z, mem_span_of_mem])
  eo := bil (.mul ℂ T) (by simp [X, Y, Z, mul_add, mul_sub, mem_span_of_mem])
  oo := bil (.mul ℂ T) (by simp [X, Y, Z, mul_add, add_mul, mul_sub, sub_mul, mem_span_of_mem])
  commEE x hx y hy := sub_eq_zero.1 <| bil (.mul ℂ T - .flip (.mul ℂ T)) (P := ⊥) (by simp [Z]) x hx y hy
  commEO x hx y hy := sub_eq_zero.1 <| bil (.mul ℂ T - .flip (.mul ℂ T)) (P := ⊥) (by simp [X, Y, Z, mul_add, add_mul, mul_sub, sub_mul]) x hx y hy
  anti x hx y hy := eq_neg_of_add_eq_zero_left <| bil (.mul ℂ T + .flip (.mul ℂ T)) (P := ⊥) (by simp [X, Y, mul_add, add_mul, mul_sub, sub_mul]) x hx y hy
  sq x hx := by
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hx
    simp [X, Y, mul_add, add_mul, mul_sub, sub_mul]

lemma witness : ¬ lifts exterior := by
  refine obstruction exterior ⟨X, subset_span (.inl rfl)⟩ ⟨Y, subset_span (.inr rfl)⟩ fun h => ?_
  simp [X, Y, mul_add, add_mul, mul_sub, sub_mul] at h
  have e := congr_fun₂ h 3 0
  norm_num at e

end OddLine

theorem OMA.solution : type_of% @OMA.S_mo_203065_c2.main := by
  intro A _ _
  refine ⟨?_, ?_, OddLine.exterior, OddLine.witness⟩
  · intro B _ _ f x
    ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · intro G
    have h0 : R (0 : A) = 1 := Matrix.one_fin_two.symm
    refine ⟨h0, ?_, fun x y => OddLine.projective G _ _ x.2 y.2⟩
    intro x
    have n := neg_mem x.2
    constructor <;> simp [(OddLine.projective G _ _ x.2 n).2, (OddLine.projective G _ _ n x.2).2,
      G.sq _ x.2, h0]
