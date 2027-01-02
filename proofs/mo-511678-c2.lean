import OMAStatements.S_mo_511678_c2
import Mathlib

namespace Nice511678
open OMA.S_mo_511678_c2

abbrev C := AddCircle (1 : ℚ)

/-- translate the fibre over `y` by `f y` -/
def shear (Y : Type) : Multiplicative (Y → C) →* Equiv.Perm (Y × C) where
  toFun f := Equiv.prodShear (Equiv.refl Y) (fun y => Equiv.addLeft (f.toAdd y))
  map_one' := by ext x <;> simp [Equiv.prodShear]
  map_mul' f g := by ext x <;> simp [Equiv.prodShear, add_assoc]

lemma shear_inj (Y : Type) : Function.Injective (shear Y) := by
  intro f g h
  apply Multiplicative.toAdd.injective
  funext y
  have := congrArg (fun p : Equiv.Perm (Y × C) => (p (y, 0)).2) h
  simpa [shear, Equiv.prodShear] using this

lemma exists_hom (Y : Type) (G : CommGroup Y) :
    ∃ f : Y → Multiplicative (Y → C), Function.Injective f ∧ ∀ x y, f (G.mul x y) = f x * f y := by
  letI := G
  have h : ∀ y : Y, ∃ c : Additive Y →+ C, y ≠ 1 → c (Additive.ofMul y) ≠ 0 := by
    intro y
    by_cases hy : y = 1
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
        (a := Additive.ofMul y) (by simpa using hy)
      exact ⟨c, fun _ => hc⟩
  choose c hc using h
  refine ⟨fun x => Multiplicative.ofAdd (fun y => c y (Additive.ofMul x)), ?_, ?_⟩
  · intro x x' hx
    have hx' := Multiplicative.ofAdd.injective hx
    by_contra hne
    have h1 : x / x' ≠ 1 := fun h => hne (div_eq_one.mp h)
    apply hc _ h1
    have := congrFun hx' (x / x')
    change c (x / x') _ = c (x / x') _ at this
    rw [ofMul_div, map_sub, this, sub_self]
  · intro x x'
    apply Multiplicative.toAdd.injective
    funext y
    change c y (Additive.ofMul (x * x')) = c y (Additive.ofMul x) + c y (Additive.ofMul x')
    rw [ofMul_mul, map_add]

lemma nice_of_infinite (Y : Type) (hY : Infinite Y) : IsNice Y := by
  have hC : Countable C := by
    exact (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ))).countable
  have hcard : Cardinal.mk (Y × C) = Cardinal.mk Y := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk Y)
      ((Cardinal.mk_le_aleph0).trans (Cardinal.aleph0_le_mk Y)) (Cardinal.mk_ne_zero C)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Φ : Multiplicative (Y → C) →* Equiv.Perm Y := (e.permCongrHom.toMonoidHom).comp (shear Y)
  have hΦ : Function.Injective Φ := e.permCongrHom.injective.comp (shear_inj Y)
  choose f hf hm using exists_hom Y
  refine ⟨Φ.range, ?_, fun G x => ⟨Φ (f G x), f G x, rfl⟩, fun G => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · intro x y h
    exact hf G (hΦ (Subtype.ext_iff.mp h))
  · intro x y
    apply Subtype.ext
    change Φ _ = Φ _ * Φ _
    rw [hm, map_mul]

lemma perm4 : ∀ c a : Equiv.Perm (Fin 4), c * c ≠ 1 → a * c = c * a → a * a = 1 →
    a = 1 ∨ a = c * c := by
  intro c
  revert c
  have : ∀ c a : Equiv.Perm (Fin 4), ¬ (c * c ≠ 1 ∧ a * c = c * a ∧ a * a = 1 ∧ a ≠ 1 ∧ a ≠ c * c) := by
    decide +kernel
  intro c a h1 h2 h3
  by_contra h
  push Not at h
  exact this c a ⟨h1, h2, h3, h.1, h.2⟩

lemma not_nice_four : ¬ IsNice (Fin 4) := by
  rintro ⟨H, hH, j, hj⟩
  let e1 : Fin 4 ≃ Multiplicative (ZMod 4) := Multiplicative.ofAdd
  let e2 : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) :=
    (finProdFinEquiv (m := 2) (n := 2)).symm.trans Multiplicative.ofAdd
  let G1 : CommGroup (Fin 4) := e1.commGroup
  let G2 : CommGroup (Fin 4) := e2.commGroup
  obtain ⟨i1, m1⟩ := hj G1
  obtain ⟨i2, m2⟩ := hj G2
  have o1 : j G1 0 = 1 := by
    have := m1 0 0
    rw [show G1.mul 0 0 = 0 by decide] at this
    exact (left_eq_mul.mp this)
  have o2 : j G2 0 = 1 := by
    have := m2 0 0
    rw [show G2.mul 0 0 = 0 by decide] at this
    exact (left_eq_mul.mp this)
  have hc : (j G1 1 : Equiv.Perm (Fin 4)) * j G1 1 ≠ 1 := by
    intro h
    have h' : j G1 1 * j G1 1 = 1 := Subtype.ext h
    rw [← m1, ← o1] at h'
    exact absurd (i1 h') (by decide)
  have key : ∀ x : Fin 4, x ≠ 0 →
      (j G2 x : Equiv.Perm (Fin 4)) = j G1 1 * j G1 1 := by
    intro x hx
    have h2 : j G2 x * j G2 x = 1 := by
      rw [← m2, show G2.mul x x = 0 by revert x; decide, o2]
    rcases perm4 _ _ hc (hH _ (j G2 x).2 _ (j G1 1).2) (congrArg Subtype.val h2) with h | h
    · exact absurd (i2 ((Subtype.ext h : j G2 x = 1).trans o2.symm)) hx
    · exact h
  have := i2 (Subtype.ext ((key 1 (by decide)).trans (key 2 (by decide)).symm))
  exact absurd this (by decide)

end Nice511678

theorem OMA.solution : type_of% @OMA.S_mo_511678_c2.main :=
  ⟨Nice511678.nice_of_infinite, Nice511678.not_nice_four⟩
