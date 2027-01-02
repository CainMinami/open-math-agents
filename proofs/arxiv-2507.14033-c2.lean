import OMAStatements.S_arxiv_2507_14033_c2
import Mathlib

namespace Y1_2507_14033
open OMA.S_arxiv_2507_14033_c2

lemma step_of {j k m : ℤ} (h : j.natAbs < k.natAbs) (hm : k = 2 * m - 1 - j) : Step j k := by
  refine ⟨h, m, ?_⟩
  unfold alcove
  rw [Set.image_const_sub_Icc, hm]
  push_cast
  congr 1 <;> ring

lemma bru (j k : ℤ) : Bruhat j k ↔ j = k ∨ j.natAbs < k.natAbs := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      rcases ih with rfl | ih
      · exact Or.inr h.1
      · exact Or.inr (ih.trans h.1)
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (j + k)
      · -- same parity: pass through an alcove of length `|j| + 1`
        have h1 : Step j (j.natAbs + 1) := by
          rcases le_total 0 j with hj | hj
          · exact step_of (m := j + 1) (by omega) (by omega)
          · exact step_of (m := 1) (by omega) (by omega)
        have h2 : Step (j.natAbs + 1) k := by
          obtain ⟨r, hr⟩ : ∃ r : ℤ, k = 2 * r - 1 - (j.natAbs + 1) := by
            rcases le_total 0 j with hj | hj
            · exact ⟨m + 1, by omega⟩
            · exact ⟨m - j + 1, by omega⟩
          exact step_of (by omega) hr
        exact (Relation.ReflTransGen.single h1).tail h2
      · exact Relation.ReflTransGen.single (step_of (m := m + 1) h (by omega))

lemma chain {x y x' y' : ℤ} (hxy : Bruhat x y) (e : Interval x y ≃ Interval x' y') (he : IsIso e) :
    (y.natAbs : ℤ) - x.natAbs ≤ (y'.natAbs : ℤ) - x'.natAbs := by
  have key : ∀ i : ℕ, ∀ z : Interval x y, z.1.natAbs = x.natAbs + i → x'.natAbs + i ≤ (e z).1.natAbs := by
    intro i
    induction i with
    | zero =>
      intro z _
      have := (bru _ _).1 (e z).2.1
      rcases this with h | h
      · rw [← h]; simp
      · omega
    | succ i ih =>
      intro z hz
      obtain ⟨w, hw1, hw2⟩ : ∃ w : ℤ, w.natAbs = x.natAbs + i ∧ Bruhat x w := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact ⟨x, by omega, Relation.ReflTransGen.refl⟩
        · exact ⟨x.natAbs + i, by omega, (bru _ _).2 (Or.inr (by omega))⟩
      have hwz : Bruhat w z.1 := (bru _ _).2 (Or.inr (by omega))
      let w' : Interval x y := ⟨w, hw2, hwz.trans z.2.2⟩
      have h1 := ih w' hw1
      have h2 := (bru _ _).1 ((he w' z).1 hwz)
      rcases h2 with h2 | h2
      · have h3 : w' = z := e.injective (Subtype.ext h2)
        have h4 : w = z.1 := congrArg Subtype.val h3
        omega
      · omega
  have hl : x.natAbs ≤ y.natAbs := by
    rcases (bru _ _).1 hxy with h | h
    · rw [h]
    · exact h.le
  have h1 := key (y.natAbs - x.natAbs) ⟨y, hxy, Relation.ReflTransGen.refl⟩ (by simp only; omega)
  have h2 : (e ⟨y, hxy, Relation.ReflTransGen.refl⟩).1.natAbs ≤ y'.natAbs := by
    rcases (bru _ _).1 (e ⟨y, hxy, Relation.ReflTransGen.refl⟩).2.2 with h | h
    · rw [h]
    · exact h.le
  omega

lemma symmIso {x y x' y' : ℤ} {e : Interval x y ≃ Interval x' y'} (he : IsIso e) : IsIso e.symm := by
  intro a b
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

/-- the piecewise translation -/
def phi (x y x' y' : ℤ) (z : ℤ) : ℤ :=
  if z = x then x' else if z = y then y' else
    if 0 ≤ z then z + ((x'.natAbs : ℤ) - x.natAbs) else z - ((x'.natAbs : ℤ) - x.natAbs)

lemma phi_mem {x y x' y' : ℤ} (hxy : Bruhat x y) (hxy' : Bruhat x' y')
    (h : (y.natAbs : ℤ) - x.natAbs = (y'.natAbs : ℤ) - x'.natAbs) {z : ℤ} (hz : Bruhat x z ∧ Bruhat z y) :
    (Bruhat x' (phi x y x' y' z) ∧ Bruhat (phi x y x' y' z) y') ∧
      ((phi x y x' y' z).natAbs : ℤ) = z.natAbs + ((x'.natAbs : ℤ) - x.natAbs) ∧
      phi x' y' x y (phi x y x' y' z) = z := by
  simp only [bru] at *
  unfold phi
  split_ifs <;> omega

lemma build {x y x' y' : ℤ} (hxy : Bruhat x y) (hxy' : Bruhat x' y')
    (h : (y.natAbs : ℤ) - x.natAbs = (y'.natAbs : ℤ) - x'.natAbs) :
    ∃ e : Interval x y ≃ Interval x' y', IsIso e ∧ ∀ z : Interval x y, (e z).1 = phi x y x' y' z.1 := by
  let e : Interval x y ≃ Interval x' y' :=
    { toFun := fun z => ⟨phi x y x' y' z.1, (phi_mem hxy hxy' h z.2).1⟩
      invFun := fun z => ⟨phi x' y' x y z.1, (phi_mem hxy' hxy h.symm z.2).1⟩
      left_inv := fun z => Subtype.ext (phi_mem hxy hxy' h z.2).2.2
      right_inv := fun z => Subtype.ext (phi_mem hxy' hxy h.symm z.2).2.2 }
  refine ⟨e, fun a b => ?_, fun z => rfl⟩
  have ha := (phi_mem hxy hxy' h a.2).2.1
  have hb := (phi_mem hxy hxy' h b.2).2.1
  rw [bru, bru]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ?_
  · rw [Subtype.ext (a1 := a) (a2 := b) h]
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · change _ ↔ (phi x y x' y' a.1).natAbs < (phi x y x' y' b.1).natAbs
    omega

end Y1_2507_14033

open OMA.S_arxiv_2507_14033_c2 Y1_2507_14033 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033_c2.main := by
  refine ⟨bru, fun x y x' y' hxy hxy' => ?_⟩
  have fwd : (∃ e : Interval x y ≃ Interval x' y', IsIso e) →
      (y.natAbs : ℤ) - x.natAbs = (y'.natAbs : ℤ) - x'.natAbs := by
    rintro ⟨e, he⟩
    exact le_antisymm (chain hxy e he) (chain hxy' e.symm (symmIso he))
  refine ⟨⟨fwd, fun h => ?_⟩, fun h => build hxy hxy' (fwd h), fun h hx hy hx' hy' => ?_⟩
  · obtain ⟨e, he, -⟩ := build hxy hxy' h
    exact ⟨e, he⟩
  · have h1 := fwd h
    refine ⟨by omega, ?_⟩
    obtain ⟨e, he, hf⟩ := build hxy hxy' h1
    refine ⟨e, he, fun z => ?_⟩
    rw [hf]
    unfold phi
    split_ifs <;> omega
