import OMAStatements.S_mo_260014_c2
import Mathlib.Init

open OMA.S_mo_260014_c2

theorem OMA.solution : type_of% @OMA.S_mo_260014_c2.main := by
  intro X Y Z _ f g
  constructor
  · intro s
    refine ⟨fun x z => if h : f x = g z then s x z h else false, ?_⟩
    intro x z h
    simp [h]
  intro ys cover r
  constructor
  · intro hr
    apply hr (fun a => ∀ x z, f x = g z → a x z = false)
    · exact fun _ _ _ => rfl
    · intro y x z h
      simp [discrepancy, h]
    · intro a b ha hb x z h
      simp [ha x z h, hb x z h]
    · intro a b ha x z h
      simp [ha x z h]
  · intro hr I hzero hgen hadd hmul
    have hs : ∀ x z, f x ∉ ys → r x z = false := by
      intro x z h
      exact False.elim (h (cover (f x)))
    clear cover
    induction ys generalizing r with
    | nil =>
      have he : r = fun _ _ => false := by
        funext x z
        exact hs x z (by simp)
      rw [he]
      exact hzero
    | cons y ys ih =>
      let a := fun x z => if f x = y then r x z else false
      let b := fun x z => if f x = y then false else r x z
      have ha : I a := by
        have he : (fun x z => discrepancy f g y x z && a x z) = a := by
          funext x z
          by_cases h : f x = y
          · by_cases h' : g z = y
            · simp [a, hr x z (h.trans h'.symm)]
            · simp [a, discrepancy, h, h']
          · simp [a, h]
        rw [← he]
        exact hmul _ _ (hgen y)
      have hb : I b := by
        apply ih
        · intro x z h
          simp [b, hr x z h]
        · intro x z h
          by_cases he : f x = y
          · simp [b, he]
          · simp [b, he, hs x z (by simp [he, h])]
      have he : r = fun x z => Bool.xor (a x z) (b x z) := by
        funext x z
        by_cases h : f x = y <;> simp [a, b, h]
      rw [he]
      exact hadd _ _ ha hb
