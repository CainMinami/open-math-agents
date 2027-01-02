import OMAReductions.R_oeis_a141833_R1_H2_R2
import Mathlib

/-! Move the last step of the first continuant column across the dot product. -/

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R2.H3 := by
  intro P seed step R c hc hc' s t hs ht
  have ht' : P t.1 t.2 := by
    induction ht with
    | refl => exact seed c hc hc'
    | tail _ h ih =>
      obtain ⟨q,h1,h5,rfl⟩ := h
      exact step _ _ q ih h1 h5
  suffices aux : ∀ u v, P u v → ∃ z, P (s.1*u+s.2*v) z from aux _ _ ht'
  induction hs with
  | refl =>
    intro u v h
    exact ⟨v,by simpa using h⟩
  | @tail b d h e ih =>
    obtain ⟨q,h1,h5,rfl⟩ := e
    intro u v h
    obtain ⟨z,hz⟩ := ih _ _ (step u v q h h1 h5)
    refine ⟨z,?_⟩
    change P ((q*b.1+b.2)*u+b.1*v) z
    rw [show (q*b.1+b.2)*u+b.1*v = b.1*(q*u+v)+b.2*u by ring]
    exact hz
