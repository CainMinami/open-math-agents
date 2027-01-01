import OMAReductions.R_oeis_a400690_R1_H1_R1
import Mathlib

namespace PairSpanF

def chain (P : ℕ → Prop) (a b : ℕ) : Prop :=
  11 ≤ a ∧ b ≤ 199 ∧ 111 < b-a ∧ P a ∧ P b ∧
    ∀ t, a ≤ t → t+8 ≤ b → ∃ x, t < x ∧ x ≤ t+8 ∧ P x

lemma initial (P : ℕ → Prop) (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 14)
    (run : ∀ i : Fin 20, P (6*(r+i.val)-1) ∨ P (6*(r+i.val)+1)) :
    ∃ a b, chain P a b := by
  have pair (i : ℕ) (h : i < 20) :
      ∃ x, 6*(r+i) ≤ x+1 ∧ x ≤ 6*(r+i)+1 ∧ P x := by
    rcases run ⟨i,h⟩ with l|u
    · exact ⟨6*(r+i)-1, by omega, by omega, l⟩
    · exact ⟨6*(r+i)+1, by omega, le_rfl, u⟩
  obtain ⟨a,al,au,pa⟩ := pair 0 (by decide)
  obtain ⟨b,bl,bu,pb⟩ := pair 19 (by decide)
  refine ⟨a,b,by omega,by omega,by omega,pa,pb,?_⟩
  intro t ht hu
  let i := (t+1)/6+1-r
  obtain ⟨x,xl,xu,px⟩ := pair i (by dsimp [i]; omega)
  dsimp [i] at xl xu
  exact ⟨x,by omega,by omega,px⟩

end PairSpanF

open PairSpanF

theorem OMA.solution : OMA.R_oeis_a400690_R1_H1_R1.H1 := by
  classical
  intro P r lo hi run
  obtain ⟨a₀,b₀,c₀⟩ := initial P r lo hi run
  have ex : ∃ n : ℕ, ∃ a b, chain P a b ∧ n = a+(199-b) :=
    ⟨_,a₀,b₀,c₀,rfl⟩
  obtain ⟨a,b,⟨ha,hb,w,pa,pb,mid⟩,eq⟩ := Nat.find_spec ex
  have best (x y : ℕ) (c : chain P x y) : a+(199-b) ≤ x+(199-y) := by
    rw [← eq]
    exact Nat.find_min' ex ⟨x,y,c,rfl⟩
  refine ⟨a,b,ha,hb,w,pa,pb,?_,?_,mid⟩
  · intro x low lt close px
    have c : chain P x b := by
      refine ⟨low,hb,by omega,px,pb,?_⟩
      intro t tl tu
      by_cases h : a ≤ t
      · exact mid t h tu
      exact ⟨a,by omega,by omega,pa⟩
    have := best x b c
    omega
  · intro y lt high close py
    have c : chain P a y := by
      refine ⟨ha,high,by omega,pa,py,?_⟩
      intro t tl tu
      by_cases h : t+8 ≤ b
      · exact mid t tl h
      by_cases tb : t < b
      · exact ⟨b,tb,by omega,pb⟩
      exact ⟨y,by omega,by omega,py⟩
    have := best a y c
    omega