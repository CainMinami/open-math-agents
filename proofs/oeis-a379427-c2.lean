import OMAStatements.S_oeis_a379427_c2
import Mathlib.Init

open OMA.S_oeis_a379427_c2

private theorem exclude {p : Nat} (hp : prime p) (d : Nat)
    (hd : 1 < d) (hl : d < p) : ¬d ∣ p := by
  intro h
  have he := hp.2 d h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a379427_c2.main := by
  intro m hm h
  obtain ⟨ha,hb,hc,hd,_,_,hg,_⟩ := h
  have h₂ := exclude hb 2 (by decide) (by omega)
  have heven : m % 2 = 0 := by omega
  have h₃ := exclude ha 3 (by decide) (by omega)
  have h₄ := exclude hc 3 (by decide) (by omega)
  have hmod3 : m % 3 = 2 := by
    have h : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
    rcases h with h|h|h
    · exact False.elim (h₃ ⟨2*(m/3)+1,by omega⟩)
    · exact False.elim (h₄ ⟨5*(m/3)+4,by omega⟩)
    · exact h
  have h₅ := exclude hb 5 (by decide) (by omega)
  have h₆ := exclude ha 5 (by decide) (by omega)
  have h₇ := exclude hd 5 (by decide) (by omega)
  have h₈ := exclude hg 5 (by decide) (by omega)
  have hmod5 : m % 5 = 4 := by
    have h : m%5 = 0 ∨ m%5 = 1 ∨ m%5 = 2 ∨ m%5 = 3 ∨ m%5 = 4 := by omega
    rcases h with h|h|h|h|h
    · exact False.elim (h₅ ⟨3*(m/5)+1,by omega⟩)
    · exact False.elim (h₆ ⟨2*(m/5)+1,by omega⟩)
    · exact False.elim (h₇ ⟨7*(m/5)+5,by omega⟩)
    · exact False.elim (h₈ ⟨17*(m/5)+14,by omega⟩)
    · exact h
  have hmod : m % 30 = 14 := by omega
  refine ⟨hmod, ?_⟩
  intro hp
  exact exclude hp 3 (by decide) (by omega) (by omega)
