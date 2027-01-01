import OMAReductions.R_oeis_a243700_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a243700 Finset

theorem OMA.solution : OMA.R_oeis_a243700_R1_H3_R1_H1_R1.H2 := by
  intro ext a ha n hn free x hx hxn new good
  obtain ⟨⟨h0,h1,pos,inj,dv⟩,lex⟩ := ha
  let c (i : ℕ) := if i = n then x else a i
  have pre (i : ℕ) (h : i < n) : c i = a i := if_neg h.ne
  have endc : c n = x := if_pos rfl
  have cp (i : ℕ) (hi : i ∈ Icc 1 n) : 1 ≤ c i := by
    obtain ⟨h,l⟩ := mem_Icc.mp hi
    rcases l.eq_or_lt with rfl|t
    · rwa [endc]
    · rw [pre _ t]
      exact pos i h
  have ci : Set.InjOn c ↑(Icc 1 n) := by
    intro i hi j hj e
    obtain ⟨ip,il⟩ := mem_Icc.mp hi
    obtain ⟨jp,jl⟩ := mem_Icc.mp hj
    rcases il.eq_or_lt with h|h <;> rcases jl.eq_or_lt with g|g
    · exact h.trans g.symm
    · rw [h,endc,pre _ g] at e
      exact (new _ (mem_Ico.mpr ⟨jp,g⟩) e.symm).elim
    · rw [pre _ h,g,endc] at e
      exact (new _ (mem_Ico.mpr ⟨ip,h⟩) e).elim
    · rw [pre _ h,pre _ g] at e
      exact inj _ _ ip jp e
  have cd (i : ℕ) (hi : i ∈ Icc 1 n) (hle : c i ≤ n) :
      c i ∣ ∑ j ∈ Icc 1 (c i), c j := by
    obtain ⟨ip,il⟩ := mem_Icc.mp hi
    have hlt : c i < n := by
      refine lt_of_le_of_ne hle ?_
      rcases il.eq_or_lt with h|h
      · rwa [h,endc]
      · rw [pre _ h]
        exact free _ (mem_Ico.mpr ⟨ip,h⟩)
    rw [sum_congr (s₂ := Icc 1 (c i)) (g := a) rfl
      (fun j hj => pre j (lt_of_le_of_lt (mem_Icc.mp hj).2 hlt))]
    rcases il.eq_or_lt with h|h
    · rw [h,endc] at hlt ⊢
      exact good hlt
    · rw [pre _ h]
      exact dv i ip
  obtain ⟨b,hb,hbc⟩ := ext c n (by omega) ((pre 0 (by omega)).trans h0)
    ((pre 1 (by omega)).trans h1) cp ci cd
  have last := (hbc n le_rfl).trans endc
  rcases lex b hb with h|⟨m,hp,he,hl⟩
  · rw [h,last]
  rcases lt_trichotomy m n with h|rfl|h
  · rw [hbc _ h.le, pre _ h] at hl
    exact (lt_irrefl _ hl).elim
  · exact hl.le.trans last.le
  · exact le_of_eq ((he _ (by omega) h).trans last)

