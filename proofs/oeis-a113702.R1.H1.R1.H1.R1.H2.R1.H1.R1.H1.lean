import OMAReductions.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a113702

private lemma triStep113 (n : ℕ) : n*(n+1)/2 < (n+1)*(n+2)/2 := by
  rw [show (n+1)*(n+2)=n*(n+1)+2*(n+1) by ring]
  omega

private lemma bound113 (n : ℕ) : ∀ d ∈ termsList n, d ≤ n*(n+1)/2 := by
  induction n with
  | zero => simp [termsList]
  | succ n ih =>
    intro d hd
    rw [termsList,List.mem_append,List.mem_singleton] at hd
    rcases hd with h|rfl
    · exact (ih d h).trans (triStep113 n).le
    · exact Nat.sInf_le ⟨dvd_refl _,fun h => (triStep113 n).not_ge (ih _ h)⟩

private lemma extend113 (n : ℕ) :
    termsList (n+1) = termsList n ++ [A111273 (n+1)] := by
  have len (k : ℕ) : (termsList k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [termsList,ih]
  have step : A111273 (n+1) =
      sInf {d : ℕ | d ∣ (n+1)*(n+2)/2 ∧ d ∉ termsList n} := by
    simp [A111273,termsList,List.getD,len]
  rw [step,termsList]

private lemma mem113 (n d : ℕ) :
    d ∈ termsList n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ A111273 i = d := by
  induction n with
  | zero => simp [termsList]
  | succ n ih =>
    rw [extend113,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,h,l,e⟩|e)
      · exact ⟨i,h,by omega,e⟩
      · exact ⟨n+1,by omega,le_rfl,e.symm⟩
    · rintro ⟨i,h,l,e⟩
      rcases l.eq_or_lt with rfl|b
      · exact Or.inr e.symm
      · exact Or.inl ⟨i,h,by omega,e⟩

theorem OMA.solution : OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  have least (n : ℕ) : IsLeast {d : ℕ | d ∣ (n+1)*(n+2)/2 ∧ d ∉ termsList n}
      (A111273 (n+1)) := by
    have eq := extend113 n
    rw [termsList] at eq
    have e := List.append_cancel_left eq
    simp only [List.cons.injEq,and_true] at e
    rw [← e]
    exact ⟨Nat.sInf_mem ⟨_,dvd_refl _,fun h => (triStep113 n).not_ge (bound113 n _ h)⟩,
      fun _ hd => Nat.sInf_le hd⟩
  have pos (n) : 0 < A111273 (n+1) :=
    Nat.pos_of_dvd_of_pos (least n).1.1 (lt_of_le_of_lt (Nat.zero_le _) (triStep113 n))
  have uniq (i j : ℕ) (l : i<j) : A111273 i ≠ A111273 j := by
    cases j with
    | zero => omega
    | succ j =>
      intro e
      rcases Nat.eq_zero_or_pos i with rfl|hp
      · exact (pos j).ne e
      · exact (least j).1.2 ((mem113 _ _).mpr ⟨i,hp,by omega,e⟩)
  refine ⟨fun {i j} e => le_antisymm (le_of_not_gt fun h => uniq j i h e.symm)
    (le_of_not_gt fun h => uniq i j h e),rfl,?_⟩
  rintro (_|n) hn
  · omega
  refine ⟨pos n,(least n).1.1,?_⟩
  intro d dv l
  have hd : d ∈ termsList n := by
    by_contra h
    exact l.not_ge ((least n).2 ⟨dv,h⟩)
  obtain ⟨j,_,hj,e⟩ := (mem113 n d).mp hd
  exact ⟨j,by omega,e⟩

