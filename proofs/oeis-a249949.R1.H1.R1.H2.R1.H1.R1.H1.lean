import OMAReductions.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a249949

private def run (n : ℕ) := (kState n).1.length + 1

private lemma snd (n : ℕ) : (kState n).2 = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kState,ih]

private def symb (n : ℕ) : ℕ := if (n+2)%2=0 then 1 else 2

private lemma step (n : ℕ) : (kState (n+1)).1 = (kState n).1 ++
    List.replicate ((kState n).1.getD (n+2) 0) (symb n) := by
  simp [kState,snd,symb]

private lemma words (n : ℕ) :
    n+3 ≤ (kState n).1.length ∧ ∀ a ∈ (kState n).1, a=1 ∨ a=2 := by
  induction n with
  | zero => simp [kState]
  | succ n ih =>
    rw [step]
    constructor
    · have h := ih.2 _ (List.getElem_mem (show n+2 < (kState n).1.length by omega))
      rw [List.length_append,List.length_replicate,List.getD_eq_getElem _ _ (by omega)]
      omega
    · intro a ha
      rcases List.mem_append.mp ha with old|new
      · exact ih.2 _ old
      rw [(List.mem_replicate.mp new).2]
      unfold symb
      split <;> simp

private lemma stable (n m i : ℕ) (le : n ≤ m) (hi : i < (kState n).1.length) :
    (kState m).1.getD i 0 = (kState n).1.getD i 0 := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [step,List.getD_append,ih]
    have h := (words n).2 _ (List.getElem_mem hi)
    rw [← List.getD_eq_getElem _ 0 hi,← ih] at h
    by_contra! bad
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none bad] at h

private lemma write (n : ℕ) : (kState (n+1)).1 =
    (kState n).1 ++ List.replicate (kol (n+3)) (symb n) := by
  have := (words n).1
  rw [step,kol,show n+3-1=n+2 by omega,stable n (n+3) _ (by omega) (by omega)]

private lemma digit (n : ℕ) : kol (n+3) = 1 ∨ kol (n+3) = 2 := by
  have := (words (n+3)).1
  unfold kol
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact (words _).2 _ (List.getElem_mem _)

private lemma rise (n : ℕ) : run (n+1) = run n + kol (n+3) := by
  unfold run
  rw [write,List.length_append,List.length_replicate]
  omega

private lemma inside (n d : ℕ) (l : d < kol (n+3)) :
    kol (run n + d) = symb n := by
  have h := (words n).1
  unfold kol run
  rw [show (kState n).1.length + 1 + d - 1 = (kState n).1.length + d by omega,
    stable (n+1) _ _ (by omega) (by rw [write,List.length_append,List.length_replicate];omega)]
  rw [write,List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_replicate,if_pos l]
  rfl

private lemma par (x : ℕ) (hx : 1 ≤ x) :
    parent (x+1) = parent x + if kol (x+1) = kol x then 0 else 1 := by
  have h : Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  unfold parent
  rw [h,Finset.filter_insert]
  have out : x+1 ∉ (Finset.Icc 1 x).filter (fun j => j = 1 ∨ kol j ≠ kol (j - 1)) := by simp
  simp only [Nat.add_sub_cancel,show x+1 ≠ 1 by omega, false_or]
  split
  · rw [Finset.card_insert_of_notMem out]
  · rw [if_pos (by tauto),Nat.add_zero]

private lemma front (n : ℕ) : kol (run n) = symb n := by
  exact inside n 0 (by have := digit n; omega)

private lemma runAlternates (n : ℕ) : symb n ≠ symb (n+1) := by
  unfold symb
  split <;> split <;> omega

private lemma desc (n : ℕ) :
    parent (run n) = n+3 ∧ kol (run n - 1) = symb (n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have l : 1 ≤ run n := by unfold run; omega
    have alt : symb n = symb (n+1+1) := by unfold symb; split <;> split <;> omega
    have neq := runAlternates n
    have f := front (n+1)
    rw [rise] at f ⊢
    rcases digit n with e|e
    · rw [e] at f ⊢
      rw [par _ l, f, front, if_neg (Ne.symm neq),ih.1,Nat.add_sub_cancel, front,alt]
      exact ⟨rfl,rfl⟩
    · rw [e] at f ⊢
      have s := inside n 1 (by omega)
      change parent (run n+1+1) = _ ∧ kol (run n+1) = _
      rw [par _ (by omega),par _ l,s,front,show kol (run n+1+1)=symb (n+1) from f,
        if_neg (Ne.symm neq),if_pos rfl,ih.1,alt]
      exact ⟨rfl,rfl⟩

theorem OMA.solution : OMA.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro j l odd h
  obtain ⟨n,rfl⟩ : ∃ n, j=n+3 := ⟨j-3,by omega⟩
  change n+3 < run n ∧ parent (run n) = n+3 ∧ IsSingle (run n)
  have sz : n+3 < run n := by unfold run; have := (words n).1; omega
  obtain ⟨t,e⟩ := odd
  have o : symb n = 1 := by unfold symb; rw [if_pos (by omega)]
  have tw : symb (n+1) = 2 := by unfold symb; rw [if_neg (by omega)]
  refine ⟨sz,(desc n).1,by omega,(front n).trans o,(desc n).2.trans tw,?_⟩
  rw [← show run (n+1) = run n+1 by rw [rise,h],front,tw]

