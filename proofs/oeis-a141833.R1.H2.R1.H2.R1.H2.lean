import OMAReductions.R_oeis_a141833_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a141833
namespace Folding
def step (a : ℕ) (v : ℕ × ℕ) := (a*v.1+v.2,v.1)

def ev (l : List ℕ) := l.foldr step (1,0)

def good (n : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ w : List ℕ, 2 ≤ a ∧ a ≤ 4 ∧ 2 ≤ b ∧ b ≤ 4 ∧
    (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧ (ev (a::(w++[b]))).1 = n

lemma split (l r : List ℕ) :
    (ev (l++r)).1 = (ev l.reverse).1 * (ev r).1 + (ev l.reverse).2 * (ev r).2 := by
  have dot (w : List ℕ) (u v : ℕ × ℕ) :
      u.1*(w.foldr step v).1 + u.2*(w.foldr step v).2 =
      (w.reverse.foldr step u).1*v.1 + (w.reverse.foldr step u).2*v.2 := by
    induction w generalizing u with
    | nil => rfl
    | cons a w ih =>
      simp only [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil]
      rw [←ih]
      unfold step
      ring
  simpa only [ev,List.foldr_append,one_mul,zero_mul,add_zero] using dot l (1,0) (ev r)

lemma foldOne (l : List ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (ev (l ++ [k+1,k-1] ++ l.reverse)).1 = (ev (l ++ [k])).1^2 := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  rw [List.append_assoc,split l,split l [k],hc]
  simp only [ev,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,step,
    Nat.add_sub_cancel_left]
  ring

lemma foldMany (l : List ℕ) (k b : ℕ) (hk : 2 ≤ k) (hb : 2 ≤ b) :
    (ev (l ++ [k,b-1,1,k-1] ++ l.reverse)).1 = b*(ev (l ++ [k])).1^2 := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  rw [List.append_assoc,split l,split l [k],hc,hd]
  simp only [ev,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,step,
    Nat.add_sub_cancel_left]
  ring

lemma close (n b : ℕ) (h : good n) (hb : 1 ≤ b) (hu : b ≤ 6) : good (b*n^2) := by
  obtain ⟨a,k,w,ha,ha',hk,hk',hw,rfl⟩ := h
  let l := a::w
  have glue (u : List ℕ) (hg : ∀ d ∈ u, 1 ≤ d ∧ d ≤ 5) :
      good (ev (l++u++l.reverse)).1 := by
    refine ⟨a,a,w++u++w.reverse,ha,ha',ha,ha',?_,?_⟩
    · intro d hd
      simp only [List.mem_append,List.mem_reverse] at hd
      rcases hd with (h|h)|h
      · exact hw d h
      · exact hg d h
      · exact hw d h
    · simp [l,List.append_assoc]
  change good (b*(ev (l++[k])).1^2)
  by_cases he : b = 1
  · rw [he,one_mul,← foldOne l k hk]
    apply glue
    intro d hd
    simp at hd
    omega
  · rw [← foldMany l k b hk (by omega)]
    apply glue
    intro d hd
    simp at hd
    omega

end Folding

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R1_H2_R1.H2 := by
  exact Folding.close

