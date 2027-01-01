import OMAReductions.R_oeis_a141833_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a141833
namespace Zarem

def step (a : ℕ) (v : ℕ × ℕ) := (a*v.1+v.2,v.1)

def ev (l : List ℕ) := l.foldr step (1,0)

def good (n : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ w : List ℕ, 2 ≤ a ∧ a ≤ 4 ∧ 2 ≤ b ∧ b ≤ 4 ∧
    (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧ (ev (a::(w++[b]))).1 = n

lemma realize (w : List ℕ) (b : ℕ) (hb : 2 ≤ b) (hh : b ≤ 5) (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) :
    let v := ev (w++[b])
    0 < v.2 ∧ v.2 < v.1 ∧ v.2.Coprime v.1 ∧
      ∀ f : ℕ, v.2 ≤ f → (quotsAux f v.1 v.2).foldr max 0 ≤ 5 := by
  induction w with
  | nil =>
    simp only [List.nil_append,ev,List.foldr_cons,List.foldr_nil,step,mul_one,add_zero]
    refine ⟨by decide,hb,Nat.coprime_one_left _,?_⟩
    rintro (_|f) h
    · omega
    rw [quotsAux,if_neg one_ne_zero,Nat.mod_one,Nat.div_one]
    cases f <;> simp [quotsAux,hh]
  | cons a w ih =>
    let v := ev (w++[b])
    obtain ⟨hp,hl,hc,hf⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem a hd))
    obtain ⟨ha,ha'⟩ := hw a List.mem_cons_self
    change 0 < v.2 at hp
    change v.2 < v.1 at hl
    change v.2.Coprime v.1 at hc
    change 0 < v.1 ∧ v.1 < a*v.1+v.2 ∧ v.1.Coprime (a*v.1+v.2) ∧
      ∀ f : ℕ, v.1 ≤ f → (quotsAux f (a*v.1+v.2) v.1).foldr max 0 ≤ 5
    have hpos : 0 < v.1 := by omega
    refine ⟨hpos,by have := Nat.le_mul_of_pos_left v.1 ha;omega,?_,?_⟩
    · rw [add_comm,Nat.coprime_add_mul_right_right]
      exact hc.symm
    rintro (_|f) h
    · omega
    rw [quotsAux,if_neg hpos.ne',mul_comm a v.1,Nat.mul_add_div hpos, Nat.div_eq_of_lt hl,add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hl,List.foldr_cons]
    exact max_le ha' (hf f (by change v.2 ≤ f;omega))

lemma toZar (n : ℕ) (h : good n) : zar n ≤ 5 := by
  obtain ⟨a,b,w,ha,ha',hb,hb',hw,rfl⟩ := h
  obtain ⟨hp,hl,hc,hf⟩ := realize (a::w) b hb (by omega) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · omega
    exact hw d h)
  let k := (ev ((a::w)++[b])).2
  refine le_trans ?_ (hf k le_rfl)
  exact Nat.sInf_le (s:={v | ∃ k : ℕ, 1 ≤ k ∧ k < (ev (a::(w++[b]))).1 ∧
    Nat.Coprime k (ev (a::(w++[b]))).1 ∧
    (quots (ev (a::(w++[b]))).1 k).foldr max 0 = v}) ⟨k,hp,hl,hc,rfl⟩

end Zarem

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R1_H2_R1.H1 := by
  exact Zarem.toZar

