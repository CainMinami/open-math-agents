import OMAReductions.R_oeis_a281980_R1_H2_R1_H2_R1_H2_R1

-- The certificate covers all n < 2^16 without using either exclusion.
-- Each shift t uses y = k*(x+k)/6, making x^2 + 24*y = (x+2*k)^2.
namespace OMA.SquareShifts

def extend {α : Type} (f : α → ℕ) (s : ℕ) : List α → ℕ
  | [] => 0
  | i::l => (s <<< f i) ||| extend f s l

lemma read {α : Type} {l : List α} {f : α → ℕ} {s n : ℕ}
    (h : (extend f s l).testBit n = true) :
    ∃ i ∈ l, ∃ m, s.testBit m = true ∧ n = m + f i := by
  induction l with
  | nil => simp [extend] at h
  | cons i l ih =>
    simp only [extend, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hi,hb⟩ | h
    · exact ⟨i, by simp, n-f i, hb, by omega⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem _ hj,h⟩

def pairs : List (ℕ × ℕ) :=
  ((List.range 16).product (List.range 40)).filter fun (x,k) => 6 ∣ k*(x+k)

def summand (p : ℕ × ℕ) := p.1^4 + (p.2*(p.1+p.2)/6)^2

def sums : ℕ :=
  let sq := fun i : ℕ => i^2
  let a := extend sq 1 (List.range 256)
  let b := extend sq a (List.range 256)
  extend summand b pairs

set_option maxRecDepth 4096 in
lemma verified : sums &&& (2^65536-1) = 2^65536-1 := by decide +kernel

lemma low {a b n : ℕ} (h : a &&& (2^b-1) = 2^b-1) (hn : n < b) :
    a.testBit n = true := by
  have e := congrArg (fun x : ℕ => x.testBit n) h
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true] using e

lemma represent (n : ℕ) (hu : n < 65536) :
    ∃ x k : ℕ, 6 ∣ k*(x+k) ∧
      let t := x^4 + (k*(x+k)/6)^2
      t ≤ n ∧ ∀ p ∈ (n-t).primeFactors, p % 4 = 3 → Even (padicValNat p (n-t)) := by
  have h := low verified hu
  unfold sums at h
  dsimp only at h
  obtain ⟨⟨x,k⟩,hp,m,hm,he⟩ := read h
  obtain ⟨a,_,s,hs,hm'⟩ := read hm
  obtain ⟨b,_,u,hu',hs'⟩ := read hs
  have hz : u = 0 := by
    have := of_decide_eq_true ((Nat.testBit_two_pow_sub_one 1 u).symm.trans hu')
    omega
  have hd : 6 ∣ k*(x+k) := of_decide_eq_true (List.mem_filter.mp hp).2
  refine ⟨x,k,hd,?_⟩
  dsimp only [summand] at he
  dsimp only
  refine ⟨by omega, Nat.eq_sq_add_sq_iff.mp ⟨b,a,?_⟩⟩
  omega
end OMA.SquareShifts

theorem OMA.solution : OMA.R_oeis_a281980_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu _ _
  exact OMA.SquareShifts.represent n (by omega)
