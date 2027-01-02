import OMAReductions.R_oeis_a338162_R1_H1_R1
import Mathlib

open OMA.S_oeis_a338162

private theorem readOrD (xs : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (xs.foldr (fun i acc => f i ||| acc) 0).testBit n = true) :
    ∃ i ∈ xs, (f i).testBit n = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨x,by simp,h⟩
    obtain ⟨j,hj,hj'⟩ := ih h
    exact ⟨j,by simp [hj],hj'⟩

private theorem readAddD (xs : List ℕ) (f : ℕ → ℕ) (m z : ℕ)
    (h : (xs.foldr (fun i acc => (m <<< f i) ||| acc) 0).testBit z = true) :
    ∃ i ∈ xs, ∃ v : ℕ, z = f i+v ∧ m.testBit v = true := by
  obtain ⟨i,hi,hh⟩ := readOrD xs (fun i => m <<< f i) z h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨i,hi,z-f i,by omega,hh.2⟩

private theorem readPowD (b : ℕ) (f : ℕ → ℕ) (z : ℕ)
    (h : ((List.range (b+1)).foldr (fun i acc => ((1:ℕ) <<< f i) ||| acc) 0).testBit z = true) :
    ∃ u : ℕ, z = f u := by
  obtain ⟨u,_,v,he,hv⟩ := readAddD _ f 1 z h
  change ((2^0:ℕ).testBit v) = true at hv
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hv
  exact ⟨u,by omega⟩

private theorem tableD : ∀ b c : ℕ,
    let S := (fun (b : ℕ) => ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ).flatMap
      (fun s => ((List.range 15).map (fun j => s*4^j)).filter (fun z => decide (z ≤ b)))) c
    let add := (fun (xs : List ℕ) (f : ℕ → ℕ) (m : ℕ) =>
      xs.foldr (fun i acc => (m <<< f i) ||| acc) 0)
    let X := add (List.range (b+1)) (fun j => j^2) 1
    let Y := add (List.range (b+1)) (fun j => j*(j+1)) 1
    let P := X ||| add S id Y
    let Q := add S id X
    ∀ z : ℕ,
    (P.testBit z = true →
      (∃ u : ℕ, z = u^2) ∨ ∃ s ∈ S, ∃ u : ℕ, z = s + u*(u+1)) ∧
    (Q.testBit z = true → ∃ s ∈ S, ∃ u : ℕ, z = s + u^2) := by
  intro b c S add X Y P Q z
  constructor
  · intro h
    unfold P at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact Or.inl (readPowD b (fun j => j^2) z h)
    obtain ⟨s,hs,v,hv,ht⟩ := readAddD S id Y z h
    obtain ⟨u,hu⟩ := readPowD b (fun j => j*(j+1)) v ht
    exact Or.inr ⟨s,hs,u,by rw [hv,hu]; rfl⟩
  · intro h
    obtain ⟨s,hs,v,hv,ht⟩ := readAddD S id X z h
    obtain ⟨u,hu⟩ := readPowD b (fun j => j^2) v ht
    exact ⟨s,hs,u,by rw [hv,hu]; rfl⟩

theorem OMA.solution : OMA.R_oeis_a338162_R1_H1_R1.H2 := tableD
