import OMAReductions.R_utz_addition_chain_length_counts_R1
import Mathlib

-- Reduction utz-addition-chain-length-counts.R1.H1.R1 of step utz-addition-chain-length-counts.R1.H1
-- Credit: @Rahpaka

namespace OMA.R_utz_addition_chain_length_counts_R1_H1_R1

-- Original question: W. R. Utz (1953), p. 463.
-- Source: https://wwwhomes.uni-bielefeld.de/achim/w.r.utz_1953.pdf
-- The first input is the classical two-small-step digit bound,
-- restricted to odd endpoints. The second is a comparison of two
-- finite sets, with no conditions on runs, repeats or digit windows.
open Set OMA.S_utz_addition_chain_length_counts
open OMA.R_utz_addition_chain_length_counts_R1.Utz

def H1 : Prop :=
  ∀ r x : ℕ, 5 ≤ r → 2^r < 2*x+1 → 2*x+1 < 2^(r+1) →
    additionChainLength (2*x+1) ≤ r+2 → (Nat.digits 2 (2*x+1)).sum ≤ 4

def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r →
    let I := Icc 1 (2^(r-1) : ℕ)
    {x ∈ I | additionChainLength (2*x+1) ≤ r+2 ∨
      additionChainLength (2*x-1) ≤ r+2}.ncard ≤
    {x ∈ I | additionChainLength x ≤ r+1}.ncard

/-- The binary construction, with the leading bit counted in the sum. -/
lemma binary_chain (r x : ℕ) (hx : 0 < x) (hr : x < 2^r) :
    additionChainLength x + 2 ≤ r + (Nat.digits 2 x).sum := by
  induction r generalizing x with
  | zero => norm_num at hr; omega
  | succ r ih =>
    rw [Nat.digits_def' (by decide : 1 < 2) hx, List.sum_cons]
    by_cases h : x = 1
    · subst x
      simp [one_len]
    have hy : 0 < x/2 := by omega
    rw [pow_succ] at hr
    have hi := ih (x/2) hy (by omega)
    have hd := double_len _ hy
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with he | he
    · rw [show 2*(x/2) = x by omega] at hd
      omega
    · have hs := succ_len (2*(x/2)) (by omega)
      rw [show 2*(x/2)+1 = x by omega] at hs
      omega

/- The explicit chains below also handle the boundaries 16, 32 and 64.
Optimality of the supplied chains is unnecessary. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma bottom_table (x : ℕ) (hx : 0 < x) (hu : x ≤ 64) :
    additionChainLength x ≤ (if x ≤ 16 then 6 else if x ≤ 32 then 7 else 8) := by
  let tab : List (List ℕ) := [
      [],
      [1],
      [1,2],
      [1,2,3],
      [1,2,4],
      [1,2,4,5],
      [1,2,4,6],
      [1,2,4,6,7],
      [1,2,4,8],
      [1,2,4,8,9],
      [1,2,4,8,10],
      [1,2,4,8,10,11],
      [1,2,4,8,12],
      [1,2,4,8,12,13],
      [1,2,4,8,12,14],
      [1,2,4,5,10,15],
      [1,2,4,8,16],
      [1,2,4,8,16,17],
      [1,2,4,8,16,18],
      [1,2,4,8,16,18,19],
      [1,2,4,8,16,20],
      [1,2,4,8,16,20,21],
      [1,2,4,8,16,20,22],
      [1,2,4,5,9,18,23],
      [1,2,4,8,16,24],
      [1,2,4,8,16,24,25],
      [1,2,4,8,16,24,26],
      [1,2,4,8,9,18,27],
      [1,2,4,8,16,24,28],
      [1,2,4,8,16,24,28,29],
      [1,2,4,8,10,20,30],
      [1,2,4,8,10,20,30,31],
      [1,2,4,8,16,32],
      [1,2,4,8,16,32,33],
      [1,2,4,8,16,32,34],
      [1,2,4,8,16,32,34,35],
      [1,2,4,8,16,32,36],
      [1,2,4,8,16,32,36,37],
      [1,2,4,8,16,32,36,38],
      [1,2,4,8,12,13,26,39],
      [1,2,4,8,16,32,40],
      [1,2,4,8,16,32,40,41],
      [1,2,4,8,16,32,40,42],
      [1,2,4,8,9,17,34,43],
      [1,2,4,8,16,32,40,44],
      [1,2,4,8,9,18,36,45],
      [1,2,4,8,10,18,36,46],
      [1,2,4,8,12,13,26,39,47],
      [1,2,4,8,16,32,48],
      [1,2,4,8,16,32,48,49],
      [1,2,4,8,16,32,48,50],
      [1,2,4,8,16,17,34,51],
      [1,2,4,8,16,32,48,52],
      [1,2,4,8,16,32,48,52,53],
      [1,2,4,8,16,18,36,54],
      [1,2,4,8,16,18,36,54,55],
      [1,2,4,8,16,32,48,56],
      [1,2,4,8,16,32,48,56,57],
      [1,2,4,8,16,32,48,56,58],
      [1,2,4,8,16,17,34,51,59],
      [1,2,4,8,16,20,40,60],
      [1,2,4,8,16,20,40,60,61],
      [1,2,4,8,16,20,40,60,62],
      [1,2,4,8,16,20,21,42,63],
      [1,2,4,8,16,32,64]]
  let cost := fun n : ℕ => (tab[n]?.getD []).length - 1
  let seq := fun n i : ℕ => (tab[n]?.getD [])[i]?.getD 0
  have check : ∀ n : Fin 65, 0 < n.val →
      cost n.val ≤ (if n.val ≤ 16 then 6 else if n.val ≤ 32 then 7 else 8) ∧
      seq n.val 0 = 1 ∧ seq n.val (cost n.val) = n.val ∧
      ∀ i : Fin (cost n.val+1), 0 < i.val →
        seq n.val (i.val-1) < seq n.val i.val ∧
        ∃ j k : Fin i.val, seq n.val i.val = seq n.val j.val + seq n.val k.val := by
    decide +kernel
  obtain ⟨hc,h0,hx',hs⟩ := check ⟨x,by omega⟩ hx
  change cost x ≤ _ at hc
  refine le_trans (len_le (a := seq x) (r := cost x) ⟨h0,?_,hx',?_⟩) hc
  · intro i _ j hj hij
    change j ≤ cost x at hj
    induction j, hij using Nat.le_induction with
    | base =>
      have h := (hs ⟨i+1,by exact Nat.lt_succ_of_le hj⟩ (by exact Nat.zero_lt_succ i)).1
      simpa using h
    | succ j hj' ih =>
      have h := (hs ⟨j+1,by exact Nat.lt_succ_of_le hj⟩ (by exact Nat.zero_lt_succ j)).1
      exact (ih (by omega)).trans (by simpa using h)
  · intro i hi hit
    obtain ⟨j,k,h⟩ := (hs ⟨i,Nat.lt_succ_of_le hit⟩ hi).2
    exact ⟨j.val,j.isLt,k.val,k.isLt,h⟩

lemma cancel {D A : Set ℕ} (hd : D.Finite) (ha : A.Finite)
    (hc : D.ncard ≤ A.ncard) : (D \ A).ncard ≤ (A \ D).ncard := by
  have a := ncard_sdiff_add_ncard D A hd ha
  have b := ncard_sdiff_add_ncard A D ha hd
  rw [union_comm] at b
  omega

theorem main : H1 → H2 → OMA.R_utz_addition_chain_length_counts_R1.H1 := by
  intro digits count r hr A E O T R Y W
  let I := Icc 1 (2^(r-1) : ℕ)
  let D := {x ∈ I | additionChainLength (2*x+1) ≤ r+2 ∨
    additionChainLength (2*x-1) ≤ r+2}
  let F := {x ∈ I | additionChainLength x ≤ r+1}
  have hD : D.Finite := (finite_Icc _ _).subset fun _ h => h.1
  have hF : F.Finite := (finite_Icc _ _).subset fun _ h => h.1
  have comp : D.ncard ≤ F.ncard := by
    by_cases h8 : 8 ≤ r
    · exact count r h8
    apply ncard_le_ncard _ hF
    rintro x ⟨⟨hx,hxr⟩,_⟩
    refine ⟨⟨hx,hxr⟩,?_⟩
    interval_cases r <;> norm_num at hxr ⊢ <;>
      have h := bottom_table x hx (by omega) <;> split_ifs at h <;> omega
  have residual : R ⊆ D \ F := by
    intro x h
    have hT : x ∈ T := h.1
    have hO : x ∈ O := hT.1.1.2
    have hA : x ∉ A := hT.1.2
    have hx : 0 < x := hO.1
    have ht : x ≤ 2^r := hT.2.1
    have hlt : x < 2^r := by
      by_contra! hh
      have eq : x = 2^r := by omega
      exact hA ⟨hx,by rw [eq,power_len]; omega⟩
    have half : x ≤ 2^(r-1) := by
      by_contra! hh
      have hpow : 2^r = 2^(r-1)*2 := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      have hs := digits r x hr (by omega) (by rw [pow_succ]; omega) hO.2
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2*x+1),List.sum_cons,
        show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega] at hs
      have hbin := binary_chain r x hx hlt
      exact hA ⟨hx,by omega⟩
    exact ⟨⟨⟨hx,half⟩,Or.inl hO.2⟩,fun hf => hA ⟨hx,hf.2⟩⟩
  have unused : F \ D ⊆ W := by
    rintro x ⟨⟨hI,hcost⟩,hd⟩
    have hx : 0 < x := hI.1
    have htop := hI.2
    have ho : x ∉ O := fun h => hd ⟨hI,Or.inl h.2⟩
    have hy : x ∉ Y := by
      intro h
      have h' : additionChainLength (2*(x-1)+1) ≤ r+2 := h.2.2
      rw [show 2*(x-1)+1 = 2*x-1 by omega] at h'
      exact hd ⟨hI,Or.inr h'⟩
    refine ⟨⟨⟨⟨hx,hcost⟩,ho⟩,hy⟩,?_⟩
    exact le_trans htop (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le r 1)) (Nat.le_succ _))
  have hw : W.Finite := (finite_Iic _).subset fun _ h => h.2
  exact le_trans (ncard_le_ncard residual hD.sdiff)
    (le_trans (cancel hD hF comp) (ncard_le_ncard unused hw))

end OMA.R_utz_addition_chain_length_counts_R1_H1_R1
