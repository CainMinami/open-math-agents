import OMAReductions.R_oeis_a400690_R1
import Mathlib

/-!
A run of twenty occupied pairs 6k ± 1 spans at least 6*19-2 = 112.
Following the search criterion recorded by billylubanski, the search
needs neither endpoints nor primality tests on the boundary strips.
-/

namespace OMA.R_oeis_a400690_R1_H1_R1

/-- Extend any twenty occupied pairs inside one block to maximal endpoints. -/
def H1 : Prop :=
  ∀ (P : ℕ → Prop) (r : ℕ), 2 ≤ r → r ≤ 14 →
    (∀ i : Fin 20, P (6*(r+i.val)-1) ∨ P (6*(r+i.val)+1)) →
    ∃ a b : ℕ, 11 ≤ a ∧ b ≤ 199 ∧ 111 < b-a ∧ P a ∧ P b ∧
      (∀ x, 11 ≤ x → x < a → a ≤ x+8 → ¬ P x) ∧
      (∀ x, b < x → x ≤ 199 → x ≤ b+8 → ¬ P x) ∧
      ∀ t, a ≤ t → t+8 ≤ b → ∃ x, t < x ∧ x ≤ t+8 ∧ P x

/-- The sole search condition on the starting index. -/
def H2 : Prop := ∃ s : ℕ, 2 ≤ s ∧ ∀ i : Fin 20,
  (6*(s+i.val)-1).Prime ∨ (6*(s+i.val)+1).Prime

lemma walls (s : ℕ) (hs : 2 ≤ s)
    (run : ∀ i : Fin 20, (6*(s+i.val)-1).Prime ∨ (6*(s+i.val)+1).Prime) :
    2 ≤ s%35 ∧ s%35 ≤ 14 := by
  let m := s / 35
  let r := s % 35
  have e : s = 35*m+r := by dsimp [m,r]; omega
  have small : r < 35 := Nat.mod_lt _ (by decide)
  change 2 ≤ r ∧ r ≤ 14
  constructor
  · by_contra! lt
    have hit := run ⟨1-r,by omega⟩
    change (6*(s+(1-r))-1).Prime ∨ (6*(s+(1-r))+1).Prime at hit
    rw [show 6*(s+(1-r))-1 = 210*m+5 by omega, show 6*(s+(1-r))+1 = 210*m+7 by omega] at hit
    exact hit.elim (OMA.R_oeis_a400690_R1.boundary_strips m 5 (by omega) (by omega))
      (OMA.R_oeis_a400690_R1.boundary_strips m 7 (by omega) (by omega))
  · by_contra! lt
    have hit := run ⟨34-r,by omega⟩
    change (6*(s+(34-r))-1).Prime ∨ (6*(s+(34-r))+1).Prime at hit
    rw [show 6*(s+(34-r))-1 = 210*m+203 by omega, show 6*(s+(34-r))+1 = 210*m+205 by omega] at hit
    exact hit.elim (OMA.R_oeis_a400690_R1.boundary_strips m 203 (by omega) (by omega))
      (OMA.R_oeis_a400690_R1.boundary_strips m 205 (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a400690_R1.H1 := by
  rintro finish ⟨s,hs,run⟩
  let m := s / 35
  let r := s % 35
  have e : s = 35*m+r := by dsimp [m,r]; omega
  obtain ⟨lo,hi⟩ : 2 ≤ r ∧ r ≤ 14 := walls s hs run
  have inside (i : Fin 20) :
      (210*m+(6*(r+i.val)-1)).Prime ∨ (210*m+(6*(r+i.val)+1)).Prime := by
    rw [show 210*m+(6*(r+i.val)-1) = 6*(s+i.val)-1 by omega,
        show 210*m+(6*(r+i.val)+1) = 6*(s+i.val)+1 by omega]
    exact run i
  obtain ⟨a,b,ha,hb,w,pa,pb,prev,nxt,cover⟩ :=
    finish (fun x => (210*m+x).Prime) r lo hi inside
  refine ⟨m,⟨a, by omega⟩,⟨b, by omega⟩,ha,hb,w,pa,pb,?_,?_,?_⟩
  · intro d hd
    change 11 ≤ a-(d.val+1) at hd
    change ¬ (210*m+a-(d.val+1)).Prime
    rw [show 210*m+a-(d.val+1) = 210*m+(a-(d.val+1)) by omega]
    exact prev _ hd (by omega) (by omega)
  · intro d hd
    change b+(d.val+1) ≤ 199 at hd
    change ¬ (210*m+b+(d.val+1)).Prime
    rw [add_assoc]
    exact nxt _ (by omega) hd (by omega)
  · intro t hl hr
    obtain ⟨x,xl,xr,px⟩ := cover t.val hl hr
    refine ⟨⟨x-t.val-1,by omega⟩,?_⟩
    change (210*m+t.val+(x-t.val-1+1)).Prime
    rwa [show 210*m+t.val+(x-t.val-1+1) = 210*m+x by omega]

end OMA.R_oeis_a400690_R1_H1_R1