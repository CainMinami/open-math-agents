import OMAStatements.S_mo_99550_c2

namespace OMA.S_mo_99550_c2
open Relation

private def top (w : Word) : Word :=
  if w.2 ≤ w.1 ∧ w ≠ (2,2) then (0,0) else if w = (0,4) then (0,4) else (0,1)

private def rankW (w : Word) := w.1.val + w.2.val

set_option maxHeartbeats 4000000 in
private theorem stepInfo : ∀ x y : Letter, ∀ i : Bool,
    ∀ a b : Letter, tensorF i (x,y) = some (a,b) →
      top (a,b) = top (x,y) ∧ rankW (x,y) < rankW (a,b) ∧ (a,b) ≠ top (a,b) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem predInfo : ∀ x y : Letter, (x,y) = top (x,y) ∨
    ∃ a b : Letter, ∃ i : Bool, tensorF i (a,b) = some (x,y) := by
  decide +kernel

private theorem info {u v : Word} (h : Edge u v) :
    top v = top u ∧ rankW u < rankW v ∧ v ≠ top v := by
  obtain ⟨i, hi⟩ := h
  exact stepInfo u.1 u.2 i v.1 v.2 hi

private theorem reaches (v : Word) : ReflTransGen Edge (top v) v := by
  rcases predInfo v.1 v.2 with h | ⟨a,b,i,hi⟩
  · rw [show top v = v from h.symm]
  · have e : Edge (a,b) v := ⟨i,hi⟩
    rw [(info e).1]
    exact (reaches (a,b)).tail e
termination_by rankW v
decreasing_by exact (info e).2.1

private theorem highest_iff (w : Word) : Highest w ↔ w = top w := by
  constructor
  · intro h
    rcases predInfo w.1 w.2 with e | ⟨a,b,i,hi⟩
    · exact e
    · exact (h ⟨(a,b),i,hi⟩).elim
  · rintro e ⟨u,h⟩
    exact (info h).2.2 e

private theorem mem_iff (u v : Word) (hu : top u = u) :
    v ∈ component u ↔ top v = u := by
  change ReflTransGen Edge u v ↔ _
  constructor
  · intro h
    induction h with
    | refl => exact hu
    | tail _ e ih => exact (info e).1.trans ih
  · intro h
    exact h ▸ reaches v

private theorem count (u : Word) (hu : top u = u) :
    (component u).ncard = (Finset.univ.filter (fun v => top v = u)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [mem_iff u v hu]

end OMA.S_mo_99550_c2

open OMA.S_mo_99550_c2
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_99550_c2.main := by
  have H : ∀ w, Highest w ↔ w = (0,0) ∨ w = (0,1) ∨ w = (0,4) := by
    intro w
    rw [highest_iff]
    exact (show ∀ x y : Letter, (x,y) = top (x,y) ↔
      (x,y) = (0,0) ∨ (x,y) = (0,1) ∨ (x,y) = (0,4) by decide +kernel) w.1 w.2
  have A : (component (0,0)).ncard = 14 := by
    rw [count _ (by decide)]
    decide +kernel
  have B : (component (0,1)).ncard = 10 := by
    rw [count _ (by decide)]
    decide +kernel
  have C : component (0,4) = {(0,4)} := by
    ext w
    rw [mem_iff _ _ (by decide), Set.mem_singleton_iff]
    exact (show ∀ x y : Letter, top (x,y) = (0,4) ↔ (x,y) = (0,4) by decide +kernel) w.1 w.2
  refine ⟨by decide, H, ?_, ?_, C, by decide, by decide, by decide, A, B, ?_⟩
  · ext w
    rw [mem_iff _ _ (by decide), Set.mem_ofPred_eq]
    unfold row
    exact (show ∀ x y : Letter, top (x,y) = (0,0) ↔
      y ≤ x ∧ (x,y) ≠ (2,2) by decide +kernel) w.1 w.2
  · ext w
    rw [mem_iff _ _ (by decide), Set.mem_ofPred_eq]
    unfold row
    exact (show ∀ x y : Letter, top (x,y) = (0,1) ↔
      ¬ (y ≤ x ∧ (x,y) ≠ (2,2)) ∧ (x,y) ≠ (0,4) by decide +kernel) w.1 w.2
  · intro w hw
    rcases (H w).mp hw with rfl | rfl | rfl
    · rw [A, show weight (0,0) = (2,0) by decide]
      norm_num [dimB2]
    · rw [B, show weight (0,1) = (1,1) by decide]
      norm_num [dimB2]
    · rw [C, Set.ncard_singleton, show weight (0,4) = (0,0) by decide]
      norm_num [dimB2]
