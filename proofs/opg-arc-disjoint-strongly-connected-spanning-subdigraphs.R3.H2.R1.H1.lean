-- Step opg-arc-disjoint-strongly-connected-spanning-subdigraphs.R3.H2.R1.H1
-- Reduction by @Qwert-ly. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3_H2_R1

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)

namespace OMA.SniperE1.ArcDisjoint

/-- The jump map with offset `d`: `(false, x) ↦ (true, x + d)` and `(true, y) ↦ (false, y - d + 1)`. -/
def jmp (N : ℕ) [NeZero N] (d : Fin N) (a : Bool × Fin N) : Bool × Fin N :=
  if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)

variable (N : ℕ) [NeZero N]

/-- Two jumps move `(false, x)` to `(false, x + 1)`. -/
theorem step2 (d x : Fin N) :
    Relation.ReflTransGen (fun a b => jmp N d a = b) (false, x) (false, x + 1) := by
  refine Relation.ReflTransGen.tail (b := (true, x + d)) (Relation.ReflTransGen.single ?_) ?_
  · simp [jmp]
  · simp [jmp]

theorem reach_all (d x y : Fin N) :
    Relation.ReflTransGen (fun a b => jmp N d a = b) (false, x) (false, y) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have key : ∀ z : Fin (n + 1),
      Relation.ReflTransGen (fun a b => jmp (n + 1) d a = b) (false, x) (false, x + z) := by
    intro z
    induction z using Fin.induction with
    | zero =>
      simpa using (Relation.ReflTransGen.refl (r := fun a b => jmp (n + 1) d a = b) (a := (false, x)))
    | succ z ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact ih.trans (step2 (n + 1) d (x + z.castSucc))
  have e : x + (y - x) = y := by abel
  have h := key (y - x)
  rwa [e] at h

theorem strong (d : Fin N) : IsStrong (fun a b => jmp N d a = b) := by
  rintro ⟨b, x⟩ ⟨c, y⟩
  have into : ∀ z : Fin N,
      Relation.ReflTransGen (fun a b => jmp N d a = b) (false, z - d) (true, z) := by
    intro z
    refine Relation.ReflTransGen.single ?_
    simp [jmp]
  have outof : ∀ z : Fin N,
      Relation.ReflTransGen (fun a b => jmp N d a = b) (true, z) (false, z - d + 1) := by
    intro z
    refine Relation.ReflTransGen.single ?_
    simp [jmp]
  cases b <;> cases c
  · exact reach_all N d x y
  · exact (reach_all N d x (y - d)).trans (into y)
  · exact (outof x).trans (reach_all N d _ y)
  · exact ((outof x).trans (reach_all N d _ (y - d))).trans (into y)

theorem distinct (d0 d1 : Fin N) (h : d0 ≠ d1) (a : Bool × Fin N) : jmp N d0 a ≠ jmp N d1 a := by
  obtain ⟨b, x⟩ := a
  cases b
  · simp only [jmp, Bool.false_eq_true, if_false, ne_eq, Prod.mk.injEq, true_and]
    intro e; exact h (add_left_cancel e)
  · simp only [jmp, if_true, ne_eq, Prod.mk.injEq, true_and]
    intro e
    have e2 : x - d0 = x - d1 := add_right_cancel e
    exact h (sub_right_injective e2)

end OMA.SniperE1.ArcDisjoint

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3_H2_R1.H1 := by
  intro k N _ hk hN jump j
  have hne : (Fin.ofNat N (2 * (j 0).val) : Fin N) ≠ Fin.ofNat N (2 * (j 1).val) := by
    have h0 : (j 0).val = 0 := rfl
    have h1 : (j 1).val = 1 := rfl
    rw [h0, h1]
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 * 0 < N),
      Nat.mod_eq_of_lt (by omega : 2 * 1 < N)] at hv
    omega
  exact ⟨fun a => OMA.SniperE1.ArcDisjoint.distinct N _ _ hne a,
    fun i => OMA.SniperE1.ArcDisjoint.strong N (Fin.ofNat N (2 * (j i).val))⟩
