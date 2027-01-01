import OMAStatements.S_mo_515558_c2

namespace OMA.S_mo_515558_c2

private theorem inverseStep {A : Bank} {k : Nat} {c : Cmd} {s t : State}
    (h : step A k c s = some t) : step A k (undo c) t = some s := by
  rcases s with ⟨a,M⟩
  cases c with
  | prove r =>
    simp only [step] at h
    split at h
    · cases h
      simp [undo, step, *]
    · contradiction
  | unprove r =>
    cases M with
    | nil => simp [step] at h
    | cons e M =>
      simp only [step] at h
      split at h
      · rename_i g
        cases h
        simp [undo, step, g.1, g.2.1, g.2.2]
      · contradiction
  | move b d =>
    simp only [step] at h
    split at h
    · rename_i g
      cases h
      rw [undo, step, if_pos ⟨rfl, g.2.symm⟩, g.1]
    · contradiction

private theorem concatRun (A : Bank) (k : Nat) (p q : List Cmd) (s : State) :
    run A k (p ++ q) s = (run A k p s).bind (run A k q) := by
  induction p generalizing s with
  | nil => rfl
  | cons c p ih => simp [run, Option.bind_assoc, ih]

private theorem reverseRun {A : Bank} {k : Nat} {p : List Cmd} {s t : State}
    (h : run A k p s = some t) : run A k (backward p) t = some s := by
  induction p generalizing s with
  | nil => simp [run] at h; simp [backward, run, h]
  | cons c p ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,ht⟩ := h
    rw [show backward (c :: p) = backward p ++ [undo c] by simp [backward],
      concatRun, ih ht]
    simp [run, inverseStep hu]

private theorem twice (p : List Cmd) : backward (backward p) = p := by
  have h : undo ∘ undo = id := by funext c; cases c <;> rfl
  simp [backward, List.map_reverse, List.map_map, h]

variable {X : Type} {F : Nat → X → X → X}

private theorem evalSub (v : Nat → X) (σ : List Term) (t : Term) :
    eval F v (sub σ t) = eval F (fun i => eval F v (σ[i]?.getD (.var i))) t := by
  induction t with
  | var => rfl
  | op f a b ha hb => simp [eval, sub, ha, hb]

private theorem ruleSound {D : Bank} (m : Models F D) (r : Rule)
    (h : ready D r = true) : Holds F (result r) := by
  intro v
  cases r <;> simp only [ready, decide_eq_true_eq] at h <;> simp only [result, eval]
  · exact (m _ h v).symm
  · exact (m _ h.1 v).trans (m _ h.2 v)
  · rw [m _ h v]
  · rw [m _ h v]
  · rw [evalSub, evalSub]
    exact m _ h _

private def Safe (F : Nat → X → X → X) (k : Nat) (a : Term) (s : State) :=
  s.2.length ≤ k ∧ Models F s.2 ∧ Holds F (a,s.1)

private theorem stepSafe {A : Bank} {k : Nat} {a : Term} {s t : State} {c : Cmd}
    (ha : Models F A) (hs : Safe F k a s) (h : step A k c s = some t) :
    Safe F k a t := by
  rcases s with ⟨u,M⟩
  obtain ⟨hk,hm,hu⟩ := hs
  have hd : Models F (A ++ M) := by
    intro e he
    exact (List.mem_append.mp he).elim (ha e) (hm e)
  cases c with
  | prove r =>
    simp only [step] at h
    split at h
    · rename_i g
      cases h
      refine ⟨g.1, ?_, hu⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact ruleSound hd r g.2
      · exact hm e he
    · contradiction
  | unprove r =>
    cases M with
    | nil => simp [step] at h
    | cons e M =>
      simp only [step] at h
      split at h
      · rename_i g
        cases h
        exact ⟨Nat.le_of_lt g.1, fun d hd' => hm d (List.mem_cons_of_mem _ hd'), hu⟩
      · contradiction
  | move b d =>
    simp only [step] at h
    split at h
    · rename_i g
      cases h
      refine ⟨hk,hm,?_⟩
      intro v
      change eval F v a = eval F v d
      have he : eval F v a = eval F v u := hu v
      rw [g.1] at he
      exact he.trans (g.2.elim (fun m => hd _ m v) (fun m => (hd _ m v).symm))
    · contradiction

private theorem runSafe {A : Bank} {k : Nat} {a : Term} {s t : State} {p : List Cmd}
    (ha : Models F A) (hs : Safe F k a s) (h : run A k p s = some t) :
    Safe F k a t := by
  induction p generalizing s with
  | nil => cases h; exact hs
  | cons c p ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,ht⟩ := h
    exact ih (stepSafe ha hs hu) ht

end OMA.S_mo_515558_c2

open OMA.S_mo_515558_c2

theorem OMA.solution : type_of% @OMA.S_mo_515558_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A k p s t
    refine ⟨twice p, by simp [backward], reverseRun, ?_⟩
    intro h
    simpa only [twice] using reverseRun h
  · intro A k p a b M h
    have good (X : Type) (F : Nat → X → X → X) (ha : Models F A) :
        Safe F k a (b,M) :=
      runSafe ha ⟨Nat.zero_le _, by simp [Models], fun _ => rfl⟩ h
    exact ⟨(good Unit (fun _ _ _ => ()) (fun _ _ _ => rfl)).1,
      fun X F ha => (good X F ha).2⟩
  · intro A M k t e r
    simp [step]
  · decide +kernel
