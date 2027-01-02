import OMAStatements.S_mo_266356_c2

open SimpleGraph OMA.S_mo_266356_c2

namespace MatchingCutProof

variable {V : Type} {G : SimpleGraph V}

private theorem add_steps (F : SimpleGraph V) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    outsideSteps F (p.append q) = outsideSteps F p + outsideSteps F q := by
  induction p with
  | nil => simp [outsideSteps]
  | cons h p ih => simp [outsideSteps, ih, Nat.add_assoc]

private theorem same_parity (F : SimpleGraph V)
    (closed : ∀ x (p : G.Walk x x), Even (outsideSteps F p))
    {u v : V} (p q : G.Walk u v) :
    outsideSteps F p % 2 = outsideSteps F q % 2 := by
  have a := Nat.even_iff.mp (closed u (p.append p.reverse))
  have b := Nat.even_iff.mp (closed u (q.append p.reverse))
  rw [add_steps] at a b
  omega


private theorem sides (F : SimpleGraph V)
    (closed : ∀ x (p : G.Walk x x), Even (outsideSteps F p)) :
    ∃ s : V → Bool, ∀ u v, G.Adj u v → (F.Adj u v ↔ s u = s v) := by
  classical
  have reps : ∀ c : G.ConnectedComponent, ∃ r, G.connectedComponentMk r = c := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v => exact ⟨v, rfl⟩
  choose root hr using reps
  let path (v : V) : G.Walk v (root (G.connectedComponentMk v)) :=
    Classical.choice (ConnectedComponent.exact (hr (G.connectedComponentMk v)).symm)
  let s (v : V) := decide (outsideSteps F (path v) % 2 = 0)
  have getPath (v : V) (c : G.ConnectedComponent) (e : G.connectedComponentMk v = c) :
      ∃ p : G.Walk v (root c), s v = decide (outsideSteps F p % 2 = 0) := by
    subst c
    exact ⟨path v, rfl⟩
  refine ⟨s, ?_⟩
  intro u v h
  obtain ⟨p, hp⟩ := getPath u _ (ConnectedComponent.sound h.reachable)
  obtain ⟨q, hq⟩ := getPath v (G.connectedComponentMk v) rfl
  have eq := same_parity F closed p (.cons h q)
  rw [outsideSteps] at eq
  rw [hp, hq, eq]
  by_cases huv : F.Adj u v
  · simp [huv]
  · simp only [if_neg huv]
    have hn : decide ((1 + outsideSteps F q) % 2 = 0) ≠
        decide (outsideSteps F q % 2 = 0) := by
      intro he
      have he' := congrArg (fun b : Bool => b = true) he
      simp at he'
      omega
    simp [huv, hn]

private theorem parity (F : SimpleGraph V) (s : V → Bool)
    (hs : ∀ u v, G.Adj u v → (F.Adj u v ↔ s u = s v))
    {u v : V} (p : G.Walk u v) :
    outsideSteps F p % 2 = 0 ↔ s u = s v := by
  classical
  induction p with
  | nil => simp [outsideSteps]
  | @cons u w v h p ih =>
    rw [outsideSteps, if_congr (hs u w h) rfl rfl]
    cases hu : s u <;> cases hw : s w <;> cases hv : s v <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        iff_true, iff_false] <;> omega

theorem criterion [Finite V] (G : SimpleGraph V)
    (cubic : ∀ v, (G.neighborSet v).ncard = 3) :
    HasPerfectMatchingCut G ↔ ∃ F : SimpleGraph V, IsTwoFactor G F ∧
      ∀ v (p : G.Walk v v), Even (outsideSteps F p) := by
  classical
  constructor
  · rintro ⟨s, cut⟩
    let F : SimpleGraph V := {
      Adj := fun u v => G.Adj u v ∧ s u = s v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have sub : F ≤ G := fun _ _ h => h.1
    refine ⟨F, ⟨sub, ?_⟩, ?_⟩
    · intro v
      obtain ⟨w, hw, unique⟩ := cut v
      have he : G.neighborSet v \ F.neighborSet v = {w} := by
        ext x
        change (G.Adj v x ∧ ¬ (G.Adj v x ∧ s v = s x)) ↔ x = w
        exact ⟨fun h => unique x ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩,
          by rintro rfl; exact ⟨hw.1, fun h => hw.2 h.2⟩⟩
      have hcard := Set.ncard_sdiff (show F.neighborSet v ⊆ G.neighborSet v from
        fun _ h => sub h)
      rw [he, Set.ncard_singleton, cubic] at hcard
      omega
    · intro v p
      exact Nat.even_iff.mpr ((parity F s (fun _ _ h =>
        ⟨fun a => a.2, fun e => ⟨h, e⟩⟩) p).mpr rfl)
  · rintro ⟨F, ⟨sub, deg⟩, closed⟩
    obtain ⟨s, hs⟩ := sides F closed
    refine ⟨s, fun v => ?_⟩
    have one : (G.neighborSet v \ F.neighborSet v).ncard = 1 := by
      rw [Set.ncard_sdiff (show F.neighborSet v ⊆ G.neighborSet v from
        fun _ h => sub h), cubic, deg]
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp one
    have mem (x : V) : (G.Adj v x ∧ s v ≠ s x) ↔ x = w := by
      rw [← Set.mem_singleton_iff, ← hw]
      change _ ↔ G.Adj v x ∧ ¬ F.Adj v x
      exact and_congr_right fun h => (not_congr (hs v x h)).symm
    exact ⟨w, (mem w).mpr rfl, fun x => (mem x).mp⟩

end MatchingCutProof

theorem OMA.solution : type_of% @OMA.S_mo_266356_c2.main := by
  intro V inst nonempty G cubic
  exact MatchingCutProof.criterion G cubic
