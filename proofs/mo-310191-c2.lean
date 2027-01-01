import OMAStatements.S_mo_310191_c2

open OMA.S_mo_310191_c2
namespace Counter

def G : Edges 6 := [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4),(0,5),(4,5)]
def H : Edges 6 := [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4),(1,5),(2,5)]

theorem counts : ∀ k, independentCount G k = independentCount H k := by decide +kernel
theorem diff : tutteZ G 2 1 ≠ tutteZ H 2 1 := by decide +kernel

variable {k : ℕ}

/-- Only the colour at vertex 5 changes. If the two forbidden pairs
overlap we exchange their unmatched colours. Otherwise swap both pairs. -/
def flip (c : Fin 6 → Fin k) (i : Fin 6) : Fin k :=
  if i = 5 then
    if c 4 = c 1 then Equiv.swap (c 0) (c 2) (c 5)
    else Equiv.swap (c 0) (c 1) (Equiv.swap (c 4) (c 2) (c 5))
  else c i

def good (E : Edges 6) (c : Fin 6 → Fin k) : Prop :=
  Function.Surjective c ∧ ∀ e ∈ E, c e.1 ≠ c e.2

theorem onto (c : Fin 6 → Fin k) (h : Function.Surjective c) :
    Function.Surjective (flip c) := by
  intro y
  specialize h y
  simp [Fin.exists_fin_succ, flip, Equiv.swap_apply_def] at h ⊢
  grind

theorem forward (c : Fin 6 → Fin k) (h : good G c) : good H (flip c) := by
  refine ⟨onto c h.1, ?_⟩
  simp [good, G, H, flip, Equiv.swap_apply_def] at h ⊢
  grind

theorem backward (c : Fin 6 → Fin k) (h : good H c) : good G (flip c) := by
  refine ⟨onto c h.1, ?_⟩
  simp [good, G, H, flip, Equiv.swap_apply_def] at h ⊢
  grind

theorem twice (c : Fin 6 → Fin k) (h : good G c ∨ good H c) : flip (flip c) = c := by
  funext i
  by_cases hi : i = 5
  · subst i
    simp [good, G, H, flip, Equiv.swap_apply_def] at h ⊢
    grind
  · simp [flip, hi]

theorem same (k : ℕ) : partitions G k = partitions H k := by
  apply Nat.card_congr
  exact {
    toFun := fun c => ⟨flip c.val, forward _ c.property⟩
    invFun := fun c => ⟨flip c.val, backward _ c.property⟩
    left_inv := fun c => Subtype.ext (twice _ (.inl c.property))
    right_inv := fun c => Subtype.ext (twice _ (.inr c.property)) }

theorem validOf (E : Edges 6)
    (hs : E.Nodup ∧ ∀ e ∈ E, e.1 < e.2)
    (he : (0,1) ∈ E ∧ ∀ i : Fin 6, i = 0 ∨ (0,i) ∈ E ∨ (1,i) ∈ E) :
    valid E := by
  refine ⟨hs.1, hs.2, (SimpleGraph.connected_iff _).mpr ⟨?_, inferInstance⟩⟩
  let A := SimpleGraph.fromRel fun a b => (a,b) ∈ E
  have edge (a b : Fin 6) (h : (a,b) ∈ E) : A.Adj a b :=
    ⟨ne_of_lt (hs.2 (a,b) h), Or.inl h⟩
  have paths (i : Fin 6) : A.Reachable 0 i := by
    rcases he.2 i with rfl | h | h
    · exact SimpleGraph.Reachable.refl _
    · exact (edge 0 i h).reachable
    · exact (edge 0 1 he.1).reachable.trans (edge 1 i h).reachable
  exact fun i j => (paths i).symm.trans (paths j)

end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310191_c2.main) := by
  intro h
  exact diff (h 6 G H (validOf G (by decide) (by decide))
    (validOf H (by decide) (by decide)) same counts 2 1)
