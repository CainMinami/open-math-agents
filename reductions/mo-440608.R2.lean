import OMAStatements.S_mo_440608
import Mathlib

/-!
# Split of mo-440608 by the group of automorphisms

Credit: @EHRobinson

This is only a case split. It proves neither case on its own, and both cases keep the full conclusion.
H1 is the case of the graphs with a vertex-transitive group Γ of automorphisms that has a normal subgroup N with
infinitely many orbits on the vertices and with metabelian quotient Γ/N. This contains every Cayley graph of a finitely
generated group with an infinite metabelian quotient. H2 is the case of the graphs that are left. The graphs are countable,
so the two cases are stated for graphs on ℕ. This passage, and the proof of countability, are taken from mo-440608.R1.
-/

namespace OMA.R_mo_440608_R2
open SimpleGraph Finset
universe u

/-- Connected locally finite graphs are countable (from mo-440608.R1). -/
private theorem countable_connected {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (con : G.Connected) (loc : ∀ v, (G.neighborSet v).Finite) : Countable V := by
  classical
  let root : V := Classical.arbitrary _
  let F : ℕ → Finset V := Nat.rec {root} (fun _ A => A ∪ A.biUnion (fun v => (loc v).toFinset))
  have all (v : V) : ∃ n, v ∈ F n := by
    have reach := (reachable_iff_reflTransGen _ _).mp (con.preconnected root v)
    induction reach with
    | refl => exact ⟨0,mem_singleton_self _⟩
    | tail _ adj ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,mem_union_right _ (mem_biUnion.mpr ⟨_,hn,(Set.Finite.mem_toFinset _).mpr adj⟩)⟩
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ => (F n).finite_toSet.countable)).mono
  intro v _
  obtain ⟨n,hn⟩ := all v
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

/-- Graphs with a vertex-transitive group Γ of automorphisms and a normal subgroup N of Γ that has infinitely many orbits
on the vertices and contains the second derived subgroup of Γ, which says that Γ/N is metabelian. -/
def H1 : Prop :=
    ∀ (G : SimpleGraph ℕ),
      G.Connected →
      (∀ v, (G.neighborSet v).Finite) →
      (∀ v w, ∃ f : G ≃g G, f v = w) →
      (∃ Γ : Subgroup (G ≃g G), (∀ x y : ℕ, ∃ g : Γ, g • x = y) ∧
        ∃ N : Subgroup Γ, N.Normal ∧ Infinite (MulAction.orbitRel.Quotient N ℕ) ∧
          ⁅commutator Γ, commutator Γ⁆ ≤ N) →
      (∃ T : SimpleGraph ℕ, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
      (∃ (C : Type) (e : C × ℕ ≃ ℕ), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∧
      (∃ (C : Type) (e : C × ℤ ≃ ℕ), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)))

/-- The graphs that are left: those with no such pair of subgroups. -/
def H2 : Prop :=
    ∀ (G : SimpleGraph ℕ),
      G.Connected →
      (∀ v, (G.neighborSet v).Finite) →
      (∀ v w, ∃ f : G ≃g G, f v = w) →
      ¬ (∃ Γ : Subgroup (G ≃g G), (∀ x y : ℕ, ∃ g : Γ, g • x = y) ∧
        ∃ N : Subgroup Γ, N.Normal ∧ Infinite (MulAction.orbitRel.Quotient N ℕ) ∧
          ⁅commutator Γ, commutator Γ⁆ ≤ N) →
      (∃ T : SimpleGraph ℕ, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
      (∃ (C : Type) (e : C × ℕ ≃ ℕ), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∧
      (∃ (C : Type) (e : C × ℤ ≃ ℕ), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_440608.main := by
  classical
  intro yes no V _ G con loc tr
  let _ : Countable V := countable_connected G con loc
  let e : ℕ ≃ V := Classical.choice inferInstance
  let J := G.comap e
  let iso : J ≃g G := SimpleGraph.Iso.comap e G
  have jc : J.Connected := iso.connected_iff.mpr con
  have jl (n : ℕ) : (J.neighborSet n).Finite := by
    let _ : Finite (G.neighborSet (iso n)) := (loc (iso n)).to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (iso.mapNeighborSet n).symm)
  have jt (x y : ℕ) : ∃ f : J ≃g J, f x = y := by
    obtain ⟨a,ha⟩ := tr (e x) (e y)
    refine ⟨(iso.trans a).trans iso.symm,?_⟩
    change e.symm (a (e x)) = y
    simp [ha]
  have all : (∃ T : SimpleGraph ℕ, T ≤ J ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
      (∃ (C : Type) (e : C × ℕ ≃ ℕ), ∀ c i, J.Adj (e (c, i)) (e (c, i + 1))) ∧
      (∃ (C : Type) (e : C × ℤ ≃ ℕ), ∀ c i, J.Adj (e (c, i)) (e (c, i + 1))) := by
    by_cases h : ∃ Γ : Subgroup (J ≃g J), (∀ x y : ℕ, ∃ g : Γ, g • x = y) ∧
        ∃ N : Subgroup Γ, N.Normal ∧ Infinite (MulAction.orbitRel.Quotient N ℕ) ∧
          ⁅commutator Γ, commutator Γ⁆ ≤ N
    · exact yes J jc jl jt h
    · exact no J jc jl jt h
  obtain ⟨⟨T,le,tree,leaf⟩,⟨C,r,hr⟩,⟨D,d,hd⟩⟩ := all
  refine ⟨⟨T.comap e.symm,?_,?_,?_⟩,⟨ULift C,(Equiv.ulift.prodCongr (Equiv.refl ℕ)).trans (r.trans e),?_⟩,
    ⟨ULift D,(Equiv.ulift.prodCongr (Equiv.refl ℤ)).trans (d.trans e),?_⟩⟩
  · intro x y h
    have h' := le h
    simpa [J] using h'
  · exact (SimpleGraph.Iso.comap e.symm T).isTree_iff.mpr tree
  · rintro v ⟨w,hw,un⟩
    refine leaf (e.symm v) ⟨e.symm w,hw,fun y hy => ?_⟩
    have h' := un (e y) (by simpa using hy)
    rw [← h']
    simp
  · rintro ⟨c⟩ i
    exact hr c i
  · rintro ⟨c⟩ i
    exact hd c i

end OMA.R_mo_440608_R2
