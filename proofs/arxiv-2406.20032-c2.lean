import OMAStatements.S_arxiv_2406_20032_c2
import Mathlib

namespace Lane2GracefulC2

open OMA.S_arxiv_2406_20032_c2 Finset

theorem degree_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (f : Fin n → ℕ) (hf : IsGracefulColoring G k f) (w : Fin n) : G.degree w + 1 ≤ k := by
  obtain ⟨hr, hp, hg⟩ := hf
  have hmaps : ∀ u ∈ G.neighborFinset w,
      ((f u : ℤ) - f w).natAbs ∈ Finset.Icc 1 (k - 1) := by
    intro u hu
    have hadj : G.Adj w u := (G.mem_neighborFinset w u).1 hu
    have hne : f u ≠ f w := fun h => hp w u hadj h.symm
    have h1 := hr u
    have h2 := hr w
    rw [Finset.mem_Icc]
    omega
  have hinj : Set.InjOn (fun u => ((f u : ℤ) - f w).natAbs) (G.neighborFinset w) := by
    intro u hu v hv huv
    by_contra hne
    have hu' : G.Adj u w := ((G.mem_neighborFinset w u).1 hu).symm
    have hv' : G.Adj w v := (G.mem_neighborFinset w v).1 hv
    apply hg u w v hu' hv' hne
    have : (((f u : ℤ) - f w).natAbs : ℤ) = (((f v : ℤ) - f w).natAbs : ℤ) := by
      exact_mod_cast huv
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at this
    exact this
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc, G.card_neighborFinset_eq_degree] at hcard
  have h1 := (hr w).2
  have h0 := (hr w).1
  omega

theorem edition_thm :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (f : Fin n → ℕ),
      IsGracefulColoring G k f → ∀ w, G.degree w + 1 ≤ k) ∧
    (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 0 < n →
      G.IsRegularOfDegree r → (∃ k f, IsGracefulColoring G k f) →
      r + 1 ≤ gracefulChromaticNumber G) := by
  refine ⟨fun n G _ k f hf w => degree_bound G k f hf w, ?_⟩
  intro n r G _ hn hreg hex
  have hmem := Nat.sInf_mem (s := {k | ∃ f : Fin n → ℕ, IsGracefulColoring G k f}) hex
  obtain ⟨f, hf⟩ := hmem
  have := degree_bound G _ f hf ⟨0, hn⟩
  rw [hreg ⟨0, hn⟩] at this
  exact this

end Lane2GracefulC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_20032_c2.main := Lane2GracefulC2.edition_thm
