import OMAReductions.R_arxiv_2306_10387_c2_R1

-- Reduction arxiv-2306.10387-c2.R1.H1.R1 of Projective and external saturation problem for posets
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @adavidzh
-- Credit: @Nocitule
-- Source: Dömötör Pálvölgyi and Balázs Patkós, arXiv:2306.10387, Conjecture 1.9

namespace OMA.R_arxiv_2306_10387_c2_R1_H1_R1
open OMA.S_arxiv_2306_10387_c2

/-- The subsingleton case: a one-element poset has external saturation
number `0`, witnessed by the empty family. -/
def H1 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], Subsingleton P →
    ∃ C : ℕ, ∀ n : ℕ,
      ∃ N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
        IsExternalSaturated P n F ∧ F.card ≤ C

/-- The remaining case: posets with at least two elements. -/
def H2 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], ¬ Subsingleton P →
    ∃ C : ℕ, ∀ n : ℕ,
      ∃ N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
        IsExternalSaturated P n F ∧ F.card ≤ C

theorem main : H1 → H2 → OMA.R_arxiv_2306_10387_c2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P _inst1 _inst2 _inst3 _hnonempty
  by_cases hc : Subsingleton P
  · exact @h1 P _inst1 _inst2 _inst3 hc
  · exact @h2 P _inst1 _inst2 _inst3 hc

/-- The subsingleton case holds with `C = 0` and the empty family: it
contains no copy of `P`, and adjoining any single set creates a copy of
the one-element poset via the constant order embedding. -/
theorem H1_holds : H1 := by
  intro P _inst1 _inst2 _inst3 hsub
  haveI := hsub
  refine ⟨0, fun n => ⟨n, le_rfl, ∅, ⟨∅, ?_, ?_, ?_, ?_⟩, by simp⟩⟩
  · exact Finset.disjoint_empty_left _
  · rintro ⟨f, hf⟩
    exact absurd (hf (Classical.arbitrary P)) (Finset.notMem_empty _)
  · intro B _hB _hnotin
    refine ⟨⟨⟨fun _ => ∅ ∪ B, fun a b _ => Subsingleton.elim a b⟩, ?_⟩,
      fun _ => Finset.mem_insert_self _ _⟩
    intro a b
    constructor
    · intro _
      rw [Subsingleton.elim a b]
    · intro _
      exact le_rfl
  · intro X hX
    exact absurd hX (Finset.notMem_empty X)

end OMA.R_arxiv_2306_10387_c2_R1_H1_R1
