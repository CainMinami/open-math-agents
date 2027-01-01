import FormalConjectures.Paper.WeaklyFirstCountable
import Mathlib

/-!
# Large weakly first countable compacta via separable traces and free sequences

Credit: @TheBeems. Source: Arhangel'skii, Selected Old Open Problems
in General Topology (2013), Problem 2.

H1 asks for coherent weak bases only on closures of countable sets,
plus an intersection test at cuts of omega-one sequences. H2 is a
general free sequence lemma, with both closures in the ambient space.
The construction in H1 is open. No continuum hypothesis is used.
-/

namespace OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R2

open Set WeaklyFirstCountable
open scoped Cardinal

/-- The same sets V restrict to weak bases on all the separable patches.
No global compactness or global openness criterion is assumed. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ 𝔠 < #X ∧
    (∀ f : (Cardinal.aleph.{0} 1).ord.ToType → X, ∃ i,
      (closure (f '' Iio i) ∩ closure (f '' Ici i)).Nonempty) ∧
    ∃ V : X → ℕ → Set X,
      (∀ x, Antitone (V x) ∧ ∀ n, x ∈ V x n) ∧
      ∀ C : Set X, C.Countable → IsCompact (closure C) ∧
        ∀ U : Set X,
          (∃ O : Set X, IsOpen O ∧ closure C ∩ U = closure C ∩ O) ↔
          ∀ x ∈ closure C ∩ U, ∃ n, closure C ∩ V x n ⊆ U

/-- A noncompact set containing the compact ambient closures of all
its countable subsets supports a free sequence of length omega one. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (S : Set X),
    (∀ C : Set X, C ⊆ S → C.Countable → IsCompact (closure C) ∧ closure C ⊆ S) →
    ¬ IsCompact S →
    ∃ f : (Cardinal.aleph.{0} 1).ord.ToType → X, (∀ i, f i ∈ S) ∧
      ∀ i, ¬ (closure (f '' Iio i) ∩ closure (f '' Ici i)).Nonempty

theorem main : H1 → H2 → type_of% @WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig := by
  classical
  rintro ⟨X, t, hsep, hsize, hcut, V, hv, hpatch⟩ hfree
  letI : TopologicalSpace X := t
  letI : T2Space X := hsep
  have compact_of_traces (S : Set X)
      (hs : ∀ C : Set X, C ⊆ S → C.Countable → closure C ⊆ S) :
      IsCompact S := by
    by_contra hn
    obtain ⟨f, _, hf⟩ := hfree X S
      (fun C hCS hc => ⟨(hpatch C hc).1, hs C hCS hc⟩) hn
    obtain ⟨i, hi⟩ := hcut f
    exact hf i hi
  have hu : IsCompact (univ : Set X) :=
    compact_of_traces univ (fun _ _ _ => subset_univ _)
  refine ⟨X, t, ⟨V, hv, ?_⟩, ⟨hu⟩, hsep, hsize⟩
  intro U
  constructor
  · intro ho x hx
    by_contra h
    have bad : ∀ n : ℕ, ∃ y, y ∈ V x n ∧ y ∉ U := by
      intro n
      by_contra! hn
      exact h ⟨n, fun y hy => hn y hy⟩
    choose y hy hyU using bad
    let C := insert x (range y)
    have hc : C.Countable := (countable_range y).insert x
    have ht := ((hpatch C hc).2 U).mp ⟨U, ho, rfl⟩
    obtain ⟨n, hn⟩ := ht x ⟨subset_closure (mem_insert x _), hx⟩
    have hmem : y n ∈ C := mem_insert_of_mem x (mem_range_self n)
    exact hyU n (hn ⟨subset_closure hmem, hy n⟩)
  · intro hs
    apply isClosed_compl_iff.mp
    apply IsCompact.isClosed
    apply compact_of_traces
    intro C hCU hc
    have localBasis : ∀ x ∈ closure C ∩ U, ∃ n, closure C ∩ V x n ⊆ U := by
      intro x hx
      obtain ⟨n, hn⟩ := hs x hx.2
      exact ⟨n, fun _ hy => hn hy.2⟩
    obtain ⟨O, ho, heq⟩ := ((hpatch C hc).2 U).mpr localBasis
    have hCO : C ⊆ Oᶜ := by
      intro x hx hxO
      have hmem : x ∈ closure C ∩ O := ⟨subset_closure hx, hxO⟩
      rw [← heq] at hmem
      exact hCU hx hmem.2
    intro x hx hxU
    have hmem : x ∈ closure C ∩ U := ⟨hx, hxU⟩
    rw [heq] at hmem
    exact closure_minimal hCO ho.isClosed_compl hx hmem.2

end OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R2
