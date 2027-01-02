import OMAStatements.S_arxiv_1902_09642_c2
import Mathlib

namespace W20JuliaIter

open Filter

theorem key {X : Type} [UniformSpace X] [CompactSpace X] (f : X → X) (hf : Continuous f)
    {m : ℕ} (hm : 0 < m) (U : Set X) :
    EquicontinuousOn (fun n : ℕ => f^[n]) U ↔ EquicontinuousOn (fun n : ℕ => (f^[m])^[n]) U := by
  constructor
  · intro h
    have := h.comp (fun k : ℕ => m * k)
    simpa [Function.comp_def, Function.iterate_mul] using this
  · intro h x hx V hV
    have hW : ∀ r : Fin m, ∀ᶠ y in nhdsWithin x U,
        ∀ k : ℕ, (f^[r] ((f^[m])^[k] x), f^[r] ((f^[m])^[k] y)) ∈ V := by
      intro r
      have huc : UniformContinuous (f^[(r : ℕ)]) :=
        CompactSpace.uniformContinuous_of_continuous (hf.iterate r)
      exact h x hx _ (huc hV)
    filter_upwards [Filter.eventually_all.2 hW] with y hy n
    have e : f^[n] = f^[n % m] ∘ (f^[m])^[n / m] := by
      rw [← Function.iterate_mul, ← Function.iterate_add]
      congr 1
      exact (Nat.mod_add_div n m).symm
    rw [e]
    exact hy ⟨n % m, Nat.mod_lt n hm⟩ (n / m)

open OMA.S_arxiv_1902_09642_c2 in
theorem julia_iter (f : Sphere → Sphere) (hf : Continuous f) {m : ℕ} (hm : 0 < m) :
    julia (f^[m]) = julia f := by
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  ext z
  simp only [julia, Set.mem_compl_iff, Set.mem_setOf_eq]
  apply not_congr
  constructor
  · rintro ⟨U, hU, hz, h⟩
    exact ⟨U, hU, hz, (key f hf hm U).2 h⟩
  · rintro ⟨U, hU, hz, h⟩
    exact ⟨U, hU, hz, (key f hf hm U).1 h⟩

end W20JuliaIter

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642_c2.main := by
  refine ⟨fun f m hf hm => W20JuliaIter.julia_iter f hf.1 hm, ?_⟩
  intro f g m n hf hg hm hn hfg
  rw [← W20JuliaIter.julia_iter f hf.1 hm, hfg, W20JuliaIter.julia_iter g hg.1 hn]
