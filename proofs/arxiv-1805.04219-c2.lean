import OMAStatements.S_arxiv_1805_04219_c2
import Mathlib

namespace W01H

open OMA.S_arxiv_1805_04219_c2

theorem one {X : Type} [LinearOrder X] (h : Homogeneous X) (x y : X) :
    ∃ σ : X ≃o X, σ x = y := by
  obtain ⟨σ, hσ⟩ := h {x} (fun _ => y) (fun s t hst => by
    exfalso
    have hs := Finset.mem_singleton.mp s.2
    have ht := Finset.mem_singleton.mp t.2
    have : s = t := Subtype.ext (hs.trans ht.symm)
    exact (ne_of_lt hst) this)
  exact ⟨σ, hσ ⟨x, Finset.mem_singleton_self x⟩⟩

theorem two {X : Type} [LinearOrder X] (h : Homogeneous X) (a b c d : X) (hab : a < b)
    (hcd : c < d) : ∃ σ : X ≃o X, σ a = c ∧ σ b = d := by
  classical
  let f : ({a, b} : Finset X) → X := fun s => if s.1 = a then c else d
  have hf : StrictMono f := by
    intro s t hst
    have hs := Finset.mem_insert.mp s.2
    have ht := Finset.mem_insert.mp t.2
    rw [Finset.mem_singleton] at hs ht
    have hst' : s.1 < t.1 := hst
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · rw [hs, ht] at hst'; exact absurd hst' (lt_irrefl _)
    · simp only [f, hs, ht, if_pos rfl, if_neg (ne_of_gt hab)]; exact hcd
    · rw [hs, ht] at hst'; exact absurd (lt_trans hst' hab) (lt_irrefl _)
    · rw [hs, ht] at hst'; exact absurd hst' (lt_irrefl _)
  obtain ⟨σ, hσ⟩ := h _ f hf
  refine ⟨σ, ?_, ?_⟩
  · have := hσ ⟨a, by simp⟩
    simpa [f] using this
  · have := hσ ⟨b, by simp⟩
    simpa [f, ne_of_gt hab] using this

end W01H

open OMA.S_arxiv_1805_04219_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219_c2.main := by
  intro X _ _ h ⟨a, b, hab⟩
  haveI : Nonempty X := ⟨a⟩
  have noMax : ∀ m : X, ∃ d, m < d := by
    intro m
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc⟩ : ∃ c, c < m := by
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rcases lt_or_eq_of_le (hcon b) with h2 | h2
        · exact ⟨b, h2⟩
        · exact ⟨a, h2 ▸ h1⟩
      · rcases lt_or_eq_of_le (hcon a) with h2 | h2
        · exact ⟨a, h2⟩
        · exact ⟨b, h2 ▸ h1⟩
    obtain ⟨σ, hσ⟩ := W01H.one h m c
    have h3 : σ (σ.symm m) = m := σ.apply_symm_apply m
    have h4 : σ (σ.symm m) ≤ σ m := σ.monotone (hcon _)
    rw [h3, hσ] at h4
    exact absurd (lt_of_le_of_lt h4 hc) (lt_irrefl _)
  have noMin : ∀ m : X, ∃ d, d < m := by
    intro m
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc⟩ := noMax m
    obtain ⟨σ, hσ⟩ := W01H.one h m c
    have h3 : σ (σ.symm m) = m := σ.apply_symm_apply m
    have h4 : σ m ≤ σ (σ.symm m) := σ.monotone (hcon _)
    rw [h3, hσ] at h4
    exact absurd (lt_of_le_of_lt h4 hc) (lt_irrefl _)
  haveI : NoMaxOrder X := ⟨noMax⟩
  haveI : NoMinOrder X := ⟨noMin⟩
  haveI : DenselyOrdered X := by
    constructor
    intro p q hpq
    by_contra hcon
    push_neg at hcon
    obtain ⟨d, hd⟩ := noMax q
    obtain ⟨σ, hσp, hσq⟩ := W01H.two h p q p d hpq (hpq.trans hd)
    have e1 : σ.symm p = p := σ.symm_apply_eq.mpr hσp.symm
    have e2 : σ.symm d = q := σ.symm_apply_eq.mpr hσq.symm
    have l1 : σ.symm p < σ.symm q := σ.symm.strictMono hpq
    have l2 : σ.symm q < σ.symm d := σ.symm.strictMono hd
    rw [e1] at l1
    rw [e2] at l2
    exact absurd (hcon _ l1) (not_le.mpr l2)
  exact Order.iso_of_countable_dense X ℚ
