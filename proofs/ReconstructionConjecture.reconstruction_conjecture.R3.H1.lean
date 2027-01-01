import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R3
import Mathlib.Tactic

-- Proof of ReconstructionConjecture.reconstruction_conjecture.R3.H1:
-- Bondy-Hemminger no-consecutive-degrees reconstructibility theorem.

open SimpleGraph Finset
open scoped Classical

private lemma iso_degree_h1 {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (v : A) :
    G.degree v = H.degree (f v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x _ y _ hxy
    exact f.injective hxy
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_neighborFinset]
    have h1 : H.Adj (f v) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private lemma induce_compl_degree_h1 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (u : ({v}ᶜ : Set (Fin n))) :
    (G.induce {v}ᶜ).degree u + (if G.Adj v u.1 then 1 else 0) = G.degree u.1 := by
  have hcard : (G.induce {v}ᶜ).degree u = ((G.neighborFinset u.1).erase v).card := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_erase, mem_neighborFinset]
      exact ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw.2
  rw [hcard]
  by_cases hvu : G.Adj v u.1
  · have hvmem : v ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 v).mpr hvu.symm
    rw [if_pos hvu]
    exact Finset.card_erase_add_one hvmem
  · have hvnot : v ∉ G.neighborFinset u.1 := fun h => hvu ((mem_neighborFinset G u.1 v).mp h).symm
    rw [if_neg hvu, add_zero, Finset.erase_eq_of_notMem hvnot]
    rfl

private lemma adj_iff_card_deg_not_mem {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hgap : ∀ u w : Fin n, G.degree u + 1 ≠ G.degree w)
    (u : ({v}ᶜ : Set (Fin n))) :
    G.Adj v u.1 ↔ ∀ w : Fin n, G.degree w ≠ (G.induce {v}ᶜ).degree u := by
  have hdeg := induce_compl_degree_h1 G v u
  constructor
  · intro hadj w hw
    rw [if_pos hadj] at hdeg
    exact hgap w u.1 (by omega)
  · intro hforall
    by_contra hnot
    rw [if_neg hnot, add_zero] at hdeg
    exact hforall u.1 hdeg.symm

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3.H1 := by
  intro n G H hn hdeck hdeg hgap
  let v₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨f⟩ := hdeck v₀
  have hgapH : ∀ u w : Fin n, H.degree u + 1 ≠ H.degree w := by
    intro u w
    rw [← hdeg u, ← hdeg w]
    exact hgap u w
  let toFun : Fin n → Fin n := fun x => if h : x = v₀ then v₀ else (f ⟨x, h⟩).1
  let invFun : Fin n → Fin n := fun y => if h : y = v₀ then v₀ else (f.symm ⟨y, h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x = v₀
    · simp [toFun, invFun, hx]
    · have hne : (f ⟨x, hx⟩).1 ≠ v₀ := (f ⟨x, hx⟩).2
      simp only [toFun, invFun, hx, ↓reduceDIte, hne]
      have h1 : (⟨(f ⟨x, hx⟩).1, hne⟩ : ({v₀}ᶜ : Set (Fin n))) = f ⟨x, hx⟩ := by
        apply Subtype.ext; rfl
      rw [h1, f.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y = v₀
    · simp [toFun, invFun, hy]
    · have hne : (f.symm ⟨y, hy⟩).1 ≠ v₀ := (f.symm ⟨y, hy⟩).2
      simp only [toFun, invFun, hy, ↓reduceDIte, hne]
      have h1 : (⟨(f.symm ⟨y, hy⟩).1, hne⟩ : ({v₀}ᶜ : Set (Fin n))) = f.symm ⟨y, hy⟩ := by
        apply Subtype.ext; rfl
      rw [h1, f.apply_symm_apply]
  have hadj_v0 : ∀ u : ({v₀}ᶜ : Set (Fin n)), G.Adj v₀ u.1 ↔ H.Adj v₀ (f u).1 := by
    intro u
    rw [adj_iff_card_deg_not_mem G v₀ hgap u, adj_iff_card_deg_not_mem H v₀ hgapH (f u)]
    have hfd : (G.induce {v₀}ᶜ).degree u = (H.induce {v₀}ᶜ).degree (f u) := by
      convert iso_degree_h1 (G.induce {v₀}ᶜ) (H.induce {v₀}ᶜ) f u
    constructor <;> intro h w
    · have hw := h w; have hdw := hdeg w; omega
    · have hw := h w; have hdw := hdeg w; omega
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩⟩
  intro a b
  change H.Adj (toFun a) (toFun b) ↔ G.Adj a b
  by_cases ha : a = v₀
  · rw [ha]
    have hta : toFun v₀ = v₀ := by simp [toFun]
    rw [hta]
    by_cases hb : b = v₀
    · rw [hb, hta]
      exact iff_of_false (fun h => H.ne_of_adj h rfl) (fun h => G.ne_of_adj h rfl)
    · have htb : toFun b = (f ⟨b, hb⟩).1 := by simp [toFun, hb]
      rw [htb]
      exact (hadj_v0 ⟨b, hb⟩).symm
  · by_cases hb : b = v₀
    · rw [hb]
      have hta : toFun a = (f ⟨a, ha⟩).1 := by simp [toFun, ha]
      have htb : toFun v₀ = v₀ := by simp [toFun]
      rw [hta, htb]
      constructor
      · intro h; exact ((hadj_v0 ⟨a, ha⟩).mpr h.symm).symm
      · intro h; exact ((hadj_v0 ⟨a, ha⟩).mp h.symm).symm
    · have hta : toFun a = (f ⟨a, ha⟩).1 := by simp [toFun, ha]
      have htb : toFun b = (f ⟨b, hb⟩).1 := by simp [toFun, hb]
      rw [hta, htb]
      exact f.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
