import OMAStatements.S_arxiv_2408_05489_c2
import Mathlib

/-
Route: Burnside's lemma for `S_k` acting on `Fin k → Fin a` by `(π • f) i = f (π⁻¹ i)`; the fixed points of
`π` are the closure colorings. The orbits are in bijection with `Sym (Fin a) k` (multisets of size `k`)
by `f ↦ f(univ)`: permuting the argument keeps the multiset, equal multisets have fibres of equal sizes
and `Equiv.ofFiberEquiv` gives the permutation, and every multiset is the image of the function listing
it. Stars and bars (`Sym.card_sym_eq_choose`) counts `Sym (Fin a) k`.
-/

namespace K2_arxiv_2408_05489

open OMA.S_arxiv_2408_05489_c2 MulAction

/-- `S_k` acts on colorings by `(π • f) i = f (π⁻¹ i)`. -/
noncomputable instance instPermArrow (a k : ℕ) : MulAction (Equiv.Perm (Fin k)) (Fin k → Fin a) :=
  arrowAction

noncomputable def toSym (a k : ℕ) (f : Fin k → Fin a) : Sym (Fin a) k :=
  ⟨Multiset.map f Finset.univ.val, by simp⟩

theorem toSym_smul (a k : ℕ) (π : Equiv.Perm (Fin k)) (f : Fin k → Fin a) :
    toSym a k (π • f) = toSym a k f := by
  apply Subtype.ext
  simp only [toSym]
  have h : (π • f) = f ∘ (π⁻¹ : Equiv.Perm (Fin k)) := rfl
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem toSym_inj (a k : ℕ) (f g : Fin k → Fin a) (h : toSym a k f = toSym a k g) :
    ∃ π : Equiv.Perm (Fin k), π • g = f := by
  have hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val :=
    congrArg Subtype.val h
  have hc : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    intro c
    have key : ∀ (h : Fin k → Fin a), (Finset.univ.filter (fun i => h i = c)).card =
        Multiset.count c (Multiset.map h Finset.univ.val) := by
      intro h
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      apply Multiset.filter_congr
      intro x _
      exact eq_comm
    rw [Fintype.card_subtype, Fintype.card_subtype, key f, key g, hm]
  let e : ∀ c, {i // f i = c} ≃ {i // g i = c} := fun c => Fintype.equivOfCardEq (hc c)
  let σ : Fin k ≃ Fin k := Equiv.ofFiberEquiv e
  refine ⟨σ.symm, ?_⟩
  funext i
  change g ((σ.symm)⁻¹ i) = f i
  have : (σ.symm : Equiv.Perm (Fin k))⁻¹ = σ := by rfl
  rw [this]
  exact Equiv.ofFiberEquiv_map e i

theorem toSym_surj (a k : ℕ) (s : Sym (Fin a) k) : ∃ f, toSym a k f = s := by
  obtain ⟨m, hm⟩ := s
  let l := m.toList
  have hl : l.length = k := by simp [l, hm]
  refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
  apply Subtype.ext
  simp only [toSym]
  rw [Fin.univ_val_map]
  have : List.ofFn (fun i : Fin k => l.get (Fin.cast hl.symm i)) = l := by
    rw [← List.ofFn_congr hl (l.get)]
    exact List.ofFn_get l
  rw [this]
  simp [l]

theorem orbits_card (a k : ℕ) [Fintype (Quotient (orbitRel (Equiv.Perm (Fin k)) (Fin k → Fin a)))] :
    Fintype.card (Quotient (orbitRel (Equiv.Perm (Fin k)) (Fin k → Fin a))) =
      (a + k - 1).choose k := by
  let F : Quotient (orbitRel (Equiv.Perm (Fin k)) (Fin k → Fin a)) → Sym (Fin a) k :=
    Quotient.lift (toSym a k) (by
      intro f g hfg
      have hfg' : f ∈ orbit (Equiv.Perm (Fin k)) g := hfg
      obtain ⟨π, rfl⟩ := mem_orbit_iff.1 hfg'
      exact toSym_smul a k π g)
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with | h f => ?_
      induction y using Quotient.inductionOn with | h g => ?_
      apply Quotient.sound
      show f ∈ orbit (Equiv.Perm (Fin k)) g
      exact mem_orbit_iff.2 (toSym_inj a k f g hxy)
    · intro s
      obtain ⟨f, hf⟩ := toSym_surj a k s
      exact ⟨Quotient.mk _ f, hf⟩
  rw [Fintype.card_congr (Equiv.ofBijective F hF), Sym.card_sym_eq_choose, Fintype.card_fin]

theorem fixed_card (a k : ℕ) (π : Equiv.Perm (Fin k)) [Fintype (fixedBy (Fin k → Fin a) π)] :
    Fintype.card (fixedBy (Fin k → Fin a) π) = (closureColorings a k π).card := by
  unfold closureColorings
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  rw [mem_fixedBy]
  constructor
  · intro h i
    have := congrFun h (π i)
    change f ((π⁻¹ : Equiv.Perm (Fin k)) (π i)) = f (π i) at this
    simp at this
    exact this.symm
  · intro h
    funext i
    change f ((π⁻¹ : Equiv.Perm (Fin k)) i) = f i
    have := h ((π⁻¹ : Equiv.Perm (Fin k)) i)
    simp at this
    exact this.symm

theorem sum_eq (a k : ℕ) :
    (∑ π : Equiv.Perm (Fin k), (closureColorings a k π).card) = k.factorial * (a + k - 1).choose k := by
  classical
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin k)) (Fin k → Fin a)
  rw [Finset.sum_congr rfl (fun π _ => (fixed_card a k π).symm), hb, orbits_card,
    Fintype.card_perm, Fintype.card_fin, mul_comm]

end K2_arxiv_2408_05489

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_05489_c2.main := by
  intro a k
  refine ⟨K2_arxiv_2408_05489.sum_eq a k, ?_⟩
  rw [K2_arxiv_2408_05489.sum_eq 3 k]
  have h : 3 + k - 1 = k + 2 := by omega
  rw [h]
  have h2 : 2 * (k + 2).choose k = k ^ 2 + 3 * k + 2 := by
    rw [Nat.choose_symm_add, Nat.choose_two_right]
    have : (k + 2) * (k + 2 - 1) = (k + 2) * (k + 1) := by congr 1
    rw [this]
    have hdiv : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(m + 1) * (2 * m + 1), by subst hm; ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by subst hm; ring⟩
    rw [Nat.mul_div_cancel' hdiv]
    ring
  calc 2 * (k.factorial * (k + 2).choose k) = k.factorial * (2 * (k + 2).choose k) := by ring
    _ = _ := by rw [h2]
