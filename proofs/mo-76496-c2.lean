import OMAStatements.S_mo_76496_c2
import Mathlib

namespace PfMO76496
open OMA.S_mo_76496_c2

/-- The ideal of sets outside an ultrafilter. -/
def outIdeal {X : Type} (U : Ultrafilter X) : Ideal (AsBoolRing (Set X)) where
  carrier := {s | ofBoolRing s ∉ U}
  zero_mem' := U.empty_notMem
  add_mem' := fun {a b} ha hb h => by
    have h2 : ofBoolRing a ∪ ofBoolRing b ∈ U := Filter.mem_of_superset h (by
      rintro x (hx | hx)
      · exact Or.inl hx.1
      · exact Or.inr hx.1)
    rcases Ultrafilter.union_mem_iff.1 h2 with h | h
    · exact ha h
    · exact hb h
  smul_mem' := fun _ _ ha h => ha (Filter.mem_of_superset h (fun _ hx => hx.2))

lemma mem_out {X : Type} (U : Ultrafilter X) (s : AsBoolRing (Set X)) :
    s ∈ outIdeal U ↔ ofBoolRing s ∉ U := Iff.rfl

lemma mem_fin {X : Type} (s : AsBoolRing (Set X)) :
    s ∈ finIdeal X ↔ (ofBoolRing s).Finite := Iff.rfl

lemma out_prime {X : Type} (U : Ultrafilter X) : (outIdeal U).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : AsBoolRing (Set X)) ∈ outIdeal U := by rw [h]; trivial
    exact h1 Filter.univ_mem
  · intro a b hab
    by_contra hc
    push Not at hc
    have ha : ofBoolRing a ∈ U := by simpa [mem_out] using hc.1
    have hb : ofBoolRing b ∈ U := by simpa [mem_out] using hc.2
    exact hab (Filter.inter_mem ha hb)

lemma fin_le {X : Type} (U : Ultrafilter X) (hU : ∀ x : X, {x} ∉ U) :
    finIdeal X ≤ outIdeal U := by
  intro s hs h
  obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
  apply hU x
  rw [hx]
  exact Set.mem_singleton x

lemma exP {X : Type} (U : {U : Ultrafilter X // ∀ x : X, {x} ∉ U}) :
    ∃ P : PrimeSpectrum (PowModFin X), ∀ s : Set X, cls s ∈ P.asIdeal ↔ s ∉ U.1 := by
  haveI := out_prime U.1
  refine ⟨⟨RingHom.ker (Ideal.Quotient.factor (fin_le U.1 U.2)), RingHom.ker_isPrime _⟩, ?_⟩
  intro s
  change Ideal.Quotient.factor (fin_le U.1 U.2) (Ideal.Quotient.mk _ (toBoolRing s)) = 0 ↔ _
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

lemma cls_inter {X : Type} (s t : Set X) : cls (s ∩ t) = cls s * cls t := rfl

lemma cls_add_compl {X : Type} (s : Set X) : cls s + cls sᶜ = 1 := by
  have : toBoolRing s + toBoolRing sᶜ = (1 : AsBoolRing (Set X)) := by
    change symmDiff s sᶜ = Set.univ
    simp
  exact congrArg (Ideal.Quotient.mk (finIdeal X)) this

lemma exU {X : Type} (P : PrimeSpectrum (PowModFin X)) :
    ∃ U : {U : Ultrafilter X // ∀ x : X, {x} ∉ U}, ∀ s : Set X, cls s ∈ P.asIdeal ↔ s ∉ U.1 := by
  have hP := P.isPrime
  have h1 : (1 : PowModFin X) ∉ P.asIdeal := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  let F : Filter X :=
    { sets := {s | cls s ∉ P.asIdeal}
      univ_sets := h1
      sets_of_superset := by
        intro s t hs hst ht
        apply hs
        have : cls s = cls s * cls t := by rw [← cls_inter, Set.inter_eq_left.2 hst]
        rw [this]
        exact P.asIdeal.mul_mem_left _ ht
      inter_sets := by
        intro s t hs ht h
        rcases hP.mem_or_mem (show cls s * cls t ∈ P.asIdeal from h) with h | h
        · exact hs h
        · exact ht h }
  have hF : ∀ s, s ∈ F ↔ cls s ∉ P.asIdeal := fun _ => Iff.rfl
  have hc : ∀ s, sᶜ ∉ F ↔ s ∈ F := by
    intro s
    rw [hF, hF, not_not]
    constructor
    · intro h h'
      apply h1
      rw [← cls_add_compl s]
      exact P.asIdeal.add_mem h' h
    · intro h
      have h0 : cls s * cls sᶜ ∈ P.asIdeal := by
        rw [← cls_inter, Set.inter_compl_self]
        have : cls (∅ : Set X) = 0 := map_zero (Ideal.Quotient.mk (finIdeal X))
        rw [this]; exact P.asIdeal.zero_mem
      exact (hP.mem_or_mem h0).resolve_left h
  refine ⟨⟨Ultrafilter.ofComplNotMemIff F hc, ?_⟩, ?_⟩
  · intro x hx
    apply (hF {x}).1 hx
    have : cls ({x} : Set X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Set.finite_singleton x)
    rw [this]; exact P.asIdeal.zero_mem
  · intro s
    change _ ↔ ¬ (cls s ∉ P.asIdeal)
    rw [not_not]

end PfMO76496

open OMA.S_mo_76496_c2 PfMO76496 in
theorem OMA.solution : type_of% @OMA.S_mo_76496_c2.main := by
  intro X
  constructor
  · rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.eq_top_iff_one, mem_fin]
    change ¬ (Set.univ : Set X).Finite ↔ _
    rw [Set.finite_univ_iff, not_finite_iff_infinite]
  · choose f hf using @exP X
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
    · intro U V h
      apply Subtype.ext
      apply Ultrafilter.coe_injective
      ext s
      have h1 := hf U s
      rw [h, hf V s] at h1
      exact (not_iff_not.1 h1).symm
    · intro P
      obtain ⟨U, hU⟩ := exU P
      refine ⟨U, ?_⟩
      apply PrimeSpectrum.ext
      ext q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (hf U (ofBoolRing s)).trans (hU (ofBoolRing s)).symm
