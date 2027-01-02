import OMAStatements.S_mo_509819_c2
import Mathlib

open Polynomial OMA.S_mo_509819_c2

namespace P509819

variable {R : Type} [CommRing R]

def Good (G : Set R[X]) (d : ℕ) (h : R[X] →₀ R[X]) : Prop :=
  ∀ g ∈ h.support, g ∈ G ∧ (h g).natDegree + g.natDegree ≤ d

theorem Good.add {G : Set R[X]} {d : ℕ} {h k : R[X] →₀ R[X]} (hh : Good G d h) (hk : Good G d k) :
    Good G d (h + k) := by
  classical
  intro g hg
  by_cases h1 : g ∈ h.support
  · by_cases h2 : g ∈ k.support
    · refine ⟨(hh g h1).1, ?_⟩
      have a := (hh g h1).2
      have b := (hk g h2).2
      have c := natDegree_add_le (h g) (k g)
      rw [Finsupp.add_apply]
      omega
    · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 h2, add_zero]
      exact hh g h1
  · by_cases h2 : g ∈ k.support
    · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 h1, zero_add]
      exact hk g h2
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.notMem_support_iff.1 h1,
        Finsupp.notMem_support_iff.1 h2, add_zero] at hg
      exact absurd rfl hg

noncomputable def ev (h : R[X] →₀ R[X]) : R[X] := h.sum fun g q => q * g

theorem ev_add (h k : R[X] →₀ R[X]) : ev (h + k) = ev h + ev k := by
  classical
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem ev_deg {G : Set R[X]} {d : ℕ} {h : R[X] →₀ R[X]} (hh : Good G d h) :
    (ev h).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun g hg => natDegree_mul_le.trans (hh g hg).2

theorem ev_mem {G : Set R[X]} {d : ℕ} {h : R[X] →₀ R[X]} (hh : Good G d h) :
    ev h ∈ Ideal.span G :=
  Ideal.sum_mem _ fun g hg => Ideal.mul_mem_left _ _ (Ideal.subset_span (hh g hg).1)

/-- Combinations of leading coefficients lift to combinations of polynomials. -/
theorem lift (G : Set R[X]) (d : ℕ) (c : R)
    (hc : c ∈ Ideal.span (leadingCoeff '' {g ∈ G | g.natDegree ≤ d})) :
    ∃ h, Good G d h ∧ (ev h).coeff d = c := by
  classical
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, ⟨hg, hd⟩, rfl⟩ := hx
    refine ⟨Finsupp.single g (X ^ (d - g.natDegree)), ?_, ?_⟩
    · intro k hk
      have hk' : k = g := by
        have := Finsupp.support_single_subset hk
        simpa using this
      subst hk'
      refine ⟨hg, ?_⟩
      rw [Finsupp.single_eq_same]
      have := natDegree_X_pow_le (R := R) (d - k.natDegree)
      omega
    · rw [ev, Finsupp.sum_single_index (zero_mul _), coeff_X_pow_mul', if_pos (Nat.sub_le _ _),
        Nat.sub_sub_self hd]
      rfl
  | zero => exact ⟨0, fun g hg => by simp at hg, by simp [ev]⟩
  | add x y _ _ hx hy =>
    obtain ⟨h, h1, h2⟩ := hx
    obtain ⟨k, k1, k2⟩ := hy
    exact ⟨h + k, h1.add k1, by rw [ev_add, coeff_add, h2, k2]⟩
  | smul a x _ hx =>
    obtain ⟨h, h1, h2⟩ := hx
    refine ⟨h.mapRange (fun q => C a * q) (mul_zero _), ?_, ?_⟩
    · intro g hg
      have hg' : g ∈ h.support := Finsupp.support_mapRange hg
      refine ⟨(h1 g hg').1, ?_⟩
      rw [Finsupp.mapRange_apply]
      have := natDegree_C_mul_le a (h g)
      have := (h1 g hg').2
      omega
    · have : ev (h.mapRange (fun q => C a * q) (mul_zero _)) = C a * ev h := by
        rw [ev, Finsupp.sum_mapRange_index (fun _ => zero_mul _), ev, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [this, coeff_C_mul, h2, smul_eq_mul]

theorem one_three {I : Ideal R[X]} {G : Set R[X]} (hG : G ⊆ I) (H : IsHilbertBasis I G) :
    HasStandardRepresentations I G := by
  have key : ∀ n : ℕ, ∀ f ∈ I, f.natDegree = n → ∃ h, Good G n h ∧ f = ev h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf hn
      have h0 := H f hf
      rw [hn] at h0
      obtain ⟨h, h1, h2⟩ := lift G n _ h0
      have hmem : f - ev h ∈ I := I.sub_mem hf (Ideal.span_le.2 hG (ev_mem h1))
      have hdeg : (f - ev h).natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le hn.le (ev_deg h1))
      have hco : (f - ev h).coeff n = 0 := by
        rw [coeff_sub, h2, leadingCoeff, hn, sub_self]
      rcases hdeg.lt_or_eq with hlt | heq
      · obtain ⟨k, k1, k2⟩ := ih _ hlt _ hmem rfl
        refine ⟨h + k, h1.add fun g hg => ⟨(k1 g hg).1, (k1 g hg).2.trans hlt.le⟩, ?_⟩
        rw [ev_add, ← k2]; ring
      · have : f - ev h = 0 := by
          rw [← leadingCoeff_eq_zero, leadingCoeff, heq, hco]
        exact ⟨h, h1, sub_eq_zero.1 this⟩
  intro f hf
  exact key _ f hf rfl

theorem three_two {I : Ideal R[X]} {G : Set R[X]} (hG : G ⊆ I) (H : HasStandardRepresentations I G) :
    IsGroebnerBasis I G := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.image_mono hG))
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h, h1, h2⟩ := H f hf
  have e : leadTerm f = ∑ g ∈ h.support,
      monomial (f.natDegree - g.natDegree) ((h g).coeff (f.natDegree - g.natDegree)) * leadTerm g := by
    have e1 : f.leadingCoeff = ∑ g ∈ h.support, (h g * g).coeff f.natDegree := by
      have := congrArg (fun q => q.coeff f.natDegree) h2
      simp only [Finsupp.sum, finsetSum_coeff] at this
      exact this
    rw [leadTerm, e1, map_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hd := (h1 g hg).2
    rw [leadTerm, monomial_mul_monomial, Nat.sub_add_cancel (by omega)]
    congr 1
    have := coeff_mul_add_eq_of_natDegree_le (f := h g) (g := g) (df := f.natDegree - g.natDegree)
      (dg := g.natDegree) (by omega) le_rfl
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this
  rw [e]
  exact Ideal.sum_mem _ fun g hg =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, (h1 g hg).1, rfl⟩)

theorem two_one {I : Ideal R[X]} {G : Set R[X]} (H : IsGroebnerBasis I G) :
    IsHilbertBasis I G := by
  have key : ∀ p ∈ Ideal.span (leadTerm '' G), ∀ d : ℕ,
      p.coeff d ∈ Ideal.span (leadingCoeff '' {g ∈ G | g.natDegree ≤ d}) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      intro d
      rw [leadTerm, coeff_monomial]
      split_ifs with h
      · exact Ideal.subset_span ⟨g, ⟨hg, h.le⟩, rfl⟩
      · exact Ideal.zero_mem _
    | zero => intro d; simp
    | add x y _ _ hx hy => intro d; rw [coeff_add]; exact Ideal.add_mem _ (hx d) (hy d)
    | smul a x _ hx =>
      intro d
      rw [smul_eq_mul, coeff_mul]
      refine Ideal.sum_mem _ fun ij hij => Ideal.mul_mem_left _ _ ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      refine Ideal.span_mono (Set.image_mono ?_) (hx ij.2)
      intro g hg
      exact ⟨hg.1, hg.2.trans (by omega)⟩
  intro f hf
  have h1 : leadTerm f ∈ Ideal.span (leadTerm '' G) := by
    rw [← H]; exact Ideal.subset_span ⟨f, hf, rfl⟩
  have := key _ h1 f.natDegree
  rwa [leadTerm, coeff_monomial, if_pos rfl] at this

theorem gen {I : Ideal R[X]} {G : Set R[X]} (hG : G ⊆ I) (H : HasStandardRepresentations I G) :
    Ideal.span G = I := by
  refine le_antisymm (Ideal.span_le.2 hG) fun f hf => ?_
  obtain ⟨h, h1, h2⟩ := H f hf
  rw [h2]
  exact ev_mem (d := f.natDegree) h1

theorem example_not : ∃ G : Set ℚ[X], G.Finite ∧ ¬ IsGroebnerBasis (Ideal.span G) G := by
  refine ⟨{X, X + 1}, by simp, fun h => ?_⟩
  have h1 : (1 : ℚ[X]) ∈ Ideal.span ({X, X + 1} : Set ℚ[X]) := by
    have := Ideal.sub_mem _ (Ideal.subset_span (show (X + 1 : ℚ[X]) ∈ ({X, X + 1} : Set ℚ[X]) by simp))
      (Ideal.subset_span (show (X : ℚ[X]) ∈ ({X, X + 1} : Set ℚ[X]) by simp))
    simpa using this
  have h2 := two_one h 1 h1
  have h3 : {g ∈ ({X, X + 1} : Set ℚ[X]) | g.natDegree ≤ (1 : ℚ[X]).natDegree} = ∅ := by
    ext g
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨h4, h5⟩
    rw [natDegree_one] at h5
    rcases h4 with h4 | h4 <;> rw [h4] at h5
    · rw [natDegree_X] at h5; omega
    · have : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
      omega
  rw [h3] at h2
  simp at h2

theorem noeth : IsNoetherianRing R ↔
      ∀ I : Ideal R[X], ∃ G : Set R[X], G.Finite ∧ G ⊆ I ∧ IsGroebnerBasis I G := by
  constructor
  · intro _ I
    have hfg : (Ideal.span (leadTerm '' (I : Set R[X]))).FG := IsNoetherian.noetherian _
    obtain ⟨T, hT, hTs⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 hfg
    classical
    obtain ⟨G, hG, hGT⟩ := Finset.subset_set_image_iff.1 hT
    refine ⟨G, G.finite_toSet, hG, ?_⟩
    rw [IsGroebnerBasis, ← Finset.coe_image, hGT]
    exact hTs
  · intro H
    refine ⟨fun J => ?_⟩
    obtain ⟨G, hGf, hG, hB⟩ := H (Ideal.map C J)
    have hH := two_one hB
    have : J = Ideal.span (leadingCoeff '' G) := by
      refine le_antisymm (fun a ha => ?_) (Ideal.span_le.2 ?_)
      · have := hH (C a) (Ideal.mem_map_of_mem _ ha)
        rw [leadingCoeff_C] at this
        exact Ideal.span_mono (Set.image_mono fun g hg => hg.1) this
      · rintro _ ⟨g, hg, rfl⟩
        exact Ideal.mem_map_C_iff.1 (hG hg) _
    rw [this]
    exact Submodule.fg_span (hGf.image _)

end P509819

open P509819 in
theorem OMA.solution : type_of% @OMA.S_mo_509819_c2.main := by
  refine ⟨fun R _ I G hG => ⟨⟨fun h => three_two hG (one_three hG h), two_one⟩,
    ⟨fun h => one_three hG (two_one h), three_two hG⟩,
    fun h => gen hG (one_three hG (two_one h))⟩, example_not, fun R _ => noeth⟩
