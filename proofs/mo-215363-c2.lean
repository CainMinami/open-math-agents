import OMAStatements.S_mo_215363_c2
import Mathlib

namespace P215363
open Cardinal Set TopologicalSpace Topology Filter OMA.S_mo_215363_c2

section general
variable {V : Type} [TopologicalSpace V]

lemma of_basis {κ : Cardinal.{0}} {B : Set (Set V)} (hB : IsTopologicalBasis B) (hκ : #B ≤ κ)
    (S : Set V) : DensityLE S κ := by
  classical
  let C : Set B := {b | (b.1 ∩ S).Nonempty}
  have hc : ∀ b : C, (b.1.1 ∩ S).Nonempty := fun b => b.2
  choose p hp using hc
  refine ⟨range p, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact (hp b).2
  · exact mk_range_le.trans ((mk_set_le C).trans hκ)
  · intro x hx
    rw [hB.mem_closure_iff]
    intro o ho hxo
    let b : C := ⟨⟨o, ho⟩, ⟨x, hxo, hx⟩⟩
    exact ⟨p b, (hp b).1, b, rfl⟩

lemma cellular {κ : Cardinal.{0}} (h : DensityLE (univ : Set V) κ) (𝒪 : Set (Set V))
    (h1 : ∀ O ∈ 𝒪, IsOpen O ∧ O.Nonempty) (h2 : 𝒪.PairwiseDisjoint id) : #𝒪 ≤ κ := by
  obtain ⟨E, -, hE, hd⟩ := h
  have hc : ∀ O : 𝒪, ∃ e : E, (e : V) ∈ O.1 := by
    intro O
    obtain ⟨ho, x, hx⟩ := h1 O.1 O.2
    obtain ⟨y, hy, hyE⟩ := mem_closure_iff.1 (hd (mem_univ x)) _ ho hx
    exact ⟨⟨y, hyE⟩, hy⟩
  choose p hp using hc
  refine (mk_le_of_injective (f := p) ?_).trans hE
  intro O P hOP
  by_contra hne
  have := h2 O.2 P.2 (fun h => hne (Subtype.ext h))
  exact Set.disjoint_left.1 this (hp O) (hOP ▸ hp P)

lemma basis_of [AddCommGroup V] [IsTopologicalAddGroup V] [FirstCountableTopology V]
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (h : DensityLE (univ : Set V) κ) :
    ∃ B : Set (Set V), IsTopologicalBasis B ∧ #B ≤ κ := by
  obtain ⟨E, -, hE, hd⟩ := h
  obtain ⟨U, hU⟩ := (𝓝 (0 : V)).exists_antitone_basis
  let b : E × ℕ → Set V := fun q => {y | y - q.1 ∈ interior (U q.2)}
  refine ⟨range b, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact isOpen_interior.preimage (continuous_id.sub continuous_const)
    · intro x O hx hO
      have hc : Tendsto (fun q : V × V => x + q.1 - q.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 x) := by
        have : Continuous (fun q : V × V => x + q.1 - q.2) := by fun_prop
        have h := this.tendsto (0, 0)
        rw [nhds_prod_eq] at h
        simpa using h
      obtain ⟨n, -, hn⟩ := (hU.toHasBasis.prod_self).mem_iff.1 (hc (hO.mem_nhds hx))
      have h0 : (0 : V) ∈ interior (U n) := mem_interior_iff_mem_nhds.2 (hU.mem n)
      have hop : IsOpen {d : V | x - d ∈ interior (U n)} :=
        isOpen_interior.preimage (continuous_const.sub continuous_id)
      obtain ⟨d, hd1, hdE⟩ := mem_closure_iff.1 (hd (mem_univ x)) _ hop (by simpa using h0)
      refine ⟨_, ⟨(⟨d, hdE⟩, n), rfl⟩, hd1, ?_⟩
      intro y hy
      have hy' : y - d ∈ interior (U n) := hy
      have := hn (show (y - d, x - d) ∈ U n ×ˢ U n from ⟨interior_subset hy', interior_subset hd1⟩)
      have h2 : x + (y - d) - (x - d) ∈ O := this
      have h3 : x + (y - d) - (x - d) = y := by abel
      rwa [h3] at h2
  · refine mk_range_le.trans ?_
    rw [mk_prod, lift_id, lift_id, mk_nat]
    exact mul_le_of_le hκ hE hκ

end general

/-! ### the product ℝ^ℝ -/

noncomputable def ratPoly (q : Σ n : ℕ, (Fin n → ℚ)) : ℝ → ℝ :=
  fun x => ∑ k : Fin q.1, (q.2 k : ℝ) * x ^ (k : ℕ)

lemma dense_pi : DensityLE (univ : Set (ℝ → ℝ)) ℵ₀ := by
  classical
  refine ⟨range ratPoly, subset_univ _, ?_, ?_⟩
  · exact (countable_range ratPoly).le_aleph0
  · intro f _
    rw [mem_closure_iff]
    intro o ho hf
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 ho f hf
    let P : Polynomial ℝ := Lagrange.interpolate I id f
    have hP : ∀ i ∈ I, P.eval i = f i := fun i hi =>
      Lagrange.eval_interpolate_at_node (v := id) f (injOn_id _) hi
    let n := P.natDegree + 1
    let O : Set (Fin n → ℝ) := ⋂ i ∈ I, {c | ∑ k : Fin n, c k * i ^ (k : ℕ) ∈ u i}
    have hO : IsOpen O := by
      refine isOpen_biInter_finset fun i hi => (hu i hi).1.preimage ?_
      fun_prop
    have hne : O.Nonempty := by
      refine ⟨fun k => P.coeff k, mem_iInter₂.2 fun i hi => ?_⟩
      have h1 : ∑ k : Fin n, P.coeff k * i ^ (k : ℕ) = f i := by
        rw [← hP i hi, Polynomial.eval_eq_sum_range,
          Fin.sum_univ_eq_sum_range (fun k => P.coeff k * i ^ k) n]
      show ∑ k : Fin n, P.coeff k * i ^ (k : ℕ) ∈ u i
      rw [h1]; exact (hu i hi).2
    have hdense : DenseRange (fun c : Fin n → ℚ => fun k => (c k : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    obtain ⟨c, hc⟩ := hdense.exists_mem_open hO hne
    refine ⟨ratPoly ⟨n, c⟩, hI ?_, ⟨n, c⟩, rfl⟩
    intro i hi
    exact mem_iInter₂.1 hc i hi

def ctbl : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | (Function.support f).Countable}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg => (hf.union hg).mono (Function.support_add f g)
  smul_mem' := fun c f hf => hf.mono (Function.support_const_smul_subset c f)

lemma not_sep : ¬ DensityLE (ctbl : Set (ℝ → ℝ)) ℵ₀ := by
  classical
  rintro ⟨E, hEW, hE, hd⟩
  have hE' : E.Countable := le_aleph0_iff_set_countable.1 hE
  have hA : (⋃ e ∈ E, Function.support e).Countable := hE'.biUnion fun e he => hEW he
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ e ∈ E, Function.support e := by
    by_contra h
    push Not at h
    exact not_countable_univ (hA.mono fun x _ => h x)
  have hz : closure E ⊆ {f : ℝ → ℝ | f t = 0} := by
    refine closure_minimal (fun e he => ?_) (isClosed_eq (continuous_apply t) continuous_const)
    by_contra hne
    exact ht (mem_iUnion₂.2 ⟨e, he, hne⟩)
  have h1 : (Pi.single t (1 : ℝ) : ℝ → ℝ) ∈ (ctbl : Set (ℝ → ℝ)) := by
    refine (countable_singleton t).mono ?_
    exact Pi.support_single_subset
  have h2 : (Pi.single t (1 : ℝ) : ℝ → ℝ) t = 0 := hz (hd h1)
  simp at h2

end P215363

open P215363 OMA.S_mo_215363_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215363_c2.main := by
  refine ⟨?_, dense_pi, ctbl, fun f => Iff.rfl, not_sep⟩
  intro V _ _ _ _ _ _ κ hκ
  refine ⟨⟨basis_of hκ, fun ⟨B, hB, h⟩ => of_basis hB h _⟩, fun h S => ?_, cellular⟩
  obtain ⟨B, hB, h'⟩ := basis_of hκ h
  exact of_basis hB h' S
