import OMAStatements.S_mo_295369_c2

open scoped ContinuousMap
open Set OMA.S_mo_295369_c2

namespace SeparationProof
variable {X : Type} [TopologicalSpace X]

def ones (f : C(X, Bool)) := f ⁻¹' {true}

lemma cl (f : C(X, Bool)) : IsClopen (ones f) :=
  (continuous_bool_rng true).mp f.continuous

lemma realize {A : Set X} (h : IsClopen A) : ∃ f : C(X, Bool), ones f = A := by
  classical
  let g := fun x => decide (x ∈ A)
  have e : g ⁻¹' {true} = A := by ext x; simp [g]
  exact ⟨⟨g, (continuous_bool_rng true).mpr (e.symm ▸ h : IsClopen (g ⁻¹' {true}))⟩, e⟩

def box (p : Set X × Set X) : Set C(X, Bool) := {f | Separates (ones f) p}

lemma boxOpen {p : Set X × Set X} (hp : Admissible p) : IsOpen (box p) := by
  change IsOpen ({f : C(X, Bool) | MapsTo f p.1 {true}} ∩
    {f : C(X, Bool) | MapsTo f p.2 ({true}ᶜ : Set Bool)})
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hp.1 (isOpen_discrete _)).inter
    (ContinuousMap.isOpen_setOfPred_mapsTo hp.2.1 (isOpen_discrete _))

lemma inhabitedBox {p : Set X × Set X} (hp : Admissible p) : (box p).Nonempty := by
  obtain ⟨A,hA,ha⟩ := hp.2.2
  obtain ⟨f,rfl⟩ := realize hA
  exact ⟨f,ha⟩

lemma refineBox {U : Set C(X, Bool)} (ho : IsOpen U) {f} (hf : f ∈ U) :
    ∃ p, Admissible p ∧ f ∈ box p ∧ box p ⊆ U := by
  obtain ⟨S,fin,hS,sub⟩ := ContinuousMap.mem_nhds_iff.mp (ho.mem_nhds hf)
  let K := ⋃ z ∈ S, z.1
  have hk : IsCompact K := fin.isCompact_biUnion fun z hz => (hS z.1 z.2 hz).1
  let p := (K ∩ ones f, K ∩ (ones f)ᶜ)
  have sep : Separates (ones f) p := ⟨inter_subset_right, inter_subset_right⟩
  refine ⟨p, ⟨hk.inter_right (cl f).isClosed, hk.inter_right (cl f).compl.isClosed,
    ones f, cl f, sep⟩, sep, ?_⟩
  intro g hg
  apply sub
  intro L V hLV x hx
  have hK : x ∈ K := mem_biUnion hLV hx
  have eq : g x = f x := by
    by_cases h : f x = true
    · exact (show g x = true from hg.1 ⟨hK,h⟩).trans h.symm
    · have h' : g x ≠ true := hg.2 ⟨hK,h⟩
      exact (Bool.eq_false_iff.mpr h').trans (Bool.eq_false_iff.mpr h).symm
  rw [eq]
  exact (hS L V hLV).2.2 hx

end SeparationProof
open SeparationProof

theorem OMA.solution : type_of% @OMA.S_mo_295369_c2.main := by
  intro X t
  constructor
  · intro h F valid compat q hq
    let U := fun n => ⋃ p ∈ F n, box p
    have ho : ∀ n, IsOpen (U n) := fun n =>
      isOpen_biUnion fun p hp => boxOpen (valid n p hp)
    have hd : ∀ n, Dense (U n) := by
      intro n
      apply dense_iff_inter_open.mpr
      rintro V hv ⟨f,hf⟩
      obtain ⟨r,hr,_,sub⟩ := refineBox hv hf
      obtain ⟨p,hp,A,ha,ar,ap⟩ := compat n r hr
      obtain ⟨g,rfl⟩ := realize ha
      exact ⟨g,sub ar,mem_biUnion hp ap⟩
    obtain ⟨f,hf,hU⟩ := dense_iff_inter_open.mp (h.baire_property U ho hd)
      (box q) (boxOpen hq) (inhabitedBox hq)
    refine ⟨ones f,cl f,hf,fun n => ?_⟩
    obtain ⟨p,hp,fp⟩ := mem_iUnion₂.mp (mem_iInter.mp hU n)
    exact ⟨p,hp,fp⟩
  · intro h
    constructor
    intro U ho hd
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨f,hf⟩
    obtain ⟨q,hq,_,sub⟩ := refineBox hv hf
    let F := fun n => {p : Set X × Set X | Admissible p ∧ box p ⊆ U n}
    have compat : ∀ n, ∀ r, Admissible r →
        ∃ p ∈ F n, ∃ A, IsClopen A ∧ Separates A r ∧ Separates A p := by
      intro n r hr
      obtain ⟨g,gr,gu⟩ := dense_iff_inter_open.mp (hd n) (box r) (boxOpen hr) (inhabitedBox hr)
      obtain ⟨p,hp,gp,sp⟩ := refineBox (ho n) gu
      exact ⟨p,⟨hp,sp⟩,ones g,cl g,gr,gp⟩
    obtain ⟨A,ha,aq,all⟩ := h F (fun _ _ hp => hp.1) compat q hq
    obtain ⟨g,rfl⟩ := realize ha
    refine ⟨g,sub aq,mem_iInter.mpr fun n => ?_⟩
    obtain ⟨p,hp,ap⟩ := all n
    exact hp.2 ap
