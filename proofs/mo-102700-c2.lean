import OMAStatements.S_mo_102700_c2
import Mathlib

open OMA.S_mo_102700_c2

/-- Tube lemma: the points all of whose fibre over `[0,1]` lies in an open set form an open set. -/
private lemma open_all {Z : Type*} [TopologicalSpace Z] {O : Set (Z × unitInterval)}
    (hO : IsOpen O) : IsOpen {z | ∀ t, (z, t) ∈ O} := by
  have h := isClosedMap_fst_of_compactSpace (X := Z) (Y := unitInterval) _ hO.isClosed_compl
  rw [← isClosed_compl_iff]
  convert h using 1
  ext z
  rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(z, t), ht, rfl⟩
  · rintro ⟨⟨_, t⟩, ht, rfl⟩
    exact ⟨t, ht⟩

private lemma equi {X : Type} [MetricSpace X] [CompactSpace X] (h : IsANR X) :
    LocallyEquiconnected X := by
  let i := kuratowskiEmbedding X
  have hi : Isometry i := kuratowskiEmbedding.isometry X
  obtain ⟨U, hU, hr, r, hc, hx⟩ := h _ i hi.isEmbedding
  let s : (X × X) × unitInterval → lp (fun _ : ℕ => ℝ) ⊤ := fun z =>
    (1 - (z.2 : ℝ)) • i z.1.1 + (z.2 : ℝ) • i z.1.2
  have hs : Continuous s := by
    have := hi.continuous
    fun_prop
  refine ⟨{w | ∀ t, (w, t) ∈ s ⁻¹' U}, open_all (hU.preimage hs), ?_, fun z => r (s (z.1.1, z.2)),
    ?_, ?_, ?_, ?_⟩
  · intro x t
    have : s ((x, x), t) = i x := by simp [s, ← add_smul]
    change s ((x, x), t) ∈ U
    rw [this]
    exact hr ⟨x, rfl⟩
  · exact hc.comp_continuous (hs.comp (by fun_prop)) fun z => z.1.2 z.2
  · intro w; simp [s, hx]
  · intro w; simp [s, hx]
  · rintro ⟨⟨x, y⟩, hw⟩ t hxy
    obtain rfl : x = y := hxy
    have : s ((x, x), t) = i x := by simp [s, ← add_smul]
    change r (s ((x, x), t)) = x
    rw [this, hx]

private lemma strict {X : Type} [MetricSpace X] (h : LocallyEquiconnected X) :
    LocallyStrictlyContractible X := by
  obtain ⟨W, hW, hd, H, hH, h0, h1, hp⟩ := h
  intro p U hU hpU
  let A : Set X := {x | (x, p) ∈ W}
  have hA : IsOpen A := hW.preimage (by fun_prop)
  let K : A × unitInterval → X := fun z => H (⟨(z.1, p), z.1.2⟩, z.2)
  have hK : Continuous K := hH.comp (by fun_prop)
  let B : Set A := {x | ∀ t, (x, t) ∈ K ⁻¹' U}
  have hB : IsOpen B := open_all (hU.preimage hK)
  have mem : ∀ x : (Subtype.val '' B : Set X), ∃ h : (x : X) ∈ A, (⟨x, h⟩ : A) ∈ B := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨y.2, hy⟩
  refine ⟨Subtype.val '' B, hA.isOpenMap_subtype_val _ hB, ?_, ?_,
    fun z => K (⟨z.1, (mem z.1).1⟩, z.2), hK.comp (by fun_prop), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨p, hd p⟩, fun t => ?_, rfl⟩
    change H (⟨(p, p), _⟩, t) ∈ U
    rw [hp _ _ rfl]
    exact hpU
  · rintro _ ⟨y, hy, rfl⟩
    have := hy 0
    change H (_, 0) ∈ U at this
    rwa [h0] at this
  · intro x; exact h0 _
  · intro x; exact h1 _
  · intro x t; exact (mem x).2 t
  · intro x t hx
    exact (hp _ t hx).trans hx

theorem OMA.solution : type_of% @OMA.S_mo_102700_c2.main := by
  intro X _ _
  exact ⟨equi, strict⟩
