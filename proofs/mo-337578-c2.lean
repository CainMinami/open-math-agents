import OMAStatements.S_mo_337578_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_mo_337578_c2
open scoped Function

noncomputable section
namespace MO337578
variable {X Y : Scheme.{0}}

set_option maxHeartbeats 800000 in
lemma compactSupport (P : ℕ → X.Modules) {U W : X.Opens}
    (s : ∀ d, Γ(P d, U)) (hs : SumSection P U s)
    (hW : W ≤ U) (hc : IsCompact (W : Set X)) :
    ∃ D : Finset ℕ, ∀ d, d ∉ D →
      (P d).presheaf.map (homOfLE hW).op (s d) = 0 := by
  classical
  choose V hV D hx hz using fun x : W => hs x.val (hW x.property)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun i => (V i : Set X))
    (fun i => (V i).isOpen) (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩, hx ⟨x,h⟩⟩)
  refine ⟨t.biUnion D, fun d hd => ?_⟩
  let A : t → X.Opens := fun i => W ⊓ V i.val
  have cov : W ≤ iSup A := by
    intro x h
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht h)
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩, h, hxi⟩
  let F : TopCat.Sheaf Ab X := ⟨_, (P d).isSheaf⟩
  refine F.eq_of_locally_eq' A W (fun i => homOfLE inf_le_left) cov _ _ ?_
  intro i
  have hdi : d ∉ D i.val := fun h => hd (Finset.mem_biUnion.mpr ⟨_, i.property, h⟩)
  let a : A i ⟶ W := homOfLE inf_le_left
  let b : A i ⟶ V i.val := homOfLE inf_le_right
  have eq : (homOfLE hW).op ≫ a.op = (homOfLE (hV i.val)).op ≫ b.op :=
    Subsingleton.elim _ _
  change (P d).presheaf.map a.op ((P d).presheaf.map (homOfLE hW).op (s d)) =
    (P d).presheaf.map a.op 0
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, eq, Functor.map_comp,
    ConcreteCategory.comp_apply, hz i.val d hdi]
  simp

lemma qc (f : X ⟶ Y) [QuasiCompact f] (P : ℕ → X.Modules) : Commutes f P := by
  intro U s
  constructor
  · intro hs x hx
    obtain ⟨V,hV,D,hy,h⟩ := hs (f x) hx
    exact ⟨f ⁻¹ᵁ V, f.preimage_mono hV, D, hy, h⟩
  · intro hs y hy
    obtain ⟨V,ha,hv,hle⟩ := exists_isAffineOpen_mem_and_subset hy
    obtain ⟨D,h⟩ := compactSupport P s hs (f.preimage_mono (show V ≤ U from hle))
      (f.isCompact_preimage ha.isCompact)
    exact ⟨V, hle, D, hv, h⟩

def trivialPowers (X : Scheme.{0}) : ℕ → X.Modules :=
  fun _ => SheafOfModules.unit X.ringCatSheaf

lemma frames (X : Scheme.{0}) : LinePowers (trivialPowers X) := by
  refine ⟨fun _ => ⊤, fun _ _ => (1 : Γ(X, ⊤)), fun _ => trivial, ?_, ?_⟩
  · intro d x V h
    change Function.Bijective (fun r : Γ(X, V) =>
      r * X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op 1)
    simp
    exact Function.bijective_id
  · intro x y V _ _ r
    let u : Γ(X, V) := X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op 1
    change u = r * u → ∀ d : ℕ, u = r ^ d * u
    have hu : u = 1 := map_one _
    simp only [hu, mul_one]
    rintro rfl d
    simp

lemma diagonal (V : ℕ → X.Opens) (cov : ⊤ ≤ iSup V)
    (disj : Pairwise (Disjoint on V)) (d : ℕ) :
    ∃ s : Γ(X, ⊤), ∀ i, X.presheaf.map (homOfLE (show V i ≤ ⊤ from le_top)).op s =
      if i = d then 1 else 0 := by
  let a : ∀ i, Γ(X, V i) := fun i => if i = d then 1 else 0
  have compat : TopCat.Presheaf.IsCompatible X.presheaf V a := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · have e : V i ⊓ V j = ⊥ := disjoint_iff.mp (disj h)
      have : Subsingleton Γ(X, V i ⊓ V j) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty e)
      exact Subsingleton.elim _ _
  exact (X.sheaf.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top) cov a compat).exists

set_option maxHeartbeats 800000 in
lemma fails [Subsingleton Y] (f : X ⟶ Y) (y : Y)
    (V : ℕ → X.Opens) (cov : ⊤ ≤ iSup V)
    (disj : Pairwise (Disjoint on V)) (ne : ∀ i, Nonempty (V i)) :
    ¬ Commutes f (trivialPowers X) := by
  choose s hs using diagonal V cov disj
  have loc : SumSection (trivialPowers X) ⊤ s := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cov hx)
    refine ⟨V i, le_top, {i}, hi, fun d hd => ?_⟩
    have h : i ≠ d := by
      intro e
      exact hd (Finset.mem_singleton.mpr e.symm)
    exact (hs d i).trans (if_neg h)
  intro h
  have pushed := (h ⊤ s).mpr loc
  obtain ⟨U,hU,D,hy,hz⟩ := pushed y trivial
  have hu : U = ⊤ := top_unique fun z _ => (Subsingleton.elim y z) ▸ hy
  subst U
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset D
  have zero := hz d hd
  change X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))) (s d) = 0 at zero
  rw [X.presheaf.map_id, ConcreteCategory.id_apply] at zero
  have hdiag := hs d d
  have := ne d
  rw [zero, map_zero, if_pos rfl] at hdiag
  exact zero_ne_one hdiag

end MO337578

open MO337578

theorem OMA.solution : type_of% @OMA.S_mo_337578_c2.main := by
  refine ⟨?_, fun X Y _ f _ P _ => qc f P⟩
  intro all
  let Y := Spec (.of ℚ)
  let g : ℕ → Scheme.{0} := fun _ => Y
  let f : (∐ g) ⟶ Y := Sigma.desc (fun _ => 𝟙 Y)
  let y : Y := Classical.choice (inferInstanceAs (Nonempty (Spec (.of ℚ))))
  let V := fun i => (Sigma.ι g i).opensRange
  have cov : ⊤ ≤ iSup V := by
    intro x _
    obtain ⟨⟨i,z⟩,rfl⟩ := (sigmaMk g).surjective x
    rw [sigmaMk_mk]
    exact Opens.mem_iSup.mpr ⟨i,z,rfl⟩
  have : Subsingleton Y := inferInstanceAs (Subsingleton (Spec (.of ℚ)))
  apply fails f y V cov (fun {i j} h => disjoint_opensRange_sigmaι g i j h)
    (fun i => ⟨⟨Sigma.ι g i y, y, rfl⟩⟩)
  exact all _ _ (inferInstanceAs (IsAffine (Spec (.of ℚ)))) f _ (frames _)

