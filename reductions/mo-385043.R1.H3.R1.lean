import OMAReductions.R_mo_385043_R1

-- Credit: @Qwert-ly

/-!
Choose a smallest finite lattice set generating every cone. H1 says that
a conical combination on a supporting face needs only terms on that face.
Thus deleting a redundant generator in one cone would work in every cone
containing it, by passing to their common face. This gives compatible
irredundant generators without choosing primitive normalizations.

H2 asks for the degree two class map from rational ray values that are
linear on each cone. H3 asks for invariant divisor classes in homology
whose only relations come from global forms. With nonprimitive generators
the divisor coordinates are scaled by the corresponding lattice lengths.

Completeness makes evaluation of global forms injective. On a nonsimplicial
cone a dependence forbids interpolating all coordinate indicators. Rank
nullity then gives a strict gap even with just the indicated one-sided
conditions on the two class maps.
-/

namespace OMA.R_mo_385043_R1_H3_R1

open OMA.S_mo_385043
open Module

private def points {d : ℕ} (σ : PointedCone ℝ (Fin d → ℝ))
    (S : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | x ∈ σ ∧ ∃ v ∈ S, castZ v = x}

private lemma finite_cover {d : ℕ} (F : CompleteFan d) :
    ∃ S : Finset (Fin d → ℤ), ∀ σ ∈ F.cones, PointedCone.hull ℝ (points σ S) = σ := by
  classical
  have h : ∀ σ : F.cones, ∃ T : Finset (Fin d → ℤ),
      σ.val = PointedCone.hull ℝ (castZ '' (T : Set (Fin d → ℤ))) :=
    fun σ => F.rationalPolyhedral σ.val σ.property
  choose T hT using h
  refine ⟨F.cones.attach.biUnion T, ?_⟩
  intro σ hσ
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · intro x hx
    exact hx.1
  let i : F.cones := ⟨σ, hσ⟩
  have he : σ = PointedCone.hull ℝ (castZ '' (T i : Set (Fin d → ℤ))) := hT i
  refine he.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hv⟩, rfl⟩
  rw [he]
  exact PointedCone.subset_hull ⟨v, hv, rfl⟩

private lemma ray_system {d : ℕ} (F : CompleteFan d)
    (face : ∀ (τ σ : PointedCone ℝ (Fin d → ℝ)), IsFace τ σ →
      ∀ s : Set (Fin d → ℝ), s ⊆ σ → ∀ x ∈ τ, x ∈ PointedCone.hull ℝ s →
        x ∈ PointedCone.hull ℝ (s ∩ (τ : Set (Fin d → ℝ)))) :
    ∃ S : Finset (Fin d → ℤ), ∀ σ ∈ F.cones,
      PointedCone.hull ℝ (points σ S) = σ ∧
      ∀ v ∈ S, castZ v ∈ σ → castZ v ∉ PointedCone.hull ℝ (points σ (S.erase v)) := by
  let generates := fun S : Finset (Fin d → ℤ) =>
    ∀ σ ∈ F.cones, PointedCone.hull ℝ (points σ S) = σ
  obtain ⟨S, hS, hmin⟩ := exists_minimalFor_of_wellFoundedLT generates Finset.card (finite_cover F)
  refine ⟨S, fun σ hσ => ⟨hS σ hσ, ?_⟩⟩
  intro v hv hσv hred
  have hlt := Finset.card_erase_lt_of_mem hv
  refine hlt.not_ge (hmin ?_ hlt.le)
  intro τ hτ
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · intro x hx
    exact hx.1
  refine (hS τ hτ).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨hτw, w, hw, rfl⟩
  by_cases he : w = v
  · subst w
    have hface := (F.interFace σ hσ τ hτ).1
    have hm := face (σ ⊓ τ) σ hface (points σ (S.erase v)) (fun _ hx => hx.1)
      (castZ v) ⟨hσv, hτw⟩ hred
    have hs : points σ (S.erase v) ∩ (↑(σ ⊓ τ) : Set (Fin d → ℝ)) ⊆
        points τ (S.erase v) := fun _ hx => ⟨hx.2.2, hx.1.2⟩
    have hsub : PointedCone.hull ℝ (points σ (S.erase v) ∩ (↑(σ ⊓ τ) : Set (Fin d → ℝ))) ≤
        PointedCone.hull ℝ (points τ (S.erase v)) := Submodule.span_mono hs
    exact hsub hm
  · exact PointedCone.subset_hull ⟨hτw, w, Finset.mem_erase.mpr ⟨he, hw⟩, rfl⟩

private noncomputable def evaluate {d : ℕ} (S : Finset (Fin d → ℤ)) :
    (Fin d → ℚ) →ₗ[ℚ] (S → ℚ) :=
  LinearMap.pi fun i : S => dotProductEquiv ℚ (Fin d) (fun j => (i.val j : ℚ))

private lemma eval_injective {d : ℕ} (F : CompleteFan d) (S : Finset (Fin d → ℤ))
    (hs : ∀ σ ∈ F.cones, PointedCone.hull ℝ (points σ S) = σ) :
    Function.Injective (evaluate S) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro m hm
  let u : Fin d → ℝ := fun j => (m j : ℝ)
  let L := dotProductEquiv ℝ (Fin d) u
  have hu : u = 0 := by
    apply dotProduct_eq_zero
    intro x
    obtain ⟨σ, hσ, hx⟩ := F.complete x
    have hz : Submodule.span ℝ (points σ S) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, v, hv, rfl⟩
      apply LinearMap.mem_ker.mpr
      change u ⬝ᵥ castZ v = 0
      rw [dotProduct_comm]
      have hv0 : (fun j => (v j : ℚ)) ⬝ᵥ m = 0 := congrFun hm ⟨v, hv⟩
      simpa only [dotProduct, castZ, u, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_zero] using congrArg (fun t : ℚ => (t : ℝ)) hv0
    have hmem : x ∈ PointedCone.hull ℝ (points σ S) := by
      rw [hs σ hσ]
      exact hx
    change L x = 0
    apply LinearMap.mem_ker.mp
    exact hz (PointedCone.hull_le_span ℝ (points σ S) hmem)
  funext j
  have hj : (m j : ℝ) = 0 := congrFun hu j
  exact Rat.cast_eq_zero.mp hj

private lemma independent_of_indicators {d : ℕ} (s : Set (Fin d → ℝ))
    (h : ∀ f : (Fin d → ℝ) → ℚ, ∃ L : Module.Dual ℝ (Fin d → ℝ),
      ∀ x ∈ s, L x = (f x : ℝ)) :
    LinearIndepOn ℝ id s := by
  classical
  change LinearIndependent ℝ (fun i : s => i.val)
  apply linearIndependent_iff'.mpr
  intro t c hc i hi
  obtain ⟨L, hL⟩ := h (fun x => if x = i.val then 1 else 0)
  have h1 : L i.val = 1 := by simp [hL _ i.property]
  have h0 : ∀ j : s, j ≠ i → L j.val = 0 := by
    intro j hj
    rw [hL _ j.property, if_neg (fun e => hj (Subtype.ext e)), Rat.cast_zero]
  have he := congrArg L hc
  rw [map_sum, Finset.sum_eq_single_of_mem i hi, map_smul, h1, smul_eq_mul, mul_one,
    map_zero] at he
  · exact he
  · intro j _ hj
    rw [map_smul, h0 j hj, smul_zero]

private lemma proper_values {d : ℕ} {σ : PointedCone ℝ (Fin d → ℝ)}
    {S : Finset (Fin d → ℤ)} (hs : PointedCone.hull ℝ (points σ S) = σ)
    (bad : ¬ σ.IsSimplicial) (P : Submodule ℚ (S → ℚ))
    (hp : ∀ a : P, ∃ L : Module.Dual ℝ (Fin d → ℝ),
      ∀ i : S, castZ i.val ∈ σ → L (castZ i.val) = (a.val i : ℝ)) :
    P ≠ ⊤ := by
  intro ht
  have hf : (points σ S).Finite :=
    (S.finite_toSet.image castZ).subset fun _ hx => hx.2
  apply bad
  refine ⟨points σ S, hf, independent_of_indicators _ ?_, hs⟩
  intro f
  let a : S → ℚ := fun i => f (castZ i.val)
  have ha : a ∈ P := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨L, hL⟩ := hp ⟨a, ha⟩
  refine ⟨L, ?_⟩
  rintro _ ⟨hx, v, hv, rfl⟩
  exact hL ⟨v, hv⟩ hx

private lemma positive_dim {d : ℕ} {σ : PointedCone ℝ (Fin d → ℝ)}
    (bad : ¬ σ.IsSimplicial) : 2 ≤ 2 * d := by
  cases d with
  | succ n => omega
  | zero =>
    exfalso
    apply bad
    refine ⟨∅, Set.finite_empty, linearIndepOn_empty ℝ id, ?_⟩
    apply SetLike.ext
    intro x
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) σ.zero_mem

private lemma upper_bound {V W : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : Submodule ℚ V) (f : P →ₗ[ℚ] W) (hf : Function.Surjective f)
    (U : Submodule ℚ V) (hu : U ≤ (LinearMap.ker f).map P.subtype) :
    finrank ℚ W + finrank ℚ U ≤ finrank ℚ P := by
  have hk := Submodule.finrank_mono hu
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hr
  exact (Nat.add_le_add_left hk _).trans hr.le

private lemma lower_bound {V W : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (g : V →ₗ[ℚ] W) (U : Submodule ℚ V) (hu : LinearMap.ker g ≤ U) :
    finrank ℚ V ≤ finrank ℚ W + finrank ℚ U := by
  exact g.finrank_range_add_finrank_ker.ge.trans
    (Nat.add_le_add (LinearMap.range g).finrank_le (Submodule.finrank_mono hu))

def H1 : Prop := ∀ (d : ℕ) (τ σ : PointedCone ℝ (Fin d → ℝ)), IsFace τ σ →
  ∀ s : Set (Fin d → ℝ), s ⊆ σ → ∀ x ∈ τ, x ∈ PointedCone.hull ℝ s →
    x ∈ PointedCone.hull ℝ (s ∩ (τ : Set (Fin d → ℝ)))

def H2 : Prop := ∀ (d : ℕ) (F : CompleteFan d) (S : Finset (Fin d → ℤ)),
  let rays := fun (σ : PointedCone ℝ (Fin d → ℝ)) (T : Finset (Fin d → ℤ)) =>
    {x | x ∈ σ ∧ ∃ v ∈ T, castZ v = x}
  (∀ σ ∈ F.cones, PointedCone.hull ℝ (rays σ S) = σ ∧
    ∀ v ∈ S, castZ v ∈ σ → castZ v ∉ PointedCone.hull ℝ (rays σ (S.erase v))) →
  ∃ (P : Submodule ℚ (S → ℚ)) (f : P →ₗ[ℚ] SingCohomology (ToricVariety F) 2),
    Function.Surjective f ∧
    (∀ m : Fin d → ℚ, ∃ a : P, f a = 0 ∧
      ∀ i : S, (fun j => (i.val j : ℚ)) ⬝ᵥ m = a.val i) ∧
    ∀ a : P, ∀ σ ∈ F.cones, ∃ L : Module.Dual ℝ (Fin d → ℝ),
      ∀ i : S, castZ i.val ∈ σ → L (castZ i.val) = (a.val i : ℝ)

def H3 : Prop := ∀ (d : ℕ) (F : CompleteFan d) (S : Finset (Fin d → ℤ)),
  let rays := fun (σ : PointedCone ℝ (Fin d → ℝ)) (T : Finset (Fin d → ℤ)) =>
    {x | x ∈ σ ∧ ∃ v ∈ T, castZ v = x}
  (∀ σ ∈ F.cones, PointedCone.hull ℝ (rays σ S) = σ ∧
    ∀ v ∈ S, castZ v ∈ σ → castZ v ∉ PointedCone.hull ℝ (rays σ (S.erase v))) →
  FiniteDimensional ℚ (SingHomology (ToricVariety F) (2*d-2)) ∧
  ∃ g : (S → ℚ) →ₗ[ℚ] SingHomology (ToricVariety F) (2*d-2),
    ∀ a, g a = 0 → ∃ m : Fin d → ℚ, ∀ i : S, (fun j => (i.val j : ℚ)) ⬝ᵥ m = a i

theorem main : H1 → H2 → H3 → OMA.R_mo_385043_R1.H3 := by
  intro face pic divs d F hbad
  obtain ⟨σ, hσ, bad⟩ := hbad
  refine ⟨positive_dim bad, ?_⟩
  obtain ⟨S, hs⟩ := ray_system F (face d)
  obtain ⟨P, f, hf, hlin, hloc⟩ := pic d F S hs
  obtain ⟨hfin, g, hg⟩ := divs d F S hs
  let U := LinearMap.range (evaluate S)
  have hrank : finrank ℚ U = d := by
    have hi := eval_injective F S (fun τ hτ => (hs τ hτ).1)
    exact (LinearMap.finrank_range_of_inj hi).trans ((finrank_pi ℚ).trans (Fintype.card_fin d))
  have hlt := Submodule.finrank_lt (proper_values (hs σ hσ).1 bad P (fun a => hloc a σ hσ))
  have hu : U ≤ (LinearMap.ker f).map P.subtype := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha, he⟩ := hlin m
    exact ⟨a, LinearMap.mem_ker.mpr ha, (funext he).symm⟩
  have hl : LinearMap.ker g ≤ U := by
    intro a ha
    obtain ⟨m, hm⟩ := hg a (LinearMap.mem_ker.mp ha)
    exact ⟨m, funext hm⟩
  have hupper := upper_bound P f hf U hu
  have hlower := lower_bound g U hl
  rw [hrank] at hupper hlower
  exact lt_of_add_lt_add_right ((hupper.trans_lt hlt).trans_le hlower)

end OMA.R_mo_385043_R1_H3_R1
