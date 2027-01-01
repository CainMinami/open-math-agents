import OMAStatements.S_mo_102729_c2
open AlgebraicGeometry CategoryTheory PowerSeries
noncomputable section
namespace OMA.S_mo_102729_c2
variable {S : Scheme.{0}} {q : ℕ}

private lemma finiteMaps (A K : Type) [CommRing A] [Field K] [Finite K]
    [Algebra.FiniteType ℤ A] : Finite (A →ₐ[ℤ] K) := by
  let s := Algebra.EssFiniteType.finset ℤ A
  exact Finite.of_injective (fun f : A →ₐ[ℤ] K => fun a : s => f a)
    (fun f g h => Algebra.EssFiniteType.algHom_ext K f g
      fun a ha => congrFun h ⟨a, ha⟩)

private lemma affineFinite (hq : 0 < q) (U : S.Opens) (hu : IsAffineOpen U)
    [Algebra.FiniteType ℤ Γ(S, U)] (d : ℕ) :
    {x : Point S q | x.val ∈ U ∧ deg x = d}.Finite := by
  classical
  let B := {x : Point S q // x.val ∈ U ∧ deg x = d}
  apply Set.finite_coe_iff.mp
  change Finite B
  cases isEmpty_or_nonempty B with
  | inl h => infer_instance
  | inr h =>
    let b := h.some
    let K (x : B) := S.residueField x.val.val
    have hc (x : B) : Nat.card (K x) = q ^ d := by
      rw [← x.property.2]
      exact x.val.property.2.choose_spec
    let (x : B) : Finite (K x) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    let (x : B) : Fintype (K x) := Fintype.ofFinite _
    let e (x : B) : K x ≃+* K b := FiniteField.ringEquivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, hc])
    let ev (x : B) : Γ(S, U) →ₐ[ℤ] K b :=
      ((e x).toRingHom.comp (S.evaluation U x.val.val x.property.1).hom).toIntAlgHom
    let := finiteMaps Γ(S, U) (K b)
    apply Finite.of_injective ev
    intro x y he
    by_contra hxy
    have hne : x.val.val ≠ y.val.val := fun h => hxy (Subtype.ext (Subtype.ext h))
    let V : S.Opens := ⟨{y.val.val}ᶜ, y.val.property.1.isOpen_compl⟩
    obtain ⟨a, ha, hx⟩ := hu.exists_basicOpen_le (V := V) ⟨x.val.val, hne⟩ x.property.1
    have hz : S.evaluation U y.val.val y.property.1 a = 0 :=
      (S.evaluation_eq_zero_iff_notMem_basicOpen _ _ _).mpr (fun hy => ha hy rfl)
    have hn := (S.evaluation_ne_zero_iff_mem_basicOpen _ x.property.1 a).mpr hx
    have heq := DFunLike.congr_fun he a
    change e x (S.evaluation U x.val.val x.property.1 a) =
      e y (S.evaluation U y.val.val y.property.1 a) at heq
    rw [hz, map_zero] at heq
    exact hn ((e x).injective (heq.trans (map_zero _).symm))

private lemma bounded (k : Type) [Field k] [Finite k]
    (f : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (U : S.Opens) (n : ℕ) : (low (Nat.card k) U n).Finite := by
  let := QuasiCompact.compactSpace_of_compactSpace f
  let P (V : S.Opens) (d : ℕ) := {x : Point S (Nat.card k) | x.val ∈ V ∧ deg x = d}
  have hd (d : ℕ) : (P ⊤ d).Finite := by
    refine compact_open_induction_on (P := fun V => (P V d).Finite) ⊤
      isCompact_univ (by simp [P]) ?_
    intro V _ W ih
    have ht := f.finiteType_appLE (isAffineOpen_top _) W.property (by simp)
    let : Finite Γ(Spec (CommRingCat.of k), ⊤) :=
      Finite.of_injective (Scheme.ΓSpecIso (CommRingCat.of k)).hom
        (ConcreteCategory.bijective_of_isIso _).1
    have hh := ht.comp (RingHom.finiteType_algebraMap.mpr
      (Module.Finite.finiteType (R := ℤ) (A := ↥Γ(Spec (CommRingCat.of k), ⊤))))
    have : Algebra.FiniteType ℤ Γ(S, W.val) := by
      apply RingHom.finiteType_algebraMap.mp
      exact (Subsingleton.elim _ (algebraMap ℤ Γ(S, W.val))) ▸ hh
    apply (ih.union (affineFinite (Nat.card_pos (α := k)) W.val W.property d)).subset
    rintro x ⟨hx, h⟩
    exact Or.imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h⟩) hx
  apply (Set.finite_iUnion (fun d : Fin (n+1) => hd d)).subset
  exact fun x hx => Set.mem_iUnion.mpr ⟨⟨deg x, Nat.lt_succ_of_le hx.2⟩, trivial, rfl⟩

open scoped Classical

private lemma del_prod (x : Point S q) (t : Finset (Point S q)) (hx : x ∉ t) :
    productAt (insert x t) * (1 - X ^ deg x) = productAt t := by
  unfold productAt
  rw [Finset.prod_insert hx, mul_right_comm, PowerSeries.inv_mul_cancel, one_mul]
  simp [deg]

private lemma mul_eq {A B : PowerSeries ℚ} (C : PowerSeries ℚ) (n : ℕ)
    (h : ∀ i ≤ n, coeff i A = coeff i B) :
    coeff n (A * C) = coeff n (B * C) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [h _ (le_of_add_le_left (Finset.HasAntidiagonal.mem_antidiagonal.mp hz).le)]

private lemma stabilize (n : ℕ) (t : Finset (Point S q)) :
    ∀ m ≤ n, coeff m (productAt (t.filter (fun x => deg x ≤ n))) =
      coeff m (productAt t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    intro m hm
    rw [Finset.filter_insert]
    split_ifs with h
    · unfold productAt at *
      rw [Finset.prod_insert (by simp [hx]), Finset.prod_insert hx, mul_comm, mul_comm _ (∏ y ∈ t, _)]
      exact mul_eq _ _ fun i hi => ih i (hi.trans hm)
    · have he := congrArg (coeff m) (del_prod x t hx)
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg (fun a => h (a.trans hm)),
        sub_zero] at he
      exact (ih m hm).trans he.symm

private lemma build (H : ∀ (U : S.Opens) n, (low q U n).Finite) :
    ∃ F : S.Opens → PowerSeries ℚ, euler q F := by
  refine ⟨fun U => PowerSeries.mk (fun n => coeff n (productAt (H U n).toFinset)), ?_⟩
  intro U n
  refine ⟨H U n, ?_⟩
  intro t ht hu
  have he : (H U n).toFinset = t.filter (fun x => deg x ≤ n) := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨ht h, h.2⟩, fun h => ⟨hu x h.1, h.2⟩⟩
  rw [coeff_mk, he]
  exact stabilize n t n le_rfl

private lemma fromEuler {F : S.Opens → PowerSeries ℚ} (h : euler q F) : laws q F := by
  constructor
  · intro U x hx
    ext n
    let t := (h (remove U x) n).1.toFinset
    have ht (y : Point S q) : y ∈ t ↔ y.val ∈ U ∧ y.val ≠ x.val ∧ deg y ≤ n := by
      simp [t, low, remove, and_assoc]
    have hxt : x ∉ t := fun a => ((ht x).mp a).2.1 rfl
    have he (i : ℕ) (hi : i ≤ n) : coeff i (F U) = coeff i (productAt (insert x t)) := by
      apply (h U i).2
      · intro y hy
        by_cases e : y = x
        · exact Finset.mem_insert.mpr (.inl e)
        exact Finset.mem_insert.mpr (.inr ((ht y).mpr
          ⟨hy.1, fun a => e (Subtype.ext a), hy.2.trans hi⟩))
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | a
        · exact hx
        exact ((ht y).mp a).1
    rw [mul_eq _ n he, del_prod x t hxt]
    symm
    apply (h _ n).2
    · exact fun y hy => (Set.Finite.mem_toFinset _).mpr hy
    · exact fun y hy => ((Set.Finite.mem_toFinset (h (remove U x) n).1).mp hy).1
  · intro U n hn
    simpa [productAt] using (h U n).2 ∅ (by simp [hn]) (by simp)

private lemma toEuler (H : ∀ (U : S.Opens) n, (low q U n).Finite)
    {F : S.Opens → PowerSeries ℚ} (h : laws q F) : euler q F := by
  intro U n
  refine ⟨H U n, ?_⟩
  intro t
  induction t using Finset.induction_on generalizing U n with
  | empty =>
    intro ht _
    have he : low q U n = ∅ := Set.eq_empty_of_subset_empty (by simpa using ht)
    simpa [productAt] using h.2 U n he
  | @insert x t hx ih =>
    intro ht hu
    have he (i : ℕ) (hi : i ≤ n) :
        coeff i (F U * (1 - X ^ deg x)) =
        coeff i (productAt (insert x t) * (1 - X ^ deg x)) := by
      rw [h.1 U x (hu x (by simp)), del_prod x t hx]
      apply ih
      · intro y hy
        have a : y.val ∈ U ∧ y.val ≠ x.val := hy.1
        exact (Finset.mem_insert.mp (ht (show y ∈ low q U n from ⟨a.1, hy.2.trans hi⟩))).resolve_left
          (fun e => a.2 (congrArg Subtype.val e))
      · intro y hy
        exact ⟨hu y (Finset.mem_insert_of_mem hy), fun e => hx ((Subtype.ext e : y = x) ▸ hy)⟩
    have hh := mul_eq ((1 - X ^ deg x)⁻¹) n he
    rw [mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [deg]), mul_one, mul_one] at hh
    exact hh

end OMA.S_mo_102729_c2

open OMA.S_mo_102729_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_102729_c2.main := by
  intro k _ _ S f _ _
  have H := bounded k f
  obtain ⟨F, hf⟩ := build H
  refine ⟨⟨F, fromEuler hf, ?_⟩, fun G => ⟨toEuler H, fromEuler⟩⟩
  intro G hg
  funext U
  ext n
  let t := (H U n).toFinset
  have ht : low (Nat.card k) U n ⊆ ↑t := fun _ h => (Set.Finite.mem_toFinset _).mpr h
  have hu : ∀ x ∈ t, x.val ∈ U := fun x h => ((Set.Finite.mem_toFinset (H U n)).mp h).1
  exact ((toEuler H hg U n).2 t ht hu).trans ((hf U n).2 t ht hu).symm
