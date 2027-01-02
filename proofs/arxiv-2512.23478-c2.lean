import OMAStatements.S_arxiv_2512_23478_c2
import Mathlib

/-!
Proof of arxiv-2512.23478-c2. Source of the mathematical result: A. Ilin and L. Rybnikov,
Bethe subspaces and wonderful models for toric arrangements, https://arxiv.org/abs/2512.23478
(Theorem A, the description of the boundary subspaces, and the proposition on the data determined by
a limit). The argument here works with limits of frames in the Grassmannian, and uses a logarithm of
the torus element on the roots `α` with `e^α → 1` in place of charts of the wonderful model.
-/

namespace BL
open OMA.S_arxiv_2512_23478_c2

section Grass
open Module Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [T2Space E] [FiniteDimensional ℂ E]

theorem li_open (n : ℕ) : IsOpen {f : Fin n → E | LinearIndependent ℂ f} := by
  obtain ⟨e⟩ : Nonempty (E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  have h : {f : Fin n → E | LinearIndependent ℂ f} =
      (fun f : Fin n → E => fun i => e (f i)) ⁻¹' {f | LinearIndependent ℂ f} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact (LinearMap.linearIndependent_iff (v := f) e.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)).symm
  rw [h]
  have hc : Continuous (fun f : Fin n → E => fun i => e (f i)) := by fun_prop
  exact IsOpen.preimage hc isOpen_setOfPred_linearIndependent

theorem frameSpan_open (n : ℕ) : IsOpenMap (frameSpan n E) := by
  intro U hU
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
  rintro v ⟨w, hwU, hwv⟩
  have hspan : Submodule.span ℂ (Set.range w.1) = Submodule.span ℂ (Set.range v.1) :=
    congrArg Subtype.val hwv
  have h1 : ∀ i, ∃ c : Fin n → ℂ, ∑ j, c j • v.1 j = w.1 i := by
    intro i
    have : w.1 i ∈ Submodule.span ℂ (Set.range v.1) := by
      rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose a ha using h1
  let act : (Fin n → E) → (Fin n → E) := fun f i => ∑ j, a i j • f j
  have hact : Continuous act := by fun_prop
  have hv : act v.1 = w.1 := funext ha
  have hO : IsOpen (act ⁻¹' (U' ∩ {f | LinearIndependent ℂ f})) :=
    (hU'.inter (li_open n)).preimage hact
  have hmem : (Subtype.val ⁻¹' (act ⁻¹' (U' ∩ {f | LinearIndependent ℂ f})) :
      Set {v : Fin n → E // LinearIndependent ℂ v}) ∈ 𝓝 v := by
    apply (hO.preimage continuous_subtype_val).mem_nhds
    have hh : act v.1 ∈ U' ∩ {f | LinearIndependent ℂ f} := by
      rw [hv]; exact ⟨hwU, w.2⟩
    exact hh
  filter_upwards [hmem] with v' hv'
  refine ⟨⟨act v'.1, hv'.2⟩, hv'.1, ?_⟩
  apply Subtype.ext
  change Submodule.span ℂ (Set.range (act v'.1)) = Submodule.span ℂ (Set.range v'.1)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [finrank_span_eq_card hv'.2, finrank_span_eq_card v'.2]

omit [T2Space E] [FiniteDimensional ℂ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
theorem frameSpan_cont (n : ℕ) : Continuous (frameSpan n E) := continuous_coinduced_rng

/-- limits of frames give points of the closure -/
theorem conv_frame {n : ℕ} {X : Type*} {F : Filter X} [F.NeBot] (S : Set (Gr n E))
    (v0 : Fin n → E) (hv0 : LinearIndependent ℂ v0) (v : X → Fin n → E)
    (hv : ∀ i, Tendsto (fun x => v x i) F (𝓝 (v0 i)))
    (hS : ∀ᶠ x in F, LinearIndependent ℂ (v x) →
      ∃ L ∈ S, L.1 = Submodule.span ℂ (Set.range (v x)))
    (L0 : Gr n E) (hL0 : L0.1 = Submodule.span ℂ (Set.range v0)) : L0 ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro O hO
  have e0 : L0 = frameSpan n E ⟨v0, hv0⟩ := Subtype.ext hL0
  rw [e0] at hO
  have h1 := (frameSpan_cont (E := E) n).continuousAt.preimage_mem_nhds hO
  rw [nhds_subtype_eq_comap, mem_comap] at h1
  obtain ⟨O', hO', hsub⟩ := h1
  have hv' : Tendsto v F (𝓝 v0) := tendsto_pi_nhds.mpr hv
  have h2 := hv'.eventually hO'
  have h3 := hv'.eventually ((li_open n).mem_nhds hv0)
  obtain ⟨x, hx1, hx2, hx3⟩ := (h2.and (h3.and hS)).exists
  obtain ⟨L, hL, hLe⟩ := hx3 hx2
  refine ⟨L, ?_, hL⟩
  have : L = frameSpan n E ⟨v x, hx2⟩ := Subtype.ext hLe
  rw [this]
  exact hsub (show (⟨v x, hx2⟩ : {v : Fin n → E // LinearIndependent ℂ v}) ∈ _ from hx1)

theorem conv_map {n : ℕ} {X D : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (hD : finrank ℂ D = n)
    {F : Filter X} [F.NeBot] (S : Set (Gr n E))
    (f0 : D →ₗ[ℂ] E) (hf0 : Function.Injective f0) (f : X → D →ₗ[ℂ] E)
    (hf : ∀ d, Tendsto (fun x => f x d) F (𝓝 (f0 d)))
    (hS : ∀ᶠ x in F, ∃ L ∈ S, L.1 = LinearMap.range (f x))
    (L0 : Gr n E) (hL0 : L0.1 = LinearMap.range f0) : L0 ∈ closure S := by
  let B := finBasisOfFinrankEq ℂ D hD
  have hr : ∀ g : D →ₗ[ℂ] E, Submodule.span ℂ (Set.range fun i => g (B i)) = LinearMap.range g := by
    intro g
    have : (Set.range fun i => g (B i)) = g '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, LinearMap.range_eq_map]
  refine conv_frame (F := F) S (fun i => f0 (B i)) ?_ (fun x i => f x (B i)) (fun i => hf _) ?_ L0
    (by rw [hr, hL0])
  · exact B.linearIndependent.map' f0 (LinearMap.ker_eq_bot.mpr hf0)
  · filter_upwards [hS] with x ⟨L, hL, hLe⟩ _
    exact ⟨L, hL, by rw [hr, hLe]⟩

theorem ultra_frame {n : ℕ} (S : Set (Gr n E)) (L : Gr n E) (hL : L ∈ closure S) :
    ∃ v : Fin n → E, LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = L.1 ∧
      ∃ F : Ultrafilter {v : Fin n → E // LinearIndependent ℂ v},
        Tendsto (fun w : {v : Fin n → E // LinearIndependent ℂ v} => w.1) (F : Filter _) (𝓝 v) ∧ ∀ᶠ w in (F : Filter _), frameSpan n E w ∈ S := by
  let B := finBasisOfFinrankEq ℂ L.1 L.2
  let v : Fin n → E := fun i => (B i : E)
  have hv : LinearIndependent ℂ v := B.linearIndependent.map' L.1.subtype (by simp)
  have hs : Submodule.span ℂ (Set.range v) = L.1 := by
    have : Set.range v = L.1.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨v, hv, hs, ?_⟩
  have h1 : (⟨v, hv⟩ : {v : Fin n → E // LinearIndependent ℂ v}) ∈ frameSpan n E ⁻¹' closure S := by
    have : frameSpan n E ⟨v, hv⟩ = L := Subtype.ext hs
    rw [Set.mem_preimage, this]; exact hL
  rw [(frameSpan_open n).preimage_closure_eq_closure_preimage (frameSpan_cont n),
    mem_closure_iff_ultrafilter] at h1
  obtain ⟨F, hF1, hF2⟩ := h1
  exact ⟨F, (continuous_subtype_val.tendsto _).mono_left hF2, hF1⟩

theorem lim_mem {n : ℕ} {X : Type*} {F : Filter X} [F.NeBot] (v : Fin n → E)
    (hv : LinearIndependent ℂ v) (w : X → Fin n → E) (hw : Tendsto w F (𝓝 v))
    (x : X → E) (x0 : E) (hx : Tendsto x F (𝓝 x0))
    (hm : ∀ᶠ y in F, x y ∈ Submodule.span ℂ (Set.range (w y))) :
    x0 ∈ Submodule.span ℂ (Set.range v) := by
  by_contra hcon
  have h1 : LinearIndependent ℂ (Fin.cons x0 v : Fin (n + 1) → E) :=
    linearIndependent_finCons.mpr ⟨hv, hcon⟩
  have h2 : Tendsto (fun y => (Fin.cons (x y) (w y) : Fin (n + 1) → E)) F (𝓝 (Fin.cons x0 v)) := by
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using (tendsto_pi_nhds.mp hw j)
  obtain ⟨y, hy1, hy2⟩ := ((h2.eventually ((li_open (n + 1)).mem_nhds h1)).and hm).exists
  exact (linearIndependent_finCons.mp hy1).2 hy2

omit [T2Space E] [FiniteDimensional ℂ E] in
theorem approx {n : ℕ} {X : Type*} {F : Filter X} (v : Fin n → E)
    (w : X → Fin n → E) (hw : Tendsto w F (𝓝 v))
    (x0 : E) (hx : x0 ∈ Submodule.span ℂ (Set.range v)) :
    ∃ x : X → E, Tendsto x F (𝓝 x0) ∧ ∀ y, x y ∈ Submodule.span ℂ (Set.range (w y)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine ⟨fun y => ∑ i, c i • w y i, ?_, fun y => ?_⟩
  · exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hw i).const_smul _
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Grass

section Lie
open Module

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} (b : P.Base)

theorem exists_neg (P : RootPairing ι ℂ M N) (i : ι) : ∃ j, P.root j = -P.root i :=
  ⟨P.reflectionPerm i i, by simp⟩

omit [Fintype ι] in
theorem pos_of_neg (b : P.Base) {i j : ι} (h : P.root j = -P.root i) :
    b.IsPos j ↔ ¬ b.IsPos i := by
  have hj : j = P.reflectionPerm i i := P.root.injective (by simp [h])
  subst hj
  exact RootPairing.Base.IsPos.neg_iff_not (b := b) i

open scoped Classical in
noncomputable def absIdx (i : ι) : {i // b.IsPos i} :=
  if h : b.IsPos i then ⟨i, h⟩ else ⟨(exists_neg P i).choose,
    (pos_of_neg b (exists_neg P i).choose_spec).mpr h⟩

theorem absIdx_pos (i : {i // b.IsPos i}) : absIdx b i.1 = i := by
  simp [absIdx, i.2]

theorem absIdx_neg {i j : ι} (h : P.root j = -P.root i) : absIdx b j = absIdx b i := by
  have hp := pos_of_neg b h
  by_cases hi : b.IsPos i
  · have hj : ¬ b.IsPos j := fun hj => hp.mp hj hi
    rw [absIdx, absIdx, dif_neg hj, dif_pos hi]
    apply Subtype.ext
    apply P.root.injective
    change P.root (exists_neg P j).choose = P.root i
    rw [(exists_neg P j).choose_spec, h, neg_neg]
  · have hj : b.IsPos j := hp.mpr hi
    rw [absIdx, absIdx, dif_pos hj, dif_neg hi]
    apply Subtype.ext
    apply P.root.injective
    change P.root j = P.root (exists_neg P i).choose
    rw [(exists_neg P i).choose_spec, h]

open scoped Classical in
noncomputable def pre (x : Deg1 b) : FreeLieAlgebra ℂ (ι ⊕ N) :=
  freeTau b x.1 + ∑ i : {i // b.IsPos i}, x.2 i • freeT b i

noncomputable def mkL : FreeLieAlgebra ℂ (ι ⊕ N) →ₗ[ℂ] TrigHol b :=
  (LieSubmodule.Quotient.mk' (LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (ι ⊕ N)) {x | HolRel b x}) :
    _ →ₗ[ℂ] _)

theorem mkL_apply (x) : mkL b x = toHol b x := rfl

theorem gen_eq (x : Deg1 b) : gen b x = mkL b (pre b x) := by
  simp only [gen, pre, map_add, map_sum, map_smul, mkL_apply]

noncomputable instance instLieRingC : LieRing ℂ := LieRing.ofAssociativeRing

noncomputable instance instLieAlgebraC : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra

open scoped Classical in
noncomputable def testHom (φ : Deg1 b →ₗ[ℂ] ℂ) : FreeLieAlgebra ℂ (ι ⊕ N) →ₗ⁅ℂ⁆ ℂ :=
  FreeLieAlgebra.lift ℂ (Sum.elim (fun i => φ (0, Pi.single (absIdx b i) 1)) (fun h => φ (h, 0)))

theorem lie_zero_C (x y : ℂ) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

theorem testHom_rel (φ : Deg1 b →ₗ[ℂ] ℂ) {x} (hx : HolRel b x) : testHom b φ x = 0 := by
  classical
  cases hx with
  | symm i j hij =>
    simp only [testHom, freeT, map_sub, FreeLieAlgebra.lift_of_apply, Sum.elim_inl]
    rw [absIdx_neg b hij, sub_self]
  | rankTwo Ψ _ _ _ i hi => rw [LieHom.map_lie, lie_zero_C]
  | tauLinear c₁ c₂ h₁ h₂ =>
    simp only [testHom, freeTau, map_sub, map_add, map_smul, FreeLieAlgebra.lift_of_apply,
      Sum.elim_inr]
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
    convert map_zero φ
    simp
  | tauComm h₁ h₂ => rw [LieHom.map_lie, lie_zero_C]
  | deltaComm i h hi => rw [LieHom.map_lie, lie_zero_C]

theorem testHom_pre (φ : Deg1 b →ₗ[ℂ] ℂ) (x : Deg1 b) : testHom b φ (pre b x) = φ x := by
  classical
  have h1 : testHom b φ (pre b x) =
      φ (x.1, 0) + ∑ i : {i // b.IsPos i}, x.2 i • φ (0, Pi.single i 1) := by
    simp only [pre, map_add, map_sum, map_smul]
    congr 1
    · simp [testHom, freeTau, FreeLieAlgebra.lift_of_apply]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [testHom, freeT, FreeLieAlgebra.lift_of_apply, Sum.elim_inl]
      rw [absIdx_pos]
  rw [h1]
  simp only [← map_smul, ← map_sum, ← map_add]
  congr 1
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem gen_inj : Function.Injective (gen b) := by
  intro x y hxy
  rw [gen_eq, gen_eq] at hxy
  have h1 : pre b x - pre b y ∈
      LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (ι ⊕ N)) {x | HolRel b x} := by
    rw [← sub_eq_zero, ← map_sub] at hxy
    exact (LieSubmodule.Quotient.mk_eq_zero' ).mp hxy
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h2 : LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (ι ⊕ N)) {x | HolRel b x} ≤
      (testHom b φ).ker := by
    rw [LieSubmodule.lieSpan_le]
    intro z hz
    exact LieHom.mem_ker.mpr (testHom_rel b φ hz)
  have h3 := LieHom.mem_ker.mp (h2 h1)
  rw [map_sub, testHom_pre, testHom_pre] at h3
  rw [map_sub, h3]

theorem toHol_rel {x} (hx : HolRel b x) : mkL b x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero').mpr (LieSubmodule.subset_lieSpan hx)

theorem gen_range : Set.range (gen b) = (Submodule.span ℂ
    (Set.range fun x : ι ⊕ N => toHol b (FreeLieAlgebra.of ℂ x)) : Set (TrigHol b)) := by
  classical
  have htau : ∀ (c₁ c₂ : ℂ) (h₁ h₂ : N), mkL b (freeTau b (c₁ • h₁ + c₂ • h₂)) =
      c₁ • mkL b (freeTau b h₁) + c₂ • mkL b (freeTau b h₂) := by
    intro c₁ c₂ h₁ h₂
    have := toHol_rel b (HolRel.tauLinear c₁ c₂ h₁ h₂)
    rw [map_sub, sub_eq_zero] at this
    rw [this, map_add, map_smul, map_smul]
  let g : Deg1 b →ₗ[ℂ] TrigHol b :=
    { toFun := gen b
      map_add' := by
        intro x y
        have := htau 1 1 x.1 y.1
        simp only [one_smul] at this
        simp only [gen, ← mkL_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib, this]
        abel
      map_smul' := by
        intro c x
        have := htau c 0 x.1 0
        simp only [zero_smul, add_zero] at this
        simp only [gen, ← mkL_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, this,
          RingHom.id_apply, smul_add, Finset.smul_sum, smul_assoc] }
  have hg : Set.range (gen b) = (LinearMap.range g : Set (TrigHol b)) := by
    rw [LinearMap.coe_range]; rfl
  rw [hg]
  congr 1
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change gen b x ∈ _
    refine Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inr x.1, rfl⟩) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  · rw [Submodule.span_le]
    have h0 : mkL b (freeTau b 0) = 0 := by
      have := htau 0 0 0 0
      simpa using this
    have hpos : ∀ i : {i // b.IsPos i}, mkL b (freeT b i) ∈ LinearMap.range g := by
      intro i
      refine ⟨(0, Pi.single i 1), ?_⟩
      change gen b _ = _
      simp only [gen, ← mkL_apply, h0, zero_add]
      simp [Pi.single_apply]
    rintro _ ⟨x | h, rfl⟩
    · by_cases hx : b.IsPos x
      · exact hpos ⟨x, hx⟩
      · obtain ⟨j, hj⟩ := exists_neg P x
        have := toHol_rel b (HolRel.symm x j hj)
        rw [map_sub, sub_eq_zero] at this
        have h2 := hpos ⟨j, (pos_of_neg b hj).mpr hx⟩
        rw [this] at h2
        exact h2
    · refine ⟨(h, 0), ?_⟩
      change gen b _ = _
      simp [gen, freeTau]

end Lie

section Root
open Module Filter Topology

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

noncomputable def expT (χ : N) : Torus P :=
  MonoidHom.toHomUnits
    { toFun := fun r => Complex.exp (P.toLinearMap ((Multiplicative.toAdd r : P.rootSpan ℤ) : M) χ)
      map_one' := by simp
      map_mul' := by intro x y; simp [Complex.exp_add] }

theorem ex_expT (χ : N) (i : ι) : ex P (expT P χ) i = Complex.exp (P.root' i χ) := rfl

theorem ex_mul (C C' : Torus P) (i : ι) : ex P (C * C') i = ex P C i * ex P C' i := by
  simp [ex]

theorem ex_ne (C : Torus P) (i : ι) : ex P C i ≠ 0 := Units.ne_zero _

theorem ex_neg (C : Torus P) {i j : ι} (h : P.root j = -P.root i) : ex P C j * ex P C i = 1 := by
  have h1 : P.rootSpanMem ℤ j + P.rootSpanMem ℤ i = 0 := by
    apply Subtype.ext
    change P.root j + P.root i = 0
    rw [h]; simp
  rw [ex, ex, ← Units.val_mul, ← map_mul, ← ofAdd_add, h1]
  simp

theorem rat_ginv {S Y : Type*} [Fintype S] [Fintype Y] (A : Y → S → ℤ) :
    ∃ (D : ℤ) (n : Y → Y → ℤ) (G : S → Y → ℂ), D ≠ 0 ∧
      (∀ i s, ∑ i', n i i' * A i' s = D * A i s) ∧
      ∀ i i', (D : ℂ) * ∑ s, (A i s : ℂ) * G s i' = n i i' := by
  classical
  let T : (S → ℚ) →ₗ[ℚ] (Y → ℚ) := Matrix.mulVecLin (Matrix.of fun i s => (A i s : ℚ))
  obtain ⟨r, hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, hg⟩ := r.exists_extend
  have hT : ∀ x, T (g (T x)) = T x := by
    intro x
    have h1 : g (T x) = r ⟨T x, ⟨x, rfl⟩⟩ := by
      rw [← hg]; rfl
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hr ⟨T x, ⟨x, rfl⟩⟩)
    rw [h1]
    exact h2
  have hTa : ∀ x i, T x i = ∑ s, (A i s : ℚ) * x s := fun x i => rfl
  let m : Y → Y → ℚ := fun i i' => T (g (Pi.single i' 1)) i
  have hm : ∀ y i, T (g y) i = ∑ i', y i' * m i i' := by
    intro y i
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    change _ = T (g (Pi.single i' 1)) i
    have : (fun j => if i' = j then (1 : ℚ) else 0) = Pi.single i' 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Y × Y => m p.1 p.2)
  have hd' : ∀ i i', ∃ k : ℤ, (k : ℚ) = (d : ℤ) * m i i' := by
    intro i i'
    obtain ⟨k, hk⟩ := hd (i, i')
    exact ⟨k, by simpa [Submonoid.smul_def] using hk⟩
  choose n hn using hd'
  refine ⟨d, n, fun s i' => ((g (Pi.single i' 1) s : ℚ) : ℂ), nonZeroDivisors.coe_ne_zero d, ?_, ?_⟩
  · intro i s
    have h1 := congrFun (hT (Pi.single s 1)) i
    rw [hm] at h1
    have h2 : ∀ i', T (Pi.single s 1) i' = A i' s := by
      intro i'; rw [hTa]; simp [Pi.single_apply]
    simp only [h2] at h1
    have : ((∑ i', n i i' * A i' s : ℤ) : ℚ) = ((d : ℤ) * A i s : ℤ) := by
      push_cast
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hn]; ring
    exact_mod_cast this
  · intro i i'
    have h1 := hn i i'
    have h2 : m i i' = ∑ s, (A i s : ℚ) * g (Pi.single i' 1) s := rfl
    rw [h2] at h1
    have h3 := congrArg (fun q : ℚ => (q : ℂ)) h1
    push_cast at h3
    rw [h3]

variable {P}

theorem loglift [P.IsRootSystem] (b : P.Base) (Y : Set ι) :
    ∃ g : ({i // i ∈ Y} → ℂ) →ₗ[ℂ] N, ∃ δ > 0, ∀ C : Torus P,
      (∀ i : {i // i ∈ Y}, ‖Complex.log (ex P C i)‖ < δ) →
      ∀ i : {i // i ∈ Y}, P.root' i (g fun i => Complex.log (ex P C i)) = Complex.log (ex P C i) := by
  classical
  let β := b.toWeightBasisInt
  let A : {i // i ∈ Y} → b.support → ℤ := fun i s => β.repr (P.rootSpanMem ℤ i) s
  have hA : ∀ i : {i // i ∈ Y}, P.rootSpanMem ℤ i = ∑ s, A i s • β s :=
    fun i => (β.sum_repr _).symm
  obtain ⟨D, n, G, hD, h1, h2⟩ := rat_ginv A
  let ω : b.support → N := fun t => P.toLinearMap.flip.toPerfPair.symm (b.toWeightBasis.coord t)
  have hω : ∀ s t : b.support, P.toLinearMap (P.root s) (ω t) = if s = t then 1 else 0 := by
    intro s t
    rw [LinearMap.apply_toPerfPair_flip]
    have : P.root s = b.toWeightBasis s := by simp
    rw [this, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  let g : ({i // i ∈ Y} → ℂ) →ₗ[ℂ] N :=
    ∑ s, ∑ i', (G s i') • (LinearMap.proj i' : ({i // i ∈ Y} → ℂ) →ₗ[ℂ] ℂ).smulRight (ω s)
  have hroot : ∀ i : {i // i ∈ Y}, P.root i = ∑ s, (A i s : ℂ) • P.root (s : ι) := by
    intro i
    have := congrArg (fun x : P.rootSpan ℤ => (x : M)) (hA i)
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at this
    change P.root i = _ at this
    rw [this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RootPairing.Base.coe_toWeightBasisInt_apply, Int.cast_smul_eq_zsmul]
  have hg : ∀ (i : {i // i ∈ Y}) y, P.root' i (g y) = ∑ i', (∑ s, (A i s : ℂ) * G s i') * y i' := by
    intro i y
    have e1 : g y = ∑ s, (∑ i', G s i' * y i') • ω s := by
      simp [g, LinearMap.sum_apply, Finset.sum_smul, smul_smul]
    have e2 : ∀ t, P.toLinearMap (P.root i) (ω t) = A i t := by
      intro t
      rw [hroot i, map_sum, LinearMap.sum_apply]
      simp [hω]
    change P.toLinearMap (P.root i) (g y) = _
    rw [e1, map_sum]
    simp only [map_smul, smul_eq_mul, e2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun s _ => by ring
  let K : ℝ := |(D : ℝ)| + ∑ i, ∑ i', |(n i i' : ℝ)| + 1
  have hK : 0 < K := by positivity
  refine ⟨g, 1 / K, by positivity, ?_⟩
  intro C hC i
  set y : {i // i ∈ Y} → ℂ := fun i => Complex.log (ex P C i) with hy
  have hexp : ∀ i, Complex.exp (y i) = ex P C i := fun i => Complex.exp_log (ex_ne P C i)
  have hrel : D • P.rootSpanMem ℤ i = ∑ i', n i i' • P.rootSpanMem ℤ (i' : ι) := by
    rw [hA i]
    simp only [hA]
    rw [Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, h1]
  have hE : Complex.exp (D * y i) = Complex.exp (∑ i', n i i' * y i') := by
    rw [Complex.exp_sum, Complex.exp_int_mul, hexp]
    simp only [Complex.exp_int_mul, hexp]
    have := congrArg (fun r => ((C (Multiplicative.ofAdd r) : ℂˣ) : ℂ)) hrel
    simp only [ofAdd_zsmul, ofAdd_sum, map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]
      at this
    exact this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
  have hk0 : k = 0 := by
    by_contra hne
    have h3 : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 := by
      have e : (k : ℂ) * (2 * Real.pi * Complex.I) = D * y i - ∑ i', n i i' * y i' := by
        rw [hk]; ring
      rw [e]
      calc ‖(D : ℂ) * y i - ∑ i', n i i' * y i'‖
          ≤ ‖(D : ℂ) * y i‖ + ‖∑ i', (n i i' : ℂ) * y i'‖ := norm_sub_le _ _
        _ ≤ |(D : ℝ)| * (1 / K) + ∑ i', |(n i i' : ℝ)| * (1 / K) := by
            gcongr
            · rw [norm_mul, Complex.norm_intCast]
              exact mul_le_mul_of_nonneg_left (hC i).le (abs_nonneg _)
            · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
              rw [norm_mul, Complex.norm_intCast]
              exact mul_le_mul_of_nonneg_left (hC i').le (abs_nonneg _)
        _ = (|(D : ℝ)| + ∑ i', |(n i i' : ℝ)|) * (1 / K) := by rw [add_mul, Finset.sum_mul]
        _ ≤ K * (1 / K) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : ∑ i', |(n i i' : ℝ)| ≤ ∑ i, ∑ i', |(n i i' : ℝ)| :=
              Finset.single_le_sum (f := fun i => ∑ i', |(n i i' : ℝ)|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            simp only [K]; linarith
        _ = 1 := by field_simp
    rw [norm_mul, Complex.norm_intCast] at h3
    have h4 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h4] at h3
    have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_gt_three]
  rw [hk0] at hk
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  apply mul_left_cancel₀ hD'
  rw [hg, hk, Finset.mul_sum]
  simp only [← mul_assoc, h2]
  simp

theorem mem_perp {u : ι → OnePoint ℂ} {h : N} :
    h ∈ perp P u ↔ ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) → P.root' i h = 0 := by
  simp [perp, Submodule.mem_iInf]

theorem fd_M [P.IsRootSystem] (b : P.Base) : FiniteDimensional ℂ M :=
  b.toWeightBasis.finiteDimensional_of_finite

theorem fd_N [P.IsRootSystem] (b : P.Base) : FiniteDimensional ℂ N :=
  b.toCoweightBasis.finiteDimensional_of_finite

theorem finrank_perp [P.IsRootSystem] (b : P.Base) (u : ι → OnePoint ℂ) :
    finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})) +
      finrank ℂ (perp P u) = finrank ℂ N := by
  have := fd_M b
  have := fd_N b
  let e := P.toLinearMap.flip.toPerfPair
  have hmap : (perp P u).map (e : N →ₗ[ℂ] Dual ℂ M) =
      (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})).dualAnnihilator := by
    ext φ
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have : Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}) ≤
          LinearMap.ker (P.toLinearMap.flip h) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact mem_perp.mp hh i hi
      exact this hw
    · intro hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      refine ⟨e.symm φ, ?_, by simp⟩
      change e.symm φ ∈ perp P u
      rw [mem_perp]
      intro i hi
      change P.toLinearMap (P.root i) (P.toLinearMap.flip.toPerfPair.symm φ) = 0
      rw [LinearMap.apply_toPerfPair_flip]
      exact hφ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))
  rw [← hmap] at h1
  have h2 : finrank ℂ ((perp P u).map (e : N →ₗ[ℂ] Dual ℂ M)) = finrank ℂ (perp P u) :=
    LinearEquiv.finrank_map_eq e _
  have h3 : finrank ℂ N = finrank ℂ M := by rw [e.finrank_eq, Subspace.dual_finrank_eq]
  rw [h2] at h1
  rw [h1, h3]

theorem exists_perp_ne [P.IsRootSystem] (b : P.Base) (u : ι → OnePoint ℂ) (i : ι)
    (hi : P.root i ∉ Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})) :
    ∃ h ∈ perp P u, P.root' i h ≠ 0 := by
  have := fd_M b
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  refine ⟨P.toLinearMap.flip.toPerfPair.symm f, ?_, ?_⟩
  · rw [mem_perp]
    intro j hj
    change P.toLinearMap (P.root j) (P.toLinearMap.flip.toPerfPair.symm f) = 0
    rw [LinearMap.apply_toPerfPair_flip]
    have : f (P.root j) ∈ Submodule.map f (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})) :=
      ⟨_, Submodule.subset_span ⟨j, hj, rfl⟩, rfl⟩
    rw [hf'] at this
    simpa using this
  · change P.toLinearMap (P.root i) (P.toLinearMap.flip.toPerfPair.symm f) ≠ 0
    rw [LinearMap.apply_toPerfPair_flip]
    exact hf

section Sphere
variable {X : Type*} {F : Filter X}

theorem coeT {z : X → ℂ} {a : ℂ} :
    Tendsto (fun x => ((z x : ℂ) : OnePoint ℂ)) F (𝓝 (a : OnePoint ℂ)) ↔ Tendsto z F (𝓝 a) :=
  (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).symm

theorem inftyT {z : X → ℂ} :
    Tendsto (fun x => ((z x : ℂ) : OnePoint ℂ)) F (𝓝 (OnePoint.infty : OnePoint ℂ)) ↔
      Tendsto (fun x => ‖z x‖) F atTop := by
  have h1 : Tendsto (fun x => ((z x : ℂ) : OnePoint ℂ)) F (𝓝 (OnePoint.infty : OnePoint ℂ)) ↔
      Tendsto z F (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    rfl
  rw [h1, tendsto_norm_atTop_iff_cobounded]

theorem mulT {z e : X → ℂ} {u : OnePoint ℂ}
    (hz : Tendsto (fun x => ((z x : ℂ) : OnePoint ℂ)) F (𝓝 u)) (he : Tendsto e F (𝓝 1)) :
    Tendsto (fun x => ((z x * e x : ℂ) : OnePoint ℂ)) F (𝓝 u) := by
  induction u using OnePoint.rec with
  | infty =>
    rw [inftyT] at hz ⊢
    simp only [norm_mul]
    have h1 : Tendsto (fun x => ‖e x‖) F (𝓝 1) := by simpa using he.norm
    exact hz.atTop_mul_pos one_pos h1
  | coe a =>
    rw [coeT] at hz ⊢
    simpa using hz.mul he

theorem fracT {z : X → ℂ} {u : OnePoint ℂ} (hu : u ≠ ((1 : ℂ) : OnePoint ℂ))
    (hz : Tendsto (fun x => ((z x : ℂ) : OnePoint ℂ)) F (𝓝 u)) :
    Tendsto (fun x => z x / (z x - 1)) F (𝓝 (frac u)) := by
  induction u using OnePoint.rec with
  | infty =>
    rw [inftyT] at hz
    have h0 : Tendsto (fun x => ‖z x - 1‖) F atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right F (-1) hz)
      have := norm_sub_norm_le (z x) 1
      simp at this
      linarith
    have h1 : Tendsto (fun x => (z x - 1)⁻¹) F (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp h0)
    have h2 : Tendsto (fun x => 1 + (z x - 1)⁻¹) F (𝓝 (frac OnePoint.infty)) := by
      have : frac OnePoint.infty = 1 + 0 := by simp [frac]
      rw [this]; exact h1.const_add 1
    refine h2.congr' ?_
    filter_upwards [h0.eventually_gt_atTop 0] with x hx
    have : z x - 1 ≠ 0 := norm_pos_iff.mp hx
    field_simp
    ring
  | coe a =>
    have ha : a ≠ 1 := fun h => hu (by rw [h])
    rw [coeT] at hz
    have : frac (a : OnePoint ℂ) = a / (a - 1) := rfl
    rw [this]
    exact hz.div (hz.sub_const 1) (sub_ne_zero.mpr ha)

theorem frac_inj {u v : OnePoint ℂ} (hu : u ≠ ((1 : ℂ) : OnePoint ℂ))
    (hv : v ≠ ((1 : ℂ) : OnePoint ℂ)) (h : frac u = frac v) : u = v := by
  have key : ∀ a : ℂ, a ≠ 1 → a / (a - 1) ≠ 1 := by
    intro a ha h
    have : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    rw [div_eq_one_iff_eq this] at h
    have : (1 : ℂ) = 0 := by linear_combination h
    exact one_ne_zero this
  induction u using OnePoint.rec with
  | infty =>
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a => exact absurd h.symm (key a fun h => hv (by rw [h]))
  | coe a =>
    have ha : a ≠ 1 := fun h => hu (by rw [h])
    induction v using OnePoint.rec with
    | infty => exact absurd h (key a ha)
    | coe c =>
      have hc : c ≠ 1 := fun h => hv (by rw [h])
      have h' : a / (a - 1) = c / (c - 1) := h
      have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
      have h2 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
      rw [div_eq_div_iff h1 h2] at h'
      have : a = c := by linear_combination -h'
      rw [this]

end Sphere

theorem tbar_filter {u : ι → OnePoint ℂ} (hu : u ∈ Tbar P) :
    ∃ F : Filter (Torus P), F.NeBot ∧
      ∀ i, Tendsto (fun C => ((ex P C i : ℂ) : OnePoint ℂ)) F (𝓝 (u i)) := by
  refine ⟨comap (fun (C : Torus P) (i : ι) => ((ex P C i : ℂ) : OnePoint ℂ)) (𝓝 u), ?_, ?_⟩
  · rw [comap_neBot_iff]
    intro t ht
    obtain ⟨_, h1, ⟨C, rfl⟩⟩ := mem_closure_iff_nhds.mp hu t ht
    exact ⟨C, h1⟩
  · intro i
    have h : Tendsto (fun (C : Torus P) (i : ι) => ((ex P C i : ℂ) : OnePoint ℂ))
        (comap (fun (C : Torus P) (i : ι) => ((ex P C i : ℂ) : OnePoint ℂ)) (𝓝 u)) (𝓝 u) :=
      tendsto_comap
    exact (tendsto_pi_nhds.mp h) i

theorem tbar_neg {u : ι → OnePoint ℂ} (hu : u ∈ Tbar P) {i j : ι} (h : P.root j = -P.root i)
    (hi : u i = ((1 : ℂ) : OnePoint ℂ)) : u j = ((1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨F, hF, hT⟩ := tbar_filter hu
  have h1 := hT i
  rw [hi, coeT] at h1
  have h2 : Tendsto (fun C => ex P C j) F (𝓝 1) := by
    have h3 := h1.inv₀ one_ne_zero
    rw [inv_one] at h3
    refine h3.congr fun C => ?_
    exact (eq_inv_of_mul_eq_one_left (ex_neg P C h)).symm
  exact tendsto_nhds_unique (hT j) (coeT.mpr h2)

theorem tbar_frac_neg {u : ι → OnePoint ℂ} (hu : u ∈ Tbar P) {i j : ι} (h : P.root j = -P.root i)
    (hi : u i ≠ ((1 : ℂ) : OnePoint ℂ)) : frac (u j) = 1 - frac (u i) := by
  have hj : u j ≠ ((1 : ℂ) : OnePoint ℂ) := fun hj => hi (tbar_neg hu (by rw [h, neg_neg]) hj)
  obtain ⟨F, hF, hT⟩ := tbar_filter hu
  refine tendsto_nhds_unique (fracT hj (hT j)) ?_
  refine ((fracT hi (hT i)).const_sub 1).congr' ?_
  have hne : ∀ᶠ C in F, ex P C i ≠ 1 := by
    have := (hT i).eventually (isOpen_ne.mem_nhds hi)
    filter_upwards [this] with C hC h'
    exact hC (by rw [h'])
  filter_upwards [hne] with C hC
  have h1 := ex_neg P C h
  have h2 : ex P C j = (ex P C i)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have h3 := ex_ne P C i
  have h4 : ex P C i - 1 ≠ 0 := sub_ne_zero.mpr hC
  have h5 : 1 - ex P C i ≠ 0 := sub_ne_zero.mpr (Ne.symm hC)
  rw [h2]
  have h6 : (ex P C i)⁻¹ - 1 = (1 - ex P C i) / ex P C i := by field_simp
  rw [h6]
  field_simp
  ring

end Root

section Core
open Module Filter Topology

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} (b : P.Base)

theorem ham_fst (c : ι → ℂ) (h : N) : (ham b c h).1 = h := rfl

theorem ham_snd (c : ι → ℂ) (h : N) (i : {i // b.IsPos i}) :
    (ham b c h).2 i = -(c i) * P.root' i h := rfl

theorem gaud_fst (u : ι → OnePoint ℂ) (χ h : N) : (gaudinMap b u χ h).1 = 0 := rfl

theorem gaud_snd_mem {u : ι → OnePoint ℂ} (χ h : N) (i : {i // b.IsPos i})
    (hi : u i = ((1 : ℂ) : OnePoint ℂ)) :
    (gaudinMap b u χ h).2 i = (P.root' i χ)⁻¹ * P.root' i h := by
  simp [gaudinMap, hi]

theorem gaud_snd_not {u : ι → OnePoint ℂ} (χ h : N) (i : {i // b.IsPos i})
    (hi : u i ≠ ((1 : ℂ) : OnePoint ℂ)) :
    (gaudinMap b u χ h).2 i = 0 := by
  simp [gaudinMap, hi]

theorem ham_inj (c : ι → ℂ) : Function.Injective (ham b c) := fun x y h => congrArg Prod.fst h

def SymY (P : RootPairing ι ℂ M N) (u : ι → OnePoint ℂ) : Prop :=
  ∀ i j, P.root j = -P.root i → u i = ((1 : ℂ) : OnePoint ℂ) → u j = ((1 : ℂ) : OnePoint ℂ)

theorem tbar_symY {u : ι → OnePoint ℂ} (hu : u ∈ Tbar P) : SymY P u :=
  fun _ _ h hi => tbar_neg hu h hi

theorem root'_neg {i j : ι} (h : P.root j = -P.root i) (x : N) : P.root' j x = -P.root' i x := by
  change P.toLinearMap (P.root j) x = - P.toLinearMap (P.root i) x
  rw [h, map_neg, LinearMap.neg_apply]

/-- positive roots suffice -/
theorem perp_of_pos {u : ι → OnePoint ℂ} (hu : SymY P u) {h : N}
    (hh : ∀ i : {i // b.IsPos i}, u i = ((1 : ℂ) : OnePoint ℂ) → P.root' i h = 0) :
    h ∈ perp P u := by
  rw [mem_perp]
  intro i hi
  by_cases hp : b.IsPos i
  · exact hh ⟨i, hp⟩ hi
  · obtain ⟨j, hj⟩ := exists_neg P i
    have h1 := hh ⟨j, (pos_of_neg b hj).mpr hp⟩ (hu i j hj hi)
    rw [root'_neg hj] at h1
    exact neg_eq_zero.mp h1

def RegY (P : RootPairing ι ℂ M N) (u : ι → OnePoint ℂ) (χ : N) : Prop :=
  ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) → P.root' i χ ≠ 0

theorem gaud_ker {u : ι → OnePoint ℂ} (hu : SymY P u) {χ : N} (hχ : RegY P u χ) (h : N) :
    gaudinMap b u χ h = 0 ↔ h ∈ perp P u := by
  constructor
  · intro h0
    apply perp_of_pos b hu
    intro i hi
    have h1 := congrFun (congrArg Prod.snd h0) i
    rw [gaud_snd_mem b χ h i hi] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hχ i hi))
  · intro hh
    rw [mem_perp] at hh
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
    · rw [gaud_snd_mem b χ h i hi, hh i hi, mul_zero]; rfl
    · rw [gaud_snd_not b χ h i hi]; rfl

theorem gaud_finrank [P.IsRootSystem] {u : ι → OnePoint ℂ} (hu : SymY P u) {χ : N}
    (hχ : RegY P u χ) : finrank ℂ (LinearMap.range (gaudinMap b u χ)) =
      finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})) := by
  have := fd_N b
  have h1 := LinearMap.finrank_range_add_finrank_ker (gaudinMap b u χ)
  have h2 : LinearMap.ker (gaudinMap b u χ) = perp P u := by
    ext h; rw [LinearMap.mem_ker, gaud_ker b hu hχ]
  rw [h2] at h1
  have h3 := finrank_perp b u
  omega

theorem exists_proj (K : Submodule ℂ N) :
    ∃ p : N →ₗ[ℂ] N, (∀ h, p h ∈ K) ∧ ∀ h ∈ K, p h = h := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective K.subtype (by simp)
  refine ⟨K.subtype ∘ₗ r, fun h => (r h).2, fun h hh => ?_⟩
  have := LinearMap.congr_fun hr ⟨h, hh⟩
  exact congrArg Subtype.val this

noncomputable def comb (c : ι → ℂ) (u : ι → OnePoint ℂ) (χ : N) (p : N →ₗ[ℂ] N) : N →ₗ[ℂ] Deg1 b :=
  ham b c ∘ₗ p + gaudinMap b u χ ∘ₗ (LinearMap.id - p)

theorem comb_apply (c : ι → ℂ) (u : ι → OnePoint ℂ) (χ : N) (p : N →ₗ[ℂ] N) (h : N) :
    comb b c u χ p h = ham b c (p h) + gaudinMap b u χ (h - p h) := rfl

section
variable {u : ι → OnePoint ℂ} (hu : SymY P u) {χ : N} (hχ : RegY P u χ) (c : ι → ℂ) {p : N →ₗ[ℂ] N}
  (hp1 : ∀ h, p h ∈ perp P u) (hp2 : ∀ h ∈ perp P u, p h = h)
include hu hχ hp1 hp2

theorem comb_inj : Function.Injective (comb b c u χ p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h h0
  rw [comb_apply] at h0
  have h1 : p h = 0 := by
    have := congrArg Prod.fst h0
    rw [Prod.fst_add, ham_fst, gaud_fst, add_zero] at this
    exact this
  rw [h1, map_zero, zero_add, sub_zero, gaud_ker b hu hχ] at h0
  rw [← hp2 h h0, h1]

theorem comb_range : LinearMap.range (comb b c u χ p) =
    (perp P u).map (ham b c) ⊔ LinearMap.range (gaudinMap b u χ) := by
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    rw [comb_apply]
    exact Submodule.add_mem_sup ⟨p h, hp1 h, rfl⟩ ⟨_, rfl⟩
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨k, ?_⟩
      rw [comb_apply, hp2 k hk, sub_self, map_zero, add_zero]
    · rintro _ ⟨h, rfl⟩
      refine ⟨h - p h, ?_⟩
      have h1 : p (h - p h) = 0 := by rw [map_sub, hp2 _ (hp1 h), sub_self]
      rw [comb_apply, h1, map_zero, zero_add, sub_zero, map_sub, (gaud_ker b hu hχ _).mpr (hp1 h),
        sub_zero]

theorem comb_finrank [P.IsRootSystem] : finrank ℂ (LinearMap.range (comb b c u χ p)) = finrank ℂ N :=
  LinearMap.finrank_range_of_inj (comb_inj b hu hχ c hp1 hp2)

end

theorem bethe_finrank [P.IsRootSystem] (C : Torus P) : finrank ℂ (bethe b C) = finrank ℂ N :=
  LinearMap.finrank_range_of_inj (ham_inj b _)

theorem perp_congr {u u' : ι → OnePoint ℂ}
    (h : ∀ i, u' i = ((1 : ℂ) : OnePoint ℂ) ↔ u i = ((1 : ℂ) : OnePoint ℂ)) :
    perp P u' = perp P u := by
  ext x; simp only [mem_perp, h]

theorem gaud_congr {u u' : ι → OnePoint ℂ}
    (h : ∀ i, u' i = ((1 : ℂ) : OnePoint ℂ) ↔ u i = ((1 : ℂ) : OnePoint ℂ)) (χ : N) :
    gaudinMap b u' χ = gaudinMap b u χ := by
  refine LinearMap.ext fun x => Prod.ext rfl (funext fun i => ?_)
  by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
  · rw [gaud_snd_mem b χ x i hi, gaud_snd_mem b χ x i ((h i).mpr hi)]
  · rw [gaud_snd_not b χ x i hi, gaud_snd_not b χ x i (fun h' => hi ((h i).mp h'))]

theorem exp_slope {a : ℂ} :
    Tendsto (fun s : ℂ => (Complex.exp (s * a) - 1) / s) (𝓝[≠] 0) (𝓝 a) := by
  have h1 : HasDerivAt (fun s : ℂ => Complex.exp (s * a)) a 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const a).cexp
    simpa using this
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h1
  refine h2.congr fun s => ?_
  simp [div_eq_inv_mul]

theorem exp_slope_inv {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun s : ℂ => Complex.exp (s * a) / (Complex.exp (s * a) - 1) * s) (𝓝[≠] 0)
      (𝓝 a⁻¹) := by
  have h1 := (exp_slope (a := a)).inv₀ ha
  have h2 : Tendsto (fun s : ℂ => Complex.exp (s * a)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun s : ℂ => Complex.exp (s * a) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr fun s => ?_
  rw [inv_div]; ring

theorem log_ratio {X : Type*} {F : Filter X} {z : X → ℂ} (hz : Tendsto z F (𝓝 1))
    (hz1 : ∀ᶠ x in F, z x ≠ 1) :
    Tendsto (fun x => (z x - 1) / (z x * Complex.log (z x))) F (𝓝 1) := by
  have h1 : HasDerivAt Complex.log (1 : ℂ)⁻¹ 1 := Complex.hasDerivAt_log (by simp)
  have h2 := hasDerivAt_iff_tendsto_slope.mp h1
  have h3 : Tendsto z F (𝓝[≠] 1) := tendsto_nhdsWithin_iff.mpr ⟨hz, hz1⟩
  have h4 := (h2.comp h3)
  rw [inv_one] at h4
  have h5 := (h4.inv₀ one_ne_zero).mul (hz.inv₀ one_ne_zero)
  rw [inv_one, one_mul] at h5
  refine h5.congr fun x => ?_
  simp only [Function.comp, slope_def_field, Complex.log_one, sub_zero, inv_div]
  ring

variable [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] [T2Space N]

omit [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] [T2Space N] in
theorem tendsto_deg1 {X : Type*} {F : Filter X} {f : X → Deg1 b} {x : Deg1 b} :
    Tendsto f F (𝓝 x) ↔ Tendsto (fun y => (f y).1) F (𝓝 x.1) ∧
      ∀ i, Tendsto (fun y => (f y).2 i) F (𝓝 (x.2 i)) := by
  rw [Prod.tendsto_iff, tendsto_pi_nhds]

theorem root'_cont [P.IsRootSystem] (b : P.Base) (i : ι) : Continuous (P.root' i) := by
  have := fd_N b
  exact LinearMap.continuous_of_finiteDimensional _

theorem claim1 [P.IsRootSystem] (C0 : Torus P) (χ : N)
    (hχ : RegY P (fun i => ((ex P C0 i : ℂ) : OnePoint ℂ)) χ)
    (hu : SymY P (fun i => ((ex P C0 i : ℂ) : OnePoint ℂ)))
    (L0 : Gr (finrank ℂ N) (Deg1 b))
    (hL0 : L0.1 = regPart b (fun i => ((ex P C0 i : ℂ) : OnePoint ℂ)) ⊔
      LinearMap.range (gaudinMap b (fun i => ((ex P C0 i : ℂ) : OnePoint ℂ)) χ)) :
    L0 ∈ closure (betheSet b) := by
  have := fd_N b
  set u : ι → OnePoint ℂ := fun i => ((ex P C0 i : ℂ) : OnePoint ℂ) with hudef
  have hu1 : ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) ↔ ex P C0 i = 1 := fun i => OnePoint.coe_eq_coe
  obtain ⟨p, hp1, hp2⟩ := exists_proj (perp P u)
  let Cs : ℂ → Torus P := fun s => C0 * expT P (s • χ)
  have hCs : ∀ s i, ex P (Cs s) i = ex P C0 i * Complex.exp (s * P.root' i χ) := by
    intro s i
    rw [ex_mul, ex_expT, map_smul, smul_eq_mul]
  let cs : ℂ → ι → ℂ := fun s i => ex P (Cs s) i / (ex P (Cs s) i - 1)
  have hexp1 : ∀ i, Tendsto (fun s : ℂ => Complex.exp (s * P.root' i χ)) (𝓝[≠] 0) (𝓝 1) := by
    intro i
    have : Continuous fun s : ℂ => Complex.exp (s * P.root' i χ) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have hs0 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine conv_map (F := 𝓝[≠] (0 : ℂ)) rfl (betheSet b) (comb b (fun i => frac (u i)) u χ p)
    (comb_inj b hu hχ _ hp1 hp2)
    (fun s => ham b (cs s) ∘ₗ (p - s • (LinearMap.id - p))) ?_ ?_ L0 ?_
  · intro h
    rw [tendsto_deg1]
    have hval : ∀ s, (ham b (cs s) ∘ₗ (p - s • (LinearMap.id - p))) h =
        ham b (cs s) (p h - s • (h - p h)) := fun s => rfl
    simp only [hval, ham_fst, ham_snd, comb_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      gaud_fst, add_zero]
    have hroot : ∀ (i : ι) (s : ℂ), P.root' i (p h - s • (h - p h)) =
        P.root' i (p h) - s * (P.root' i h - P.root' i (p h)) := by
      intro i s; simp only [map_sub, map_smul, smul_eq_mul]
    constructor
    · have := (tendsto_const_nhds (x := p h)).sub (hs0.smul_const (h - p h))
      simpa using this
    · intro i
      have hr0 := fun hi => mem_perp.mp (hp1 h) i hi
      by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · rw [gaud_snd_mem b χ _ i hi]
        simp only [hroot, hr0 hi, mul_zero, zero_add, zero_sub]
        have h1 := (exp_slope_inv (hχ i hi)).mul_const (P.root' i h - P.root' i (p h))
        rw [map_sub]
        refine h1.congr fun s => ?_
        simp only [cs, hCs, (hu1 i).mp hi, one_mul, hr0 hi]
        ring
      · rw [gaud_snd_not b χ _ i hi, add_zero]
        simp only [hroot]
        have h1 : Tendsto (fun s => ((ex P (Cs s) i : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 (u i)) := by
          simp only [hCs]
          exact mulT tendsto_const_nhds (hexp1 i)
        have h2 := fracT hi h1
        have h3 := h2.neg.mul ((tendsto_const_nhds (x := P.root' i (p h))).sub
          (hs0.mul_const (P.root' i h - P.root' i (p h))))
        simpa using h3
  · have hreg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, ex P (Cs s) i ≠ 1 := by
      rw [eventually_all]
      intro i
      by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · have h1 := (exp_slope (a := P.root' i χ)).eventually_ne (hχ i hi)
        filter_upwards [h1] with s hs h'
        rw [hCs, (hu1 i).mp hi, one_mul] at h'
        exact hs (by rw [h', sub_self, zero_div])
      · have h1 : Tendsto (fun s => ex P (Cs s) i) (𝓝[≠] 0) (𝓝 (ex P C0 i)) := by
          simp only [hCs]
          simpa using (hexp1 i).const_mul (ex P C0 i)
        exact h1.eventually_ne (fun h' => hi ((hu1 i).mpr h'))
    filter_upwards [hreg, self_mem_nhdsWithin] with s hs hs0
    refine ⟨⟨bethe b (Cs s), bethe_finrank b _⟩, ⟨Cs s, hs, rfl⟩, ?_⟩
    change LinearMap.range (ham b (cs s)) = _
    rw [LinearMap.range_comp_of_range_eq_top]
    rw [LinearMap.range_eq_top]
    intro h
    refine ⟨p h - s⁻¹ • (h - p h), ?_⟩
    have hpp : p (p h) = p h := hp2 _ (hp1 h)
    have hs0' : s ≠ 0 := hs0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hpp,
      sub_self, smul_zero, sub_zero]
    rw [sub_sub_cancel_left, smul_neg, smul_smul]
    rw [inv_mul_cancel₀ hs0', one_smul]
    abel
  · rw [hL0, comb_range b hu hχ _ hp1 hp2]; rfl

theorem claim2 [P.IsRootSystem] {u : ι → OnePoint ℂ} (huT : u ∈ Tbar P) (χ : N) (hχ : RegY P u χ)
    (L0 : Gr (finrank ℂ N) (Deg1 b))
    (hL0 : L0.1 = regPart b u ⊔ LinearMap.range (gaudinMap b u χ)) :
    L0 ∈ closure (betheSet b) := by
  have := fd_N b
  have hu := tbar_symY huT
  obtain ⟨F, hF, hT⟩ := tbar_filter huT
  obtain ⟨p, hp1, hp2⟩ := exists_proj (perp P u)
  obtain ⟨g, δ, hδ, hg⟩ := loglift b {i | u i = ((1 : ℂ) : OnePoint ℂ)}
  let y : Torus P → ({i // i ∈ {i | u i = ((1 : ℂ) : OnePoint ℂ)}} → ℂ) :=
    fun C i => Complex.log (ex P C i)
  have hy : Tendsto y F (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 := hT i
    rw [show u i = ((1 : ℂ) : OnePoint ℂ) from i.2, coeT] at h1
    have h2 := (Complex.hasDerivAt_log (z := 1) (by simp)).continuousAt.tendsto.comp h1
    rw [Complex.log_one] at h2
    exact h2
  have hgc : Continuous g := LinearMap.continuous_of_finiteDimensional g
  let C' : Torus P → Torus P := fun C => C * expT P (-(g (y C)))
  have hC' : ∀ C i, ex P (C' C) i = ex P C i * Complex.exp (-(P.root' i (g (y C)))) := by
    intro C i
    rw [ex_mul, ex_expT, map_neg]
  have he : ∀ i, Tendsto (fun C => Complex.exp (-(P.root' i (g (y C))))) F (𝓝 1) := by
    intro i
    have h1 : Continuous fun z => Complex.exp (-(P.root' i (g z))) :=
      Complex.continuous_exp.comp ((root'_cont b i).comp hgc).neg
    have h2 : Tendsto (fun C => Complex.exp (-(P.root' i (g (y C))))) F
        (𝓝 (Complex.exp (-(P.root' i (g 0))))) := (h1.tendsto 0).comp hy
    have h3 : Complex.exp (-(P.root' i (g 0))) = 1 := by simp
    rw [h3] at h2
    exact h2
  have hlim : ∀ i, Tendsto (fun C => ((ex P (C' C) i : ℂ) : OnePoint ℂ)) F (𝓝 (u i)) := by
    intro i
    simp only [hC']
    exact mulT (hT i) (he i)
  have hev : ∀ᶠ C in F, ∀ i, ((ex P (C' C) i : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ↔
      u i = ((1 : ℂ) : OnePoint ℂ) := by
    have h1 : ∀ᶠ C in F, ∀ i : {i // i ∈ {i | u i = ((1 : ℂ) : OnePoint ℂ)}},
        ‖Complex.log (ex P C i)‖ < δ := by
      rw [eventually_all]
      intro i
      have := (tendsto_pi_nhds.mp hy i).norm
      simp only [Pi.zero_apply, norm_zero] at this
      exact this.eventually_lt_const hδ
    have h2 : ∀ᶠ C in F, ∀ i, u i ≠ ((1 : ℂ) : OnePoint ℂ) →
        ((ex P (C' C) i : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by
      rw [eventually_all]
      intro i
      by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · exact Eventually.of_forall fun C h => absurd hi h
      · filter_upwards [(hlim i).eventually (isOpen_ne.mem_nhds hi)] with C hC _
        exact hC
    filter_upwards [h1, h2] with C hC1 hC2 i
    constructor
    · intro h; by_contra hi; exact hC2 i hi h
    · intro hi
      have h3 := hg C hC1 ⟨i, hi⟩
      rw [OnePoint.coe_eq_coe, hC']
      have h3' : P.root' i (g (y C)) = Complex.log (ex P C i) := h3
      rw [h3', Complex.exp_neg, Complex.exp_log (ex_ne P C i), mul_inv_cancel₀ (ex_ne P C i)]
  rw [← closure_closure]
  refine conv_map (F := F) rfl (closure (betheSet b)) (comb b (fun i => frac (u i)) u χ p)
    (comb_inj b hu hχ _ hp1 hp2)
    (fun C => comb b (fun i => frac ((ex P (C' C) i : ℂ) : OnePoint ℂ)) u χ p) ?_ ?_ L0 ?_
  · intro h
    rw [tendsto_deg1]
    simp only [comb_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, ham_fst, ham_snd]
    refine ⟨tendsto_const_nhds, fun i => ?_⟩
    refine Tendsto.add ?_ tendsto_const_nhds
    by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
    · rw [mem_perp.mp (hp1 h) i hi]; simp
    · exact (fracT hi (hlim i)).neg.mul_const _
  · filter_upwards [hev] with C hC
    refine ⟨⟨_, comb_finrank b hu hχ _ hp1 hp2⟩, ?_, rfl⟩
    refine claim1 b (C' C) χ ?_ ?_ _ ?_
    · intro i hi; exact hχ i ((hC i).mp hi)
    · intro i j hij hi; exact (hC j).mpr (hu i j hij ((hC i).mp hi))
    · change LinearMap.range _ = _
      rw [comb_range b hu hχ _ hp1 hp2, regPart, perp_congr hC, gaud_congr b hC]
  · rw [hL0, comb_range b hu hχ _ hp1 hp2]; rfl

end Core

section Final
open Module Filter Topology

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} (b : P.Base)
variable [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] [T2Space N]

theorem gaud_limit [P.IsRootSystem] {u : ι → OnePoint ℂ}
    (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG : G ∈ closure (gaudinSet b u)) :
    (∀ x ∈ G.1, x.1 = 0) ∧
    (∀ x ∈ G.1, ∀ i : {i // b.IsPos i}, u i ≠ ((1 : ℂ) : OnePoint ℂ) → x.2 i = 0) ∧
    ∃ c ∈ G.1, ∀ i : {i // b.IsPos i}, u i = ((1 : ℂ) : OnePoint ℂ) → c.2 i = 1 := by
  classical
  have := fd_N b
  obtain ⟨v, hv, hs, F, hF, hS⟩ := ultra_frame _ G hG
  have hS' := hS.mono (q := fun w => ∃ χ, RegY P u χ ∧
      (frameSpan _ _ w).1 = LinearMap.range (gaudinMap b u χ)) (fun w ⟨χ, h1, h2⟩ => ⟨χ, h1, h2⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [← hs] at hx
    obtain ⟨y, hy, hm⟩ := approx v _ hF x hx
    refine tendsto_nhds_unique ((tendsto_deg1 b).mp hy).1 ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS'] with w ⟨χ, _, h2⟩
    have := hm w
    rw [show Submodule.span ℂ (Set.range w.1) = _ from h2] at this
    obtain ⟨h, hh⟩ := this
    rw [← hh, gaud_fst]
  · intro x hx i hi
    rw [← hs] at hx
    obtain ⟨y, hy, hm⟩ := approx v _ hF x hx
    refine tendsto_nhds_unique (((tendsto_deg1 b).mp hy).2 i) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS'] with w ⟨χ, _, h2⟩
    have := hm w
    rw [show Submodule.span ℂ (Set.range w.1) = _ from h2] at this
    obtain ⟨h, hh⟩ := this
    rw [← hh, gaud_snd_not b χ h i hi]
  · refine ⟨(0, fun i => if u i = ((1 : ℂ) : OnePoint ℂ) then 1 else 0), ?_, ?_⟩
    · rw [← hs]
      refine lim_mem v hv _ hF (fun _ => _) _ tendsto_const_nhds ?_
      filter_upwards [hS'] with w ⟨χ, h1, h2⟩
      rw [show Submodule.span ℂ (Set.range w.1) = _ from h2]
      refine ⟨χ, Prod.ext rfl (funext fun i => ?_)⟩
      by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · rw [gaud_snd_mem b χ χ i hi, inv_mul_cancel₀ (h1 i hi)]; simp [hi]
      · rw [gaud_snd_not b χ χ i hi]; simp [hi]
    · intro i hi; simp [hi]

theorem reg_mem {u : ι → OnePoint ℂ} {x : Deg1 b} (hx : x ∈ regPart b u) :
    x.1 ∈ perp P u ∧ x = ham b (fun i => frac (u i)) x.1 := by
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨hk, rfl⟩

theorem reg_disj [P.IsRootSystem] {u : ι → OnePoint ℂ}
    (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG : G ∈ closure (gaudinSet b u)) : Disjoint (regPart b u) G.1 := by
  rw [Submodule.disjoint_def]
  intro x hx hxG
  rw [(reg_mem b hx).2, (gaud_limit b G hG).1 x hxG, map_zero]

theorem reg_finrank (u : ι → OnePoint ℂ) :
    finrank ℂ (regPart b u) = finrank ℂ (perp P u) := by
  have h1 : regPart b u =
      LinearMap.range (ham b (fun i => frac (u i)) ∘ₗ (perp P u).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  rw [h1]
  exact LinearMap.finrank_range_of_inj
    (fun x y hxy => Subtype.ext (ham_inj b (fun i => frac (u i)) hxy))

theorem sum_finrank [P.IsRootSystem] {u : ι → OnePoint ℂ}
    (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG : G ∈ closure (gaudinSet b u)) :
    finrank ℂ (regPart b u ⊔ G.1 : Submodule ℂ (Deg1 b)) = finrank ℂ N := by
  have := fd_N b
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (regPart b u) G.1
  rw [(reg_disj b G hG).eq_bot, finrank_bot, reg_finrank, G.2] at h1
  have h2 := finrank_perp b u
  omega

theorem claim3 [P.IsRootSystem] {u : ι → OnePoint ℂ} (huT : u ∈ Tbar P)
    (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG : G ∈ closure (gaudinSet b u)) (L0 : Gr (finrank ℂ N) (Deg1 b))
    (hL0 : L0.1 = regPart b u ⊔ G.1) : L0 ∈ closure (betheSet b) := by
  have := fd_N b
  have hu := tbar_symY huT
  obtain ⟨p, hp1, hp2⟩ := exists_proj (perp P u)
  obtain ⟨v, hv, hs, F, hF, hS⟩ := ultra_frame _ G hG
  let H : perp P u →ₗ[ℂ] Deg1 b := ham b (fun i => frac (u i)) ∘ₗ (perp P u).subtype
  have hH : LinearMap.range H = regPart b u := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  let f : (Fin (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) →
      Deg1 b) → (perp P u × (Fin (finrank ℂ (Submodule.span ℂ
        (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) → ℂ)) →ₗ[ℂ] Deg1 b :=
    fun w => H.coprod (Fintype.linearCombination ℂ w)
  have hfr : ∀ w, LinearMap.range (f w) = regPart b u ⊔ Submodule.span ℂ (Set.range w) := by
    intro w
    rw [LinearMap.range_coprod, hH, Fintype.range_linearCombination]
  rw [← closure_closure]
  refine conv_map (F := (F : Filter _)) ?_ (closure (betheSet b)) (f v) ?_
    (fun w : {v : Fin _ → Deg1 b // LinearIndependent ℂ v} => f w.1) ?_ ?_ L0 ?_
  · rw [Module.finrank_prod, Module.finrank_fin_fun, add_comm]; exact finrank_perp b u
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, c⟩ h0
    have h1 : H k + Fintype.linearCombination ℂ v c = 0 := h0
    have h2 : Fintype.linearCombination ℂ v c ∈ G.1 := by
      rw [← hs, ← Fintype.range_linearCombination]; exact ⟨c, rfl⟩
    have h3 := (gaud_limit b G hG).1 _ h2
    have h4 : (k : N) = 0 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_add, h3, add_zero] at this
      exact this
    have h5 : k = 0 := Subtype.ext h4
    rw [h5, map_zero, zero_add, Fintype.linearCombination_apply] at h1
    have h6 := Fintype.linearIndependent_iff.mp hv c h1
    rw [h5, show c = 0 from funext h6]; rfl
  · rintro ⟨k, c⟩
    have h1 : ∀ w, f w (k, c) = H k + ∑ i, c i • w i := by
      intro w
      simp only [f, LinearMap.coprod_apply, Fintype.linearCombination_apply]
    simp only [h1]
    exact (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hF i).const_smul _).const_add _
  · filter_upwards [hS] with w ⟨χ, h1, h2⟩
    have h2' : Submodule.span ℂ (Set.range w.1) = LinearMap.range (gaudinMap b u χ) := h2
    have h3 : LinearMap.range (f w.1) = LinearMap.range (comb b (fun i => frac (u i)) u χ p) := by
      rw [hfr, h2', comb_range b hu h1 _ hp1 hp2]; rfl
    refine ⟨⟨LinearMap.range (f w.1), ?_⟩, ?_, rfl⟩
    · rw [h3]; exact comb_finrank b hu h1 _ hp1 hp2
    · refine claim2 b huT χ h1 _ ?_
      change LinearMap.range (f w.1) = _
      rw [hfr, h2']
  · rw [hfr, hs, hL0]

theorem claim4 [P.IsRootSystem] (L : Gr (finrank ℂ N) (Deg1 b)) (hL : L ∈ closure (betheSet b)) :
    ∃ u ∈ Tbar P, ∃ G ∈ closure (gaudinSet b u), L.1 = regPart b u ⊔ G.1 := by
  classical
  have := fd_N b
  obtain ⟨v, hv, hs, F, hF, hS⟩ := ultra_frame _ L hL
  have hC0 : ∀ w : {v : Fin (finrank ℂ N) → Deg1 b // LinearIndependent ℂ v}, ∃ C : Torus P,
      frameSpan _ _ w ∈ betheSet b →
        IsRegular P C ∧ Submodule.span ℂ (Set.range w.1) = bethe b C := by
    intro w
    by_cases h : frameSpan _ _ w ∈ betheSet b
    · obtain ⟨C, h1, h2⟩ := h
      exact ⟨C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose Cf hCf using hC0
  have hC : ∀ᶠ w in (F : Filter _), IsRegular P (Cf w) ∧
      Submodule.span ℂ (Set.range w.1) = bethe b (Cf w) := by
    filter_upwards [hS] with w hw using hCf w hw
  let Φ : {v : Fin (finrank ℂ N) → Deg1 b // LinearIndependent ℂ v} → ι → OnePoint ℂ :=
    fun w i => ((ex P (Cf w) i : ℂ) : OnePoint ℂ)
  obtain ⟨u, hu0⟩ : ∃ u, Tendsto Φ (F : Filter _) (𝓝 u) :=
    by
    have h0 := (F.map Φ).le_nhds_lim
    rw [Ultrafilter.coe_map] at h0
    exact ⟨_, h0⟩
  have hT : ∀ i, Tendsto (fun w => ((ex P (Cf w) i : ℂ) : OnePoint ℂ)) (F : Filter _) (𝓝 (u i)) :=
    fun i => tendsto_pi_nhds.mp hu0 i
  have huT : u ∈ Tbar P :=
    mem_closure_of_tendsto hu0 (Eventually.of_forall fun w => ⟨Cf w, rfl⟩)
  have hu := tbar_symY huT
  let c : {v : Fin (finrank ℂ N) → Deg1 b // LinearIndependent ℂ v} → ι → ℂ :=
    fun w i => ex P (Cf w) i / (ex P (Cf w) i - 1)
  have he1 : ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) →
      Tendsto (fun w => ex P (Cf w) i) (F : Filter _) (𝓝 1) := by
    intro i hi
    have := hT i
    rw [hi, coeT] at this
    exact this
  -- approximation of elements of L
  have happ : ∀ x0 ∈ L.1, ∃ x : {v : Fin (finrank ℂ N) → Deg1 b // LinearIndependent ℂ v} → Deg1 b,
      Tendsto x (F : Filter _) (𝓝 x0) ∧
        ∀ᶠ w in (F : Filter _), ∀ i, (x w).2 i = -(c w i) * P.root' i (x w).1 := by
    intro x0 hx0
    rw [← hs] at hx0
    obtain ⟨x, hx, hm⟩ := approx v _ hF x0 hx0
    refine ⟨x, hx, ?_⟩
    filter_upwards [hC] with w ⟨_, h2⟩ i
    have := hm w
    rw [h2] at this
    obtain ⟨h, hh⟩ := this
    rw [← hh]; rfl
  -- Step B
  have hB : ∀ x0 ∈ L.1, x0.1 ∈ perp P u := by
    intro x0 hx0
    obtain ⟨x, hx, hm⟩ := happ x0 hx0
    have hx' := (tendsto_deg1 b).mp hx
    apply perp_of_pos b hu
    intro i hi
    have h1 : Tendsto (fun w => P.root' i (x w).1) (F : Filter _) (𝓝 (P.root' i x0.1)) :=
      ((root'_cont b i).tendsto _).comp hx'.1
    refine tendsto_nhds_unique h1 ?_
    have h2 := ((hx'.2 i).neg.mul ((he1 i hi).sub_const 1)).mul ((he1 i hi).inv₀ one_ne_zero)
    have h3 : (-x0.2 i * ((1 : ℂ) - 1)) * (1 : ℂ)⁻¹ = 0 := by ring
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [hm, hC] with w hw ⟨hreg, _⟩
    rw [hw i]
    have e1 := ex_ne P (Cf w) i
    have e2 : ex P (Cf w) i - 1 ≠ 0 := sub_ne_zero.mpr (hreg i)
    simp only [c]
    field_simp
  -- Step A
  have hA : ∀ k ∈ perp P u, ham b (fun i => frac (u i)) k ∈ L.1 := by
    intro k hk
    rw [← hs]
    refine lim_mem v hv _ hF (fun w => ham b (c w) k) _ ?_ ?_
    · rw [tendsto_deg1]
      refine ⟨tendsto_const_nhds, fun i => ?_⟩
      simp only [ham_snd]
      by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · rw [mem_perp.mp hk i hi]; simp
      · exact (fracT hi (hT i)).neg.mul_const _
    · filter_upwards [hC] with w ⟨_, h2⟩
      rw [h2]
      exact ⟨k, rfl⟩
  -- Step C
  let G0 : Submodule ℂ (Deg1 b) := L.1 ⊓ LinearMap.ker (LinearMap.fst ℂ N ({i // b.IsPos i} → ℂ))
  have hG0 : ∀ x, x ∈ G0 ↔ x ∈ L.1 ∧ x.1 = 0 := fun x => Iff.rfl
  have hsum : L.1 = regPart b u ⊔ G0 := by
    apply le_antisymm
    · intro x hx
      have h1 := hB x hx
      have h2 := hA _ h1
      have h3 : x = ham b (fun i => frac (u i)) x.1 + (x - ham b (fun i => frac (u i)) x.1) := by abel
      rw [h3]
      refine Submodule.add_mem_sup ⟨x.1, h1, rfl⟩ ((hG0 _).mpr ⟨Submodule.sub_mem _ hx h2, ?_⟩)
      rw [Prod.fst_sub, ham_fst, sub_self]
    · rw [sup_le_iff]
      constructor
      · rintro _ ⟨k, hk, rfl⟩; exact hA k hk
      · exact inf_le_left
  have hinf : regPart b u ⊓ G0 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rw [(reg_mem b h1).2, ((hG0 x).mp h2).2, map_zero]
    exact Submodule.zero_mem _
  have hrank : finrank ℂ G0 =
      finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (regPart b u) G0
    rw [hinf, finrank_bot, reg_finrank, ← hsum, L.2] at h1
    have h2 := finrank_perp b u
    omega
  refine ⟨u, huT, ⟨G0, hrank⟩, ?_, hsum⟩
  -- Step D
  obtain ⟨g, δ, hδ, hg⟩ := loglift b {i | u i = ((1 : ℂ) : OnePoint ℂ)}
  let χ : {v : Fin (finrank ℂ N) → Deg1 b // LinearIndependent ℂ v} → N :=
    fun w => g fun i => Complex.log (ex P (Cf w) i)
  have hχ : ∀ᶠ w in (F : Filter _), ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) →
      P.root' i (χ w) = Complex.log (ex P (Cf w) i) := by
    have h1 : ∀ᶠ w in (F : Filter _), ∀ i : {i // i ∈ {i | u i = ((1 : ℂ) : OnePoint ℂ)}},
        ‖Complex.log (ex P (Cf w) i)‖ < δ := by
      rw [eventually_all]
      intro i
      have h2 := (Complex.hasDerivAt_log (z := 1) (by simp)).continuousAt.tendsto.comp (he1 i i.2)
      rw [Complex.log_one] at h2
      have h3 := h2.norm
      rw [norm_zero] at h3
      exact h3.eventually_lt_const hδ
    filter_upwards [h1] with w hw i hi
    exact hg (Cf w) hw ⟨i, hi⟩
  have hreg : ∀ᶠ w in (F : Filter _), RegY P u (χ w) := by
    filter_upwards [hχ, hC] with w h1 ⟨h2, _⟩ i hi h0
    rw [h1 i hi] at h0
    apply h2 i
    rw [← Complex.exp_log (ex_ne P (Cf w) i), h0, Complex.exp_zero]
  let B := finBasisOfFinrankEq ℂ G0 hrank
  have hBmem : ∀ j, (B j : Deg1 b) ∈ L.1 ∧ (B j : Deg1 b).1 = 0 := fun j => (hG0 _).mp (B j).2
  choose x hx hm using fun j => happ (B j : Deg1 b) (hBmem j).1
  have hspan : Submodule.span ℂ (Set.range fun j => (B j : Deg1 b)) = G0 := by
    have : (Set.range fun j => (B j : Deg1 b)) = G0.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine conv_frame (F := (F : Filter _)) (gaudinSet b u) (fun j => (B j : Deg1 b))
    (B.linearIndependent.map' G0.subtype (by simp))
    (fun w j => gaudinMap b u (χ w) (-(x j w).1)) ?_ ?_ _ hspan.symm
  · intro j
    have hx' := (tendsto_deg1 b).mp (hx j)
    rw [tendsto_deg1]
    refine ⟨?_, fun i => ?_⟩
    · simp only [gaud_fst]; rw [(hBmem j).2]; exact tendsto_const_nhds
    · by_cases hi : u i = ((1 : ℂ) : OnePoint ℂ)
      · have h1 := (hx'.2 i).mul (log_ratio (he1 i hi) (hC.mono fun w hw => hw.1 i))
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hm j, hC, hχ, hreg] with w hw ⟨hr, _⟩ h2 h3
        rw [gaud_snd_mem b _ _ i hi, hw i, h2 i hi, map_neg]
        have e1 := ex_ne P (Cf w) i
        have e2 : ex P (Cf w) i - 1 ≠ 0 := sub_ne_zero.mpr (hr i)
        have e3 : Complex.log (ex P (Cf w) i) ≠ 0 := by
          rw [← h2 i hi]; exact h3 i hi
        simp only [c]
        field_simp
      · simp only [gaud_snd_not b _ _ i hi]
        have h1 : Tendsto (fun w => P.root' i (x j w).1) (F : Filter _)
            (𝓝 (P.root' i (B j : Deg1 b).1)) := ((root'_cont b i).tendsto _).comp hx'.1
        have h2 := (fracT hi (hT i)).neg.mul h1
        rw [(hBmem j).2, map_zero, mul_zero] at h2
        have h3 : (B j : Deg1 b).2 i = 0 := by
          refine tendsto_nhds_unique (hx'.2 i) (h2.congr' ?_)
          filter_upwards [hm j] with w hw
          rw [hw i]
        rw [h3]; exact tendsto_const_nhds
  · filter_upwards [hreg] with w hw hli
    refine ⟨⟨LinearMap.range (gaudinMap b u (χ w)), gaud_finrank b hu hw⟩, ⟨χ w, hw, rfl⟩, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · rw [finrank_span_eq_card hli, gaud_finrank b hu hw, Fintype.card_fin]

theorem pos_cover [P.IsRootSystem] {u u' : ι → OnePoint ℂ} (hu : SymY P u) (hu' : SymY P u')
    (h : ∀ i : {i // b.IsPos i}, u i = ((1 : ℂ) : OnePoint ℂ) → u' i = ((1 : ℂ) : OnePoint ℂ)) (i : ι)
    (hi : u i = ((1 : ℂ) : OnePoint ℂ)) : u' i = ((1 : ℂ) : OnePoint ℂ) := by
  by_cases hp : b.IsPos i
  · exact h ⟨i, hp⟩ hi
  · obtain ⟨j, hj⟩ := exists_neg P i
    exact hu' j i (by rw [hj, neg_neg]) (h ⟨j, (pos_of_neg b hj).mpr hp⟩ (hu i j hj hi))

theorem uniq [P.IsRootSystem] {u u' : ι → OnePoint ℂ} (huT : u ∈ Tbar P) (huT' : u' ∈ Tbar P)
    (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG : G ∈ closure (gaudinSet b u))
    (G' : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u' i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
    (hG' : G' ∈ closure (gaudinSet b u'))
    (h : regPart b u ⊔ G.1 = regPart b u' ⊔ G'.1) :
    (∀ i, u i = ((1 : ℂ) : OnePoint ℂ) ↔ u' i = ((1 : ℂ) : OnePoint ℂ)) ∧ G.1 = G'.1 ∧
      ∀ i, P.root i ∉ Submodule.span ℂ (P.root '' {j | u j = ((1 : ℂ) : OnePoint ℂ)}) →
        u i = u' i := by
  have hu := tbar_symY huT
  have hu' := tbar_symY huT'
  have char : ∀ {u : ι → OnePoint ℂ}
      (G : Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)}))) (Deg1 b))
      (_ : G ∈ closure (gaudinSet b u)) (x : Deg1 b), x ∈ regPart b u ⊔ G.1 →
      ∃ g ∈ G.1, x = ham b (fun i => frac (u i)) x.1 + g := by
    intro u G hG x hx
    obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨g, hg, ?_⟩
    rw [Prod.fst_add, (gaud_limit b G hG).1 g hg, add_zero, ← (reg_mem b ha).2]
  have hGG : G.1 = G'.1 := by
    apply le_antisymm
    · intro x hx
      have h1 : x ∈ regPart b u' ⊔ G'.1 := by rw [← h]; exact Submodule.mem_sup_right hx
      obtain ⟨g, hg, hxg⟩ := char G' hG' x h1
      rw [(gaud_limit b G hG).1 x hx, map_zero, zero_add] at hxg
      rw [hxg]; exact hg
    · intro x hx
      have h1 : x ∈ regPart b u ⊔ G.1 := by rw [h]; exact Submodule.mem_sup_right hx
      obtain ⟨g, hg, hxg⟩ := char G hG x h1
      rw [(gaud_limit b G' hG').1 x hx, map_zero, zero_add] at hxg
      rw [hxg]; exact hg
  have hY : ∀ i, u i = ((1 : ℂ) : OnePoint ℂ) ↔ u' i = ((1 : ℂ) : OnePoint ℂ) := by
    intro i
    constructor
    · refine pos_cover b hu hu' (fun i hi => ?_) i
      by_contra hcon
      obtain ⟨c, hc, hc1⟩ := (gaud_limit b G hG).2.2
      rw [hGG] at hc
      have h1 := (gaud_limit b G' hG').2.1 c hc i hcon
      rw [hc1 i hi] at h1
      exact one_ne_zero h1
    · refine pos_cover b hu' hu (fun i hi => ?_) i
      by_contra hcon
      obtain ⟨c, hc, hc1⟩ := (gaud_limit b G' hG').2.2
      rw [← hGG] at hc
      have h1 := (gaud_limit b G hG).2.1 c hc i hcon
      rw [hc1 i hi] at h1
      exact one_ne_zero h1
  refine ⟨hY, hGG, ?_⟩
  have hfr : ∀ i : {i // b.IsPos i},
      P.root i ∉ Submodule.span ℂ (P.root '' {j | u j = ((1 : ℂ) : OnePoint ℂ)}) →
      frac (u i) = frac (u' i) := by
    intro i hi
    obtain ⟨k, hk, hne⟩ := exists_perp_ne b u i hi
    have hi1 : u i ≠ ((1 : ℂ) : OnePoint ℂ) := fun h1 => hi (Submodule.subset_span ⟨i, h1, rfl⟩)
    have hi2 : u' i ≠ ((1 : ℂ) : OnePoint ℂ) := fun h1 => hi1 ((hY i).mpr h1)
    have h1 : ham b (fun i => frac (u i)) k ∈ regPart b u' ⊔ G'.1 := by
      rw [← h]; exact Submodule.mem_sup_left ⟨k, hk, rfl⟩
    obtain ⟨g, hg, hxg⟩ := char G' hG' _ h1
    have h2 := congrFun (congrArg Prod.snd hxg) i
    rw [Prod.snd_add, Pi.add_apply, (gaud_limit b G' hG').2.1 g hg i hi2, add_zero, ham_snd, ham_snd,
      ham_fst] at h2
    exact neg_injective (mul_right_cancel₀ hne h2)
  intro i hi
  have hi1 : u i ≠ ((1 : ℂ) : OnePoint ℂ) := fun h1 => hi (Submodule.subset_span ⟨i, h1, rfl⟩)
  have hi2 : u' i ≠ ((1 : ℂ) : OnePoint ℂ) := fun h1 => hi1 ((hY i).mpr h1)
  apply frac_inj hi1 hi2
  by_cases hp : b.IsPos i
  · exact hfr ⟨i, hp⟩ hi
  · obtain ⟨j, hj⟩ := exists_neg P i
    have hj' : P.root j ∉ Submodule.span ℂ (P.root '' {j | u j = ((1 : ℂ) : OnePoint ℂ)}) := by
      rw [hj]; intro h1; exact hi (by simpa using Submodule.neg_mem _ h1)
    have h1 := hfr ⟨j, (pos_of_neg b hj).mpr hp⟩ hj'
    have h2 := tbar_frac_neg huT hj hi1
    have h3 := tbar_frac_neg huT' hj hi2
    have h4 : 1 - frac (u i) = 1 - frac (u' i) := by rw [← h2, ← h3]; exact h1
    linear_combination -h4

end Final

end BL

open OMA.S_arxiv_2512_23478_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478_c2.main := by
  intro ι M N _ _ _ _ _ _ _ _ _ P _ _ _ b
  refine ⟨⟨BL.gen_inj b, BL.gen_range b⟩, ?_, ?_, ?_⟩
  · ext L
    constructor
    · rintro ⟨L', hL', rfl⟩
      exact BL.claim4 b L' hL'
    · rintro ⟨u, hu, G, hG, hL⟩
      exact ⟨⟨L, by rw [hL]; exact BL.sum_finrank b G hG⟩, BL.claim3 b hu G hG _ hL, rfl⟩
  · intro u _ G hG
    exact BL.reg_disj b G hG
  · intro u hu u' hu' G hG G' hG' h
    exact BL.uniq b hu hu' G hG G' hG' h
