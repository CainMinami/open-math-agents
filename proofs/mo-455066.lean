import OMAStatements.S_mo_455066
import Mathlib

/-!
# Uniformly bounded groups of compact perturbations of the identity

We seek an invariant positive form between two fixed positive scalar multiples
of the identity. Weak operator compactness reduces this problem to finitely
generated groups. After normalizing one form in a minimal family to be the
identity, we remove the subspace on which all group elements preserve its
inner products. On the remaining space, zero belongs to the simultaneous
weak operator closure of the operators and their inverses.

The main step is to produce a nonidentity compact perturbation whose conjugates
fix every form in the family. For noncommuting elements close to the identity
we iterate commutators and extract a finite-rank motion by taking limits of
powers. Finally, a finite sum of spectral subspaces detects every translate of
one nonzero eigenspace. This contradicts the weak operator limit zero.
-/

/- ## Weak limits and compact factors -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

abbrev Op (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] := F →L[ℂ] F
abbrev Wo (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] := F →WOT[ℂ] F

theorem ulim {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (u : Ultrafilter ι) (f : ι → X)
    (hf : ∀ᶠ i in (u : Filter ι), f i ∈ s) :
    ∃ x ∈ s, Tendsto f u (𝓝 x) :=
  hs.ultrafilter_le_nhds' (u.map f) hf

def Weakly (l : Filter ι) (v : ι → E) (x : E) : Prop :=
  ∀ y : E, Tendsto (fun i => ⟪y, v i⟫_ℂ) l (𝓝 ⟪y, x⟫_ℂ)

theorem weakLimit (u : Ultrafilter ι) (v : ι → E)
    (hv : ∀ᶠ i in (u : Filter ι), ‖v i‖ ≤ M) :
    ∃ x : E, ‖x‖ ≤ M ∧ Weakly u v x := by
  let D := InnerProductSpace.toDual ℂ E
  let f : ι → WeakDual ℂ E := fun i => StrongDual.toWeakDual (D (v i))
  obtain ⟨p,hp,ht⟩ := ulim (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) M) u f
    (by
      filter_upwards [hv] with i hi
      change D (v i) ∈ Metric.closedBall (0 : StrongDual ℂ E) M
      simpa [Metric.mem_closedBall] using hi)
  refine ⟨D.symm (WeakDual.toStrongDual p), ?_, ?_⟩
  · change WeakDual.toStrongDual p ∈ Metric.closedBall (0 : StrongDual ℂ E) M at hp
    simpa [Metric.mem_closedBall] using hp
  intro y
  have h : Tendsto (fun i => ⟪v i, y⟫_ℂ) u (𝓝 (WeakDual.toStrongDual p y)) :=
    ((WeakDual.eval_continuous y).tendsto p).comp ht
  rw [show ⟪y, D.symm (WeakDual.toStrongDual p)⟫_ℂ = conj (WeakDual.toStrongDual p y) by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]]
  simpa only [Function.comp_def, inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp h

omit [CompleteSpace E] in
theorem Weakly.unique {l : Filter ι} [l.NeBot] {v : ι → E} {x y : E}
    (hx : Weakly l v x) (hy : Weakly l v y) : x = y :=
  ext_inner_left ℂ fun z => tendsto_nhds_unique (hx z) (hy z)

theorem Weakly.map {l : Filter ι} {v : ι → E} {x : E}
    (hx : Weakly l v x) (A : Op E) : Weakly l (fun i => A (v i)) (A x) := by
  intro y
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hx (ContinuousLinearMap.adjoint A y)

omit [CompleteSpace E] in
theorem strongWeak {l : Filter ι} {v : ι → E} {x : E}
    (hx : Tendsto v l (𝓝 x)) : Weakly l v x :=
  fun _ => tendsto_const_nhds.inner hx

theorem wotLimit (u : Ultrafilter ι) (v : ι → Op E) (hM : 0 ≤ M)
    (hv : ∀ᶠ i in (u : Filter ι), ‖v i‖ ≤ M) :
    ∃ A : Op E, ‖A‖ ≤ M ∧ Tendsto (fun i => ofCLM (v i)) u (𝓝 (ofCLM A)) := by
  have hh (x : E) : ∃ y : E, ‖y‖ ≤ M * ‖x‖ ∧ Weakly u (fun i => v i x) y := by
    apply weakLimit
    filter_upwards [hv] with i hi
    exact (v i).le_of_opNorm_le hi x
  choose f hb hf using hh
  let T : E →ₗ[ℂ] E :=
    { toFun := f
      map_add' := by
        intro x y
        apply (hf (x+y)).unique
        intro z
        simpa only [map_add, inner_add_right] using (hf x z).add (hf y z)
      map_smul' := by
        intro c x
        apply (hf (c • x)).unique
        intro z
        simpa only [map_smul, inner_smul_right, RingHom.id_apply] using
          (hf x z).const_mul c }
  exact ⟨T.mkContinuous M hb, T.mkContinuous_norm_le hM hb,
    tendsto_iff_forall_inner_apply_tendsto.mpr hf⟩

theorem wotBall (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hM : 0 ≤ M) : IsCompact {A : Wo E | ‖A.toCLM‖ ≤ M} := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro u hu
  obtain ⟨A,hA,ht⟩ := wotLimit u (fun B => B.toCLM) hM hu
  exact ⟨ofCLM A,hA,ht⟩

theorem compactWeak (u : Ultrafilter ι) {v : ι → E} {x : E} {A : Op E}
    (hA : IsCompactOperator A) (hv : ∀ᶠ i in (u : Filter ι), ‖v i‖ ≤ M)
    (hx : Weakly u v x) : Tendsto (fun i => A (v i)) u (𝓝 (A x)) := by
  obtain ⟨z,_,hz⟩ := ulim (hA.isCompact_closure_image_closedBall M) u
    (fun i => A (v i)) (by
      filter_upwards [hv] with i hi
      exact subset_closure ⟨v i, by simpa [Metric.mem_closedBall] using hi, rfl⟩)
  rwa [← (strongWeak hz).unique (hx.map A)]

theorem fromRange {X : Type} [TopologicalSpace X] {f : ι → X} {x : X}
    (h : x ∈ closure (range f)) : ∃ u : Ultrafilter ι, Tendsto f u (𝓝 x) := by
  have h' : MapClusterPt x ⊤ f := by
    rwa [MapClusterPt, Filter.map_top, ← mem_closure_iff_clusterPt]
  obtain ⟨u,_,hu⟩ := mapClusterPt_iff_ultrafilter.mp h'
  exact ⟨u,hu⟩

omit [CompleteSpace E] in
theorem vary {l : Filter ι} {v : ι → E} {x : E} {T : ι → Op E}
    (h : ∀ᶠ i in l, ‖T i‖ ≤ M) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => T i (v i) - T i x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => M * ‖v i - x‖) l (𝓝 0) by
      simpa using ((hv.sub_const x).norm.const_mul M))
  filter_upwards [h] with i hi
  rw [← map_sub]
  exact (T i).le_of_opNorm_le hi _

omit [CompleteSpace E] in
theorem strongVary {l : Filter ι} {v : ι → E} {x y : E} {T : ι → Op E}
    (h : ∀ᶠ i in l, ‖T i‖ ≤ M) (hv : Tendsto v l (𝓝 x))
    (ht : Tendsto (fun i => T i x) l (𝓝 y)) :
    Tendsto (fun i => T i (v i)) l (𝓝 y) := by
  simpa using (vary h hv).add ht

omit [CompleteSpace E] in
theorem normZero (u : Ultrafilter ι) (T : ι → Op E)
    (h : ∀ v : ι → E, (∀ i, ‖v i‖ ≤ 1) →
      Tendsto (fun i => T i (v i)) u (𝓝 0)) :
    Tendsto T u (𝓝 0) := by
  have step (i : ι) : ∃ x : E, ‖x‖ ≤ 1 ∧ ‖T i‖ ≤ 2 * ‖T i x‖ := by
    by_cases hz : T i = 0
    · exact ⟨0,by simp,by simp [hz]⟩
    by_contra! hc
    have hn : 0 < ‖T i‖ := norm_pos_iff.mpr hz
    have : ‖T i‖ ≤ ‖T i‖ / 2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      linarith [hc x hx.le]
    linarith
  choose v hv hm using step
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hm (by simpa using (h v hv).norm.const_mul 2)

theorem sandwich (u : Ultrafilter ι) {T : ι → Op E} {K L : Op E}
    (hk : IsCompactOperator K) (hl : IsCompactOperator L)
    (hb : ∀ᶠ i in (u : Filter ι), ‖T i‖ ≤ M)
    (ht : Tendsto (fun i => ofCLM (T i)) u (𝓝 0)) :
    Tendsto (fun i => K * T i * L) u (𝓝 0) := by
  apply normZero
  intro v hv
  obtain ⟨x,_,hx⟩ := weakLimit u v (Eventually.of_forall hv)
  have ht' : Weakly u (fun i => T i (L x)) 0 :=
    tendsto_iff_forall_inner_apply_tendsto.mp ht (L x)
  have hz := compactWeak u hk (M := M * ‖L x‖)
    (hb.mono fun i hi => (T i).le_of_opNorm_le hi _) ht'
  have hv' := (K.continuous.tendsto _).comp
    (vary hb (compactWeak u hl (Eventually.of_forall hv) hx))
  simpa only [Function.comp_def, map_sub, map_zero, sub_add_cancel, add_zero,
    mul_apply_eq_comp] using hv'.add hz

theorem strongCompact (u : Ultrafilter ι) {T : ι → Op E} {L : Op E}
    (hl : IsCompactOperator L) (hb : ∀ᶠ i in (u : Filter ι), ‖T i‖ ≤ M)
    (ht : ∀ x, Tendsto (fun i => T i x) u (𝓝 0)) :
    Tendsto (fun i => T i * L) u (𝓝 0) := by
  apply normZero
  intro v hv
  obtain ⟨x,_,hx⟩ := weakLimit u v (Eventually.of_forall hv)
  exact strongVary (T := T) (v := fun i => L (v i)) hb (compactWeak u hl (Eventually.of_forall hv) hx) (ht _)

omit [CompleteSpace E]
theorem invL (ρ : Γ →* Op E) (g : Γ) : ρ g⁻¹ * ρ g = 1 := by
  rw [← map_mul,inv_mul_cancel,map_one]

theorem invR (ρ : Γ →* Op E) (g : Γ) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

theorem undo (ρ : Γ →* Op E) (g : Γ) (x : E) : ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply_eq_comp,invL,one_apply_eq_self]

theorem lower (ρ : Γ →* Op E) (h : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) (x : E) :
    ‖x‖ ≤ M * ‖ρ g x‖ :=
  by simpa only [undo] using (ρ g⁻¹).le_of_opNorm_le (h g⁻¹) (ρ g x)

end Thin
end

/- ## Positive forms, uniform bounds and factorization -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def act (A : Op E) (B : Wo E) : Wo E :=
  star (ofCLM A) * B * ofCLM A

theorem act_cont (A : Op E) : Continuous (act A) :=
  (continuous_id.const_mul _).mul_const _

theorem act_mul (A T : Op E) (B : Wo E) : act (A * T) B = act T (act A B) := by
  simp only [act, ofCLM_mul, star_mul, mul_assoc]

theorem act_one (B : Wo E) : act (1 : Op E) B = B := by simp [act]

theorem act_aff (A : Op E) (B D : Wo E) (s t : ℝ) :
    act A (s • B + t • D) = s • act A B + t • act A D := by
  apply toCLM_injective
  simp only [act, toCLM_mul, toCLM_add, toCLM_smul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc]

theorem coeff (A : Op E) (B : Wo E) (x y : E) :
    ⟪x, act A B y⟫_ℂ = ⟪A x, B (A y)⟫_ℂ := by
  exact ContinuousLinearMap.adjoint_inner_right A x (B (A y))

def quad (B : Wo E) (x : E) := Complex.re ⟪B x, x⟫_ℂ

theorem quad_act (A : Op E) (B : Wo E) (x : E) :
    quad (act A B) x = quad B (A x) := by
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left A x (B (A x)))

omit [CompleteSpace E] in
theorem quad_one (x : E) : quad 1 x = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem quad_cont (x : E) : Continuous (fun B : Wo E => quad B x) := by
  have h := continuous_iff.mp (continuous_id : Continuous (fun B : Wo E => B)) x x
  simpa only [Function.comp_def, id_eq, inner_conj_symm, quad] using
    Complex.continuous_re.comp (Complex.continuous_conj.comp h)

omit [CompleteSpace E] in
theorem quad_aff (B D : Wo E) (x : E) (s t : ℝ) :
    quad (s • B + t • D) x = s * quad B x + t * quad D x := by
  change RCLike.re ⟪s • B x + t • D x,x⟫_ℂ = _
  rw [inner_add_left, map_add, RCLike.real_smul_eq_coe_smul (K := ℂ) s,
    RCLike.real_smul_eq_coe_smul (K := ℂ) t, inner_smul_left, inner_smul_left,
    RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  rfl

structure Good (M : ℝ) (B : Wo E) : Prop where
  sa : star B = B
  bd : ‖B.toCLM‖ ≤ M^2
  lo : ∀ x, ‖x‖^2 ≤ M^2 * quad B x

theorem Good.pos {B : Wo E} (h : Good M B) (hM : 0 < M) : 0 ≤ B.toCLM := by
  refine (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨congrArg toCLM h.sa, ?_⟩)
  intro x
  change 0 ≤ quad B x
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.lo x)) (by positivity : 0 < M^2)

theorem Good.unit {B : Wo E} (h : Good M B) (hM : 0 < M) : IsUnit B.toCLM := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := ⟨(M^2)⁻¹,by positivity⟩) (show 0 < (M^2)⁻¹ by positivity)
  intro x
  change ‖x‖^2 * (M^2)⁻¹ ≤ ‖⟪B x,x⟫_ℂ‖
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (h.lo x).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))

theorem gram (A : Op E) (x : E) :
    quad (ofCLM (star A * A)) x = ‖A x‖^2 :=
  (A.apply_norm_sq_eq_inner_adjoint_left x).symm

theorem Good.factor {B : Wo E} (h : Good M B) (hM : 0 < M) :
    ∃ S : (Op E)ˣ, star (S : Op E) * (S : Op E) = B.toCLM ∧
      ‖(S : Op E)‖ ≤ M ∧ ‖(↑S⁻¹ : Op E)‖ ≤ M := by
  have hu := (CFC.isUnit_sqrt_iff B.toCLM (h.pos hM)).mpr (h.unit hM)
  let S := hu.unit
  have hs : star (S : Op E) * (S : Op E) = B.toCLM := by
    change star (CFC.sqrt B.toCLM) * CFC.sqrt B.toCLM = _
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
      CFC.sqrt_mul_sqrt_self _ (h.pos hM)]
  have hq (x : E) : quad B x = ‖S.val x‖ ^ 2 := by
    simpa only [hs, ofCLM_toCLM] using gram (S : Op E) x
  refine ⟨S,hs,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hM.le
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [← hq,mul_pow]
    calc
      _ ≤ ‖⟪B x,x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖B x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (M^2 * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (B.toCLM.le_of_opNorm_le h.bd x) (norm_nonneg _)
      _ = _ := by ring
  · apply ContinuousLinearMap.opNorm_le_bound _ hM.le
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have hh := h.lo ((↑S⁻¹ : Op E) x)
    rw [hq, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at hh
    exact hh
end Thin
end

/- ## Minimal invariant families and the cyclic fixed point argument -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

theorem good_closed (M : ℝ) : IsClosed {B : Wo E | Good M B} := by
  have he : {B : Wo E | Good M B} = {B | star B = B} ∩ {B | ‖B.toCLM‖ ≤ M^2} ∩
      ⋂ x, {B | ‖x‖^2 ≤ M^2 * quad B x} := by
    ext B
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨⟨h.sa,h.bd⟩,h.lo⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((isClosed_eq continuous_star continuous_id).inter
    (wotBall E (sq_nonneg M)).isClosed).inter (isClosed_iInter fun x =>
      isClosed_le continuous_const ((quad_cont x).const_mul _))

theorem sa_aff {B D : Wo E} (hb : star B = B) (hd : star D = D) (a b : ℝ) :
    star (a • B + b • D) = a • B + b • D := by
  apply toCLM_injective
  change star (a • B.toCLM + b • D.toCLM) = a • B.toCLM + b • D.toCLM
  have hb' : star B.toCLM = B.toCLM := congrArg toCLM hb
  have hd' : star D.toCLM = D.toCLM := congrArg toCLM hd
  rw [star_add,star_smul,star_smul,star_trivial a,star_trivial b,hb',hd']

theorem good_convex (M : ℝ) : Convex ℝ {B : Wo E | Good M B} := by
  intro B hB D hD a b ha hb hab
  change Good M B at hB
  change Good M D at hD
  refine ⟨sa_aff hB.sa hD.sa a b,?_,?_⟩
  · simp only [toCLM_add,toCLM_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    calc
      _ ≤ a * M^2 + b * M^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hB.bd ha) (mul_le_mul_of_nonneg_left hD.bd hb)
      _ = _ := by rw [← add_mul,hab,one_mul]
  · intro x
    rw [quad_aff]
    calc
      _ = a * ‖x‖^2 + b * ‖x‖^2 := by rw [← add_mul,hab,one_mul]
      _ ≤ a * (M^2 * quad B x) + b * (M^2 * quad D x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hB.lo _) ha) (mul_le_mul_of_nonneg_left (hD.lo _) hb)
      _ = _ := by ring

structure Family (ρ : Γ →* Op E) (C : Set (Wo E)) : Prop where
  ne : C.Nonempty
  cp : IsCompact C
  cv : Convex ℝ C
  inv : ∀ g, ∀ B ∈ C, act (ρ g) B ∈ C

def MinFam (ρ : Γ →* Op E) (C : Set (Wo E)) : Prop :=
  Minimal (Family ρ) C

variable {ρ : Γ →* Op E} {C : Set (Wo E)}

theorem minimal_exists (h : Family ρ C) :
    ∃ D ⊆ C, MinFam ρ D := by
  refine zorn_superset_nonempty {D | Family ρ D} ?_ C h
  intro c hc hch hn
  have hh (U : Set (Wo E)) (hU : U ∈ c) : Family ρ U := hc hU
  have : Nonempty c := hn.to_subtype
  obtain ⟨U,hU⟩ := hn
  have hcl := isClosed_sInter (s := c) fun V hV => (hh V hV).cp.isClosed
  refine ⟨⋂₀ c,⟨?_,(hh U hU).cp.of_isClosed_subset hcl (sInter_subset_of_mem hU),
    convex_sInter (fun V hV => (hh V hV).cv),?_⟩,fun _ hV => sInter_subset_of_mem hV⟩
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun X hX Y hY => (hch.total hX hY).elim (fun e => ⟨X,hX,Subset.rfl,e⟩)
        (fun e => ⟨Y,hY,e,Subset.rfl⟩)) (fun V hV => (hh V hV).ne)
      (fun V hV => (hh V hV).cp) (fun V hV => (hh V hV).cp.isClosed)
  · intro g B hB
    exact mem_sInter.mpr fun V hV => (hh V hV).inv g B (mem_sInter.mp hB V hV)

theorem initial (ρ : Γ →* Op E) (hM : 0 < M) (h : ∀ g, ‖ρ g‖ ≤ M) :
    ∃ C, Family ρ C ∧ ∀ B ∈ C, Good M B := by
  let C := ⋂ g, act (ρ g) ⁻¹' {B : Wo E | Good M B}
  have hh (B : Wo E) (hB : B ∈ C) (g : Γ) : Good M (act (ρ g) B) := mem_iInter.mp hB g
  have hg (B : Wo E) (hB : B ∈ C) : Good M B := by simpa [act_one] using hh B hB 1
  refine ⟨C,⟨⟨1,?_⟩,?_,?_,?_⟩,hg⟩
  · refine mem_iInter.mpr fun g => ?_
    change Good M (act (ρ g) 1)
    refine ⟨by simp [act],?_,?_⟩
    · change ‖star (ρ g) * 1 * ρ g‖ ≤ M^2
      rw [mul_one,sq]
      exact (norm_mul_le _ _).trans (mul_le_mul (by simpa using h g) (h g)
        (norm_nonneg _) hM.le)
    · intro x
      rw [quad_act,quad_one,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (lower ρ h g x) 2
  · exact (wotBall E (sq_nonneg M)).of_isClosed_subset
      (isClosed_iInter fun g => (good_closed M).preimage (act_cont (ρ g)))
      fun B hB => (hg B hB).bd
  · intro B hB D hD s t hs ht hst
    refine mem_iInter.mpr fun g => ?_
    rw [mem_preimage, act_aff]
    exact good_convex M (hh B hB g) (hh D hD g) hs ht hst
  · intro g B hB
    refine mem_iInter.mpr fun k => ?_
    rw [mem_preimage, ← act_mul, ← map_mul]
    exact hh B hB _
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

omit [CompleteSpace E] in
theorem wo_zero (B : Wo E) : (0 : ℝ) • B = 0 := by
  apply toCLM_injective
  rw [toCLM_smul, toCLM_zero, zero_smul]

theorem cyclic {C : Set (Wo E)} (A : Op E)
    (hne : C.Nonempty) (hco : IsCompact C) (hcv : Convex ℝ C)
    (hA : ∀ B ∈ C, act A B ∈ C) : ∃ B ∈ C, act A B = B := by
  obtain ⟨B,hB⟩ := hne
  let L : Wo E →ₗ[ℝ] Wo E :=
    { toFun := act A
      map_add' := fun x y => by simpa using act_aff A x y 1 1
      map_smul' := fun c x => by simpa only [wo_zero,add_zero,RingHom.id_apply] using act_aff A x x c 0 }
  let v : ℕ → Wo E := fun n => L^[n] B
  have vs (n : ℕ) : v (n+1) = L (v n) := Function.iterate_succ_apply' L n B
  have hv (n : ℕ) : v n ∈ C := by
    induction n with
    | zero => exact hB
    | succ n ih => rw [vs]; exact hA _ ih
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  let a (n : ℕ) := ∑ i ∈ Finset.range (n+1), r n • v i
  have ha (n : ℕ) : a n ∈ C := by
    apply hcv.sum_mem (fun i _ => show 0 ≤ r n by unfold r; positivity) _ (fun i _ => hv i)
    simp [r]; exact mul_inv_cancel₀ (by positivity)
  have he (n : ℕ) : L (a n) - a n = r n • (v (n+1) - v 0) := by
    unfold a
    rw [map_sum,← Finset.sum_sub_distrib,← Finset.sum_range_sub v (n+1),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_sub,vs]
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨D,hD,hd⟩ := ulim hco u a (Eventually.of_forall ha)
  obtain ⟨Z,_,hz⟩ := ulim hco u (fun n => v (n+1)) (Eventually.of_forall fun n => hv _)
  have hr : Tendsto r u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  have ht : Tendsto (fun n => L (a n) - a n) u (𝓝 (act A D - D)) :=
    ((act_cont A).continuousAt.tendsto.comp hd).sub hd
  have ht' : Tendsto (fun n => L (a n) - a n) u (𝓝 0) := by
    simp_rw [he]
    simpa only [wo_zero] using hr.smul (hz.sub_const (v 0))
  exact ⟨D,hD,sub_eq_zero.mp (tendsto_nhds_unique ht ht')⟩

theorem metric (ρ : Γ →* Op E) (hM : 0 < M) (hb : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) :
    ∃ B : Wo E, Good M B ∧ act (ρ g) B = B := by
  obtain ⟨C,hC,hg⟩ := initial ρ hM hb
  obtain ⟨B,hB,he⟩ := cyclic (ρ g) hC.ne hC.cp hC.cv (hC.inv g)
  exact ⟨B,hg B hB,he⟩

theorem compactStar (ρ : Γ →* Op E) (hM : 0 < M) (hb : ∀ g, ‖ρ g‖ ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) (g : Γ) :
    IsCompactOperator (star (ρ g) - 1 : Op E) := by
  obtain ⟨B,hB,he⟩ := metric ρ hM hb g
  let S := (hB.unit hM).unit
  have he' : star (ρ g) * S.val * ρ g = S.val := congrArg toCLM he
  have hi : star (ρ g) * S.val = S.val * ρ g⁻¹ := by
    calc
      _ = star (ρ g) * S.val * ρ g * ρ g⁻¹ := by rw [mul_assoc _ (ρ g),invR,mul_one]
      _ = _ := by rw [he']
  have hid : star (ρ g) - 1 = S.val * (ρ g⁻¹ - 1) * (↑S⁻¹ : Op E) := by
    rw [mul_sub,sub_mul,mul_one,← hi,mul_assoc,Units.mul_inv,mul_one]
  rw [hid]
  exact ((hk g⁻¹).clm_comp S.val).comp_clm (↑S⁻¹ : Op E)
end Thin
end

/- ## Weak operator closure of pairs of mutually inverse operators -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def pairs (ρ : Γ →* Op E) : Set (Wo E × Wo E) :=
  closure (range fun g => (ofCLM (ρ g), ofCLM (ρ g⁻¹)))

def Paired (ρ : Γ →* Op E) (A B : Op E) : Prop :=
  (ofCLM A, ofCLM B) ∈ pairs ρ

variable {ρ : Γ →* Op E} {A B D F : Op E}

section
omit [CompleteSpace E]

theorem paired (ρ : Γ →* Op E) (g : Γ) : Paired ρ (ρ g) (ρ g⁻¹) :=
  subset_closure (mem_range_self (f := fun k => (ofCLM (ρ k),ofCLM (ρ k⁻¹))) g)

theorem pairOne (ρ : Γ →* Op E) : Paired ρ 1 1 := by
  simpa using paired ρ 1

theorem Paired.limit (h : Paired ρ A B) : ∃ u : Ultrafilter Γ,
    Tendsto (fun g => ofCLM (ρ g)) u (𝓝 (ofCLM A)) ∧
    Tendsto (fun g => ofCLM (ρ g⁻¹)) u (𝓝 (ofCLM B)) := by
  obtain ⟨u,hu⟩ := fromRange (show _ ∈ closure (range _) from h)
  exact ⟨u,hu.fst_nhds,hu.snd_nhds⟩

theorem paired_closed {l : Filter ι} [l.NeBot] {f g : ι → Op E}
    (h : ∀ i, Paired ρ (f i) (g i))
    (hf : Tendsto (fun i => ofCLM (f i)) l (𝓝 (ofCLM A)))
    (hg : Tendsto (fun i => ofCLM (g i)) l (𝓝 (ofCLM B))) :
    Paired ρ A B :=
  (show IsClosed (pairs ρ) from isClosed_closure).mem_of_tendsto
    (hf.prodMk_nhds hg) (Eventually.of_forall h)

theorem Paired.swap (h : Paired ρ A B) : Paired ρ B A := by
  obtain ⟨u,h₁,h₂⟩ := h.limit
  exact paired_closed (fun g => by simpa only [inv_inv] using paired ρ g⁻¹) h₂ h₁

theorem Paired.mul (h : Paired ρ A B) (k : Paired ρ D F) :
    Paired ρ (A * D) (F * B) := by
  obtain ⟨u,ha,hb⟩ := h.limit
  obtain ⟨v,hd,hf⟩ := k.limit
  refine paired_closed (f := fun g => ρ g * D) (g := fun g => F * ρ g⁻¹)
    (fun g => ?_) (ha.mul_const (ofCLM D)) (hb.const_mul (ofCLM F))
  refine paired_closed (f := fun k => ρ g * ρ k) (g := fun k => ρ k⁻¹ * ρ g⁻¹)
    (fun k => ?_) (hd.const_mul (ofCLM (ρ g))) (hf.mul_const (ofCLM (ρ g⁻¹)))
  simpa only [mul_inv_rev,map_mul] using paired ρ (g*k)

theorem Paired.pow (h : Paired ρ A B) (n : ℕ) : Paired ρ (A^n) (B^n) := by
  induction n with
  | zero => simpa using pairOne ρ
  | succ n ih => rw [pow_succ, pow_succ' B]; exact ih.mul h



end

theorem wotBound {l : Filter ι} [l.NeBot] {f : ι → Op E}
    (hM : 0 ≤ M) (hb : ∀ᶠ i in l, ‖f i‖ ≤ M)
    (hf : Tendsto (fun i => ofCLM (f i)) l (𝓝 (ofCLM A))) : ‖A‖ ≤ M :=
  (wotBall E hM).isClosed.mem_of_tendsto hf hb

theorem Paired.bound (h : Paired ρ A B) (hb : ∀ g, ‖ρ g‖ ≤ M) : ‖A‖ ≤ M := by
  obtain ⟨u,ha,_⟩ := h.limit
  exact wotBound ((norm_nonneg _).trans (hb 1)) (Eventually.of_forall hb) ha

theorem pairs_compact (hb : ∀ g, ‖ρ g‖ ≤ M) : IsCompact (pairs ρ) := by
  have hc := wotBall E ((norm_nonneg _).trans (hb 1))
  apply (hc.prod hc).of_isClosed_subset isClosed_closure
  rintro ⟨A,B⟩ h
  have hp : Paired ρ A.toCLM B.toCLM := h
  exact ⟨hp.bound hb,hp.swap.bound hb⟩
end Thin
end

/- ## The invariant radius and strong convergence for invertible limit pairs -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

omit [CompleteSpace E] in
theorem Weakly.gap {l : Filter ι} {v : ι → E} {x : E} (h : Weakly l v x)
    {a : ℝ} (ha : a < ‖x‖^2) :
    ∀ᶠ i in l, a + ‖v i - x‖^2 < ‖v i‖^2 := by
  have ht : Tendsto (fun i => RCLike.re ⟪x,v i⟫_ℂ) l (𝓝 (‖x‖^2)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (Complex.continuous_re.tendsto _).comp (h x)
  filter_upwards [ht.eventually (lt_mem_nhds (show (a + ‖x‖^2)/2 < ‖x‖^2 by linarith))]
    with i hi
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
  linarith

omit [CompleteSpace E] in
theorem Weakly.bound {l : Filter ι} [l.NeBot] {v : ι → E} {x : E} (h : Weakly l v x)
    {a : ℝ} (ha : ∀ᶠ i in l, ‖v i‖^2 ≤ a) : ‖x‖^2 ≤ a := by
  by_contra! hh
  obtain ⟨i,hi,hj⟩ := ((h.gap hh).and ha).exists
  linarith [sq_nonneg ‖v i-x‖]

omit [CompleteSpace E] in
theorem lsc_sq {X : Type} [TopologicalSpace X] {v : X → E}
    (hv : ∀ x, Weakly (𝓝 x) v (v x)) :
    LowerSemicontinuous fun x => ‖v x‖^2 := by
  intro x a ha
  filter_upwards [(hv x).gap ha] with y hy
  exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hy

def rad (ρ : Γ →* Op E) (x : E) := ⨆ g, ‖ρ g x‖^2

variable {ρ : Γ →* Op E}

omit [CompleteSpace E] in
theorem rad_bd (hb : ∀ g, ‖ρ g‖ ≤ M) (x : E) :
    BddAbove (range fun g => ‖ρ g x‖^2) := by
  refine ⟨(M * ‖x‖)^2,?_⟩
  rintro _ ⟨g,rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((ρ g).le_of_opNorm_le (hb g) x) 2

omit [CompleteSpace E] in
theorem le_rad (hb : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) (x : E) :
    ‖ρ g x‖^2 ≤ rad ρ x := le_ciSup (rad_bd hb x) g

omit [CompleteSpace E] in
theorem rad_inv (hb : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) (x : E) : rad ρ (ρ g x) = rad ρ x := by
  apply le_antisymm
  · apply ciSup_le
    intro k
    rw [← mul_apply_eq_comp,← map_mul]
    exact le_rad hb _ _
  · apply ciSup_le
    intro k
    simpa only [map_mul,mul_apply_eq_comp,undo] using le_rad hb (k*g⁻¹) (ρ g x)

theorem Paired.contract {A B : Op E} (hp : Paired ρ A B)
    (hb : ∀ g, ‖ρ g‖ ≤ M) (x : E) : rad ρ (A x) ≤ rad ρ x := by
  obtain ⟨u,hu,_⟩ := hp.limit
  have hw : Weakly u (fun g => ρ g x) (A x) := tendsto_iff_forall_inner_apply_tendsto.mp hu x
  apply ciSup_le
  intro g
  apply (hw.map (ρ g)).bound
  exact Eventually.of_forall fun k => (le_rad hb g _).trans_eq (rad_inv hb k x)

theorem strong_of_rad {l : Filter ι} {v : ι → E} {x : E}
    (hb : ∀ g, ‖ρ g‖ ≤ M) (hw : Weakly l v x)
    (hr : ∀ᶠ i in l, rad ρ (v i) ≤ rad ρ x) : Tendsto v l (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε^2 / (M^2+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg⟩ := exists_lt_of_lt_ciSup (show rad ρ x - δ < rad ρ x by linarith)
  filter_upwards [(hw.map (ρ g)).gap hg,hr] with i hi hri
  have hl := (le_rad hb g (v i)).trans hri
  have hs : ‖ρ g (v i - x)‖^2 < δ := by rw [map_sub]; linarith
  have hq := pow_le_pow_left₀ (norm_nonneg _) (lower ρ hb g (v i - x)) 2
  rw [mul_pow] at hq
  rw [dist_eq_norm]
  have hlt := (lt_div_iff₀ (by positivity : 0 < M^2+1)).mp hs
  nlinarith [sq_nonneg ‖ρ g (v i - x)‖]

theorem Paired.strong {A B : Op E} (hp : Paired ρ A B)
    (hb : ∀ g, ‖ρ g‖ ≤ M) (hi : B * A = 1)
    {l : Filter ι} {f : ι → Γ}
    (ht : Tendsto (fun i => ofCLM (ρ (f i))) l (𝓝 (ofCLM A))) (x : E) :
    Tendsto (fun i => ρ (f i) x) l (𝓝 (A x)) := by
  apply strong_of_rad hb (tendsto_iff_forall_inner_apply_tendsto.mp ht x)
  have he := hp.swap.contract hb (A x)
  rw [← mul_apply_eq_comp,hi,one_apply_eq_self] at he
  exact Eventually.of_forall fun i => (rad_inv hb _ _).trans_le he
end Thin
end

/- ## Simultaneous escape and agreement on relatively compact orbits -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E}

theorem Paired.acts {A B : Op E} (hp : Paired ρ A B)
    (hb : ∀ g, ‖ρ g‖ ≤ M) (hi : B * A = 1) {C : Set (Wo E)}
    (hC : Family ρ C) (D : Wo E) (hD : D ∈ C) : act A D ∈ C := by
  obtain ⟨u,hu,_⟩ := hp.limit
  have h := hp.strong hb hi (f := id) hu
  refine hC.cp.isClosed.mem_of_tendsto (b := (u : Filter Γ)) (f := fun g => act (ρ g) D) ?_ (Eventually.of_forall fun g => hC.inv g D hD)
  apply tendsto_iff_forall_inner_apply_tendsto.mpr
  intro x y
  simp_rw [coeff]
  exact (h y).inner ((D.toCLM.continuous.tendsto _).comp (h x))

def SmallOrbit (ρ : Γ →* Op E) (x : E) :=
  ∃ K : Set E, IsCompact K ∧ ∀ g, ρ g x ∈ K

theorem evalW (x : E) (z : Wo E × Wo E) :
    Weakly (𝓝 z) (fun p => p.1 x) (z.1 x) :=
  tendsto_iff_forall_inner_apply_tendsto.mp (continuous_fst.tendsto z) x

theorem killOne (hb : ∀ g, ‖ρ g‖ ≤ M) (x : E) :
    ∃ A B, Paired ρ A B ∧ SmallOrbit ρ (A x) := by
  have hl : LowerSemicontinuous (fun p : Wo E × Wo E => rad ρ (p.1 x)) := by
    refine lowerSemicontinuous_ciSup (fun p => rad_bd hb (p.1 x)) ?_
    exact fun g => lsc_sq fun p => (evalW x p).map (ρ g)
  obtain ⟨⟨S,T⟩,hS,hm⟩ := (hl.lowerSemicontinuousOn (pairs ρ)).exists_isMinOn
    (s := pairs ρ) ⟨(1,1),pairOne ρ⟩ (pairs_compact hb)
  let y := S x
  have hmin (p : Wo E × Wo E) (hp : p ∈ pairs ρ) : rad ρ y ≤ rad ρ (p.1 y) := by
    have hk : Paired ρ p.1.toCLM p.2.toCLM := hp
    have hj : Paired ρ S.toCLM T.toCLM := hS
    exact hm (show (p.1 * S,T * p.2) ∈ pairs ρ from hk.mul hj)
  have hc : ContinuousOn (fun p : Wo E × Wo E => p.1 y) (pairs ρ) := by
    intro p hp
    apply strong_of_rad hb
    · intro z
      exact (evalW y p z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hk : Paired ρ q.1.toCLM q.2.toCLM := hq
      exact (hk.contract hb y).trans (hmin p hp)
  exact ⟨S.toCLM,T.toCLM,hS,_,(pairs_compact hb).image_of_continuousOn hc,
    fun g => ⟨(ofCLM (ρ g),ofCLM (ρ g⁻¹)),paired ρ g,rfl⟩⟩

theorem evalEqClosed (x y : E) : IsClosed {p : Wo E × Wo E | p.1 x = y} := by
  apply isClosed_iff_ultrafilter.mpr
  intro p u hu hp
  have hl : Weakly u (fun q : Wo E × Wo E => q.1 x) (p.1 x) :=
    fun z => (evalW x p z).mono_left hu
  have he : Tendsto (fun q : Wo E × Wo E => q.1 x) u (𝓝 y) :=
    tendsto_const_nhds.congr' ((show ∀ᶠ q in (u : Filter (Wo E × Wo E)), q.1 x = y from hp).mono
      fun _ h => h.symm)
  exact hl.unique (strongWeak he)

theorem escape (hb : ∀ g, ‖ρ g‖ ≤ M) (he : ∀ x, SmallOrbit ρ x → x = 0) :
    Paired ρ 0 0 := by
  classical
  have h (s : Finset E) : ∃ A B, Paired ρ A B ∧ ∀ x ∈ s, A x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,pairOne ρ,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨A,B,hp,hs⟩ := ih
      obtain ⟨S,T,hq,hx⟩ := killOne hb (A x)
      refine ⟨_,_,hq.mul hp,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact he _ hx
      · rw [mul_apply_eq_comp,hs _ hy,map_zero]
  obtain ⟨⟨A,B⟩,hp,hA⟩ := (pairs_compact hb).inter_iInter_nonempty
    (fun x => {p : Wo E × Wo E | p.1 x = 0}) (fun x => evalEqClosed x 0) (by
      intro s
      obtain ⟨S,T,hp,hs⟩ := h s
      exact ⟨(ofCLM S,ofCLM T),hp,mem_iInter₂.mpr hs⟩)
  have hz : A = 0 := ContinuousLinearMapWOT.ext fun x => mem_iInter.mp hA x
  subst A
  have hk : Paired ρ 0 B.toCLM := hp
  simpa using hk.mul hk.swap
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def phi (s : Finset E) (B : Wo E) := ∑ y ∈ s, ‖B y‖^2

theorem phi_lsc (s : Finset E) : LowerSemicontinuous (phi s) := by
  refine lowerSemicontinuous_sum (f := fun y (B : Wo E) => ‖B y‖^2) ?_
  intro y _
  exact lsc_sq fun B => tendsto_iff_forall_inner_apply_tendsto.mp (continuous_id.tendsto B) y

omit [CompleteSpace E] in
theorem phi_cv (s : Finset E) (B D : Wo E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : phi s (a • B + b • D) ≤ a * phi s B + b * phi s D := by
  unfold phi
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  change ‖a • B y + b • D y‖^2 ≤ _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖B y‖ - ‖D y‖))
  calc
    _ ≤ (a+b) * (a * ‖B y‖ ^ 2 + b * ‖D y‖ ^ 2) := by linarith
    _ = _ := by rw [hab,one_mul]

omit [CompleteSpace E] in
theorem phi_mid (s : Finset E) (B D : Wo E) :
    4 * phi s ((1/2 : ℝ) • B + (1/2 : ℝ) • D) + phi s (B-D) =
      2 * (phi s B + phi s D) := by
  unfold phi
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change 4 * ‖(1 / 2 : ℝ) • B y + (1 / 2 : ℝ) • D y‖ ^ 2 + ‖B y - D y‖ ^ 2 = _
  rw [← smul_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith [parallelogram_law_with_norm ℂ (B y) (D y)]

variable {ρ : Γ →* Op E} {C : Set (Wo E)} {L : ℝ}

theorem MinFam.uniform (h : MinFam ρ C) (s : Finset E) (r : ℝ)
    (h0 : ∃ B ∈ C, ∀ g, phi s (act (ρ g) B) ≤ r) : ∀ B ∈ C, phi s B ≤ r := by
  let D := ⋂ g, (act (ρ g)) ⁻¹' (phi s ⁻¹' Iic r)
  have he (B : Wo E) : B ∈ D ↔ ∀ g, phi s (act (ρ g) B) ≤ r := mem_iInter
  have hc : IsClosed D := isClosed_iInter fun g =>
    ((phi_lsc s).isClosed_preimage r).preimage (act_cont (ρ g))
  have hf : Family ρ (C ∩ D) := by
    obtain ⟨B,hB,hb⟩ := h0
    refine ⟨⟨B,hB,(he B).mpr hb⟩,h.1.cp.inter_right hc,?_,?_⟩
    · intro U hU V hV a b ha hb hab
      refine ⟨h.1.cv hU.1 hV.1 ha hb hab,(he _).mpr fun g => ?_⟩
      rw [act_aff]
      exact (phi_cv _ _ _ ha hb hab).trans ((add_le_add
        (mul_le_mul_of_nonneg_left ((he U).mp hU.2 g) ha)
        (mul_le_mul_of_nonneg_left ((he V).mp hV.2 g) hb)).trans_eq
          (by rw [← add_mul,hab,one_mul]))
    · rintro g X ⟨hx,hy⟩
      refine ⟨h.1.inv g _ hx,(he _).mpr fun k => ?_⟩
      rw [← act_mul,← map_mul]
      exact (he X).mp hy _
  intro B hB
  simpa only [map_one,act_one] using (he B).mp ((h.2 hf inter_subset_left hB).2) 1

theorem MinFam.equal_of_loss (h : MinFam ρ C) (bd : ∀ B ∈ C, ‖B.toCLM‖ ≤ L)
    (s : Finset E) (B D : Wo E) (hB : B ∈ C) (hD : D ∈ C) {δ : ℝ} (hd : 0 < δ)
    (loss : ∀ g, δ ≤ phi s (act (ρ g) B - act (ρ g) D)) : False := by
  let r := sSup (phi s '' C)
  have bdd : BddAbove (phi s '' C) := by
    refine ⟨∑ y ∈ s, (L * ‖y‖)^2,?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _)
      (X.toCLM.le_of_opNorm_le (bd X hX) y) 2
  have hu (X : Wo E) (hX : X ∈ C) : phi s X ≤ r := le_csSup bdd (mem_image_of_mem _ hX)
  have hm : ∀ X ∈ C, phi s X ≤ r - δ/4 := by
    apply h.uniform
    refine ⟨_,h.1.cv hB hD (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num),fun g => ?_⟩
    rw [act_aff]
    linarith [phi_mid s (act (ρ g) B) (act (ρ g) D), loss g,
      hu _ (h.1.inv g _ hB), hu _ (h.1.inv g _ hD)]
  have : r ≤ r - δ/4 := csSup_le (h.1.ne.image _) (by
    rintro _ ⟨X,hX,rfl⟩
    exact hm X hX)
  linarith
end Thin
end

/- ## Transport of forms and representations -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {C : Set (Wo E)} {L : ℝ}

theorem star_undo (ρ : Γ →* Op E) (g : Γ) (x : E) :
    star (ρ g⁻¹) (star (ρ g) x) = x := by
  rw [← mul_apply_eq_comp,← star_mul,invR,star_one,one_apply_eq_self]

theorem MinFam.agree (h : MinFam ρ C) (hM : 0 < M) (hb : ∀ g, ‖ρ g‖ ≤ M)
    (bd : ∀ B ∈ C, ‖B.toCLM‖ ≤ L) {x : E} (ho : SmallOrbit ρ x)
    {B D : Wo E} (hB : B ∈ C) (hD : D ∈ C) : B x = D x := by
  classical
  by_contra hn
  have hn' : 0 < ‖B x - D x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hL : 0 ≤ L := (norm_nonneg _).trans (bd B hB)
  let δ := ‖B x - D x‖ / (2*M)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hk⟩ := ho
  obtain ⟨s,_,hs,hcov⟩ := hK.finite_cover_balls (show 0 < δ / (2*L+1) by positivity)
  refine h.equal_of_loss bd hs.toFinset B D hB hD (δ := δ^2) (by positivity) ?_
  intro g
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (hk g⁻¹))
  rw [Metric.mem_ball, dist_eq_norm,lt_div_iff₀ (by positivity)] at hxy
  let U := act (ρ g) B - act (ρ g) D
  have hu : ‖U.toCLM‖ ≤ 2*L := by
    unfold U
    rw [toCLM_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bd _ (h.1.inv g B hB)) (bd _ (h.1.inv g D hD)))
  have hu' : U (ρ g⁻¹ x) = star (ρ g) (B x - D x) := by
    change star (ρ g) (B (ρ g (ρ g⁻¹ x))) - star (ρ g) (D (ρ g (ρ g⁻¹ x))) = _
    rw [← mul_apply_eq_comp,invR,one_apply_eq_self,map_sub]
  have hz : ‖B x - D x‖ ≤ M * ‖U (ρ g⁻¹ x)‖ := by
    rw [hu']
    simpa only [star_undo] using (star (ρ g⁻¹)).le_of_opNorm_le
      (by simpa using hb g⁻¹ : ‖star (ρ g⁻¹)‖ ≤ M) (star (ρ g) (B x-D x))
  have hz' : 2 * δ ≤ ‖U (ρ g⁻¹ x)‖ := by
    apply le_of_mul_le_mul_left _ hM
    exact (show M * (2 * δ) = ‖B x - D x‖ by unfold δ; field_simp).trans_le hz
  have he := U.toCLM.le_of_opNorm_le hu (ρ g⁻¹ x - y)
  rw [map_sub] at he
  change ‖U (ρ g⁻¹ x) - U y‖ ≤ 2*L*‖ρ g⁻¹ x-y‖ at he
  have hy' : δ ≤ ‖U y‖ := by
    linarith [norm_sub_norm_le (U (ρ g⁻¹ x)) (U y),norm_nonneg (ρ g⁻¹ x - y)]
  exact (pow_le_pow_left₀ hd.le hy' 2).trans
    (Finset.single_le_sum (f := fun z => ‖U z‖^2) (fun _ _ => sq_nonneg _)
      (hs.mem_toFinset.mpr hy))
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def pull (S : F →L[ℂ] E) (B : Wo E) : Wo F :=
  ofCLM ((ContinuousLinearMap.adjoint S).comp (B.toCLM.comp S))

theorem pull_coeff (S : F →L[ℂ] E) (B : Wo E) (x y : F) :
    ⟪x,pull S B y⟫_ℂ = ⟪S x,B (S y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right S x _

theorem pull_cont (S : F →L[ℂ] E) : Continuous (pull S) := by
  apply continuous_iff.mpr
  intro x y
  simp_rw [pull_coeff]
  exact continuous_iff.mp (continuous_id : Continuous (fun B : Wo E => B)) (S x) (S y)

theorem pull_aff (S : F →L[ℂ] E) (B D : Wo E) (a b : ℝ) :
    pull S (a • B + b • D) = a • pull S B + b • pull S D := by
  apply ContinuousLinearMapWOT.ext
  intro x
  change (ContinuousLinearMap.adjoint S) (a • B (S x) + b • D (S x)) = _
  rw [map_add,LinearMapClass.map_smul_of_tower,LinearMapClass.map_smul_of_tower]
  rfl

theorem pull_bdd (S : F →L[ℂ] E) {B : Wo E} (h : ‖B.toCLM‖ ≤ M) :
    ‖(pull S B).toCLM‖ ≤ ‖S‖ * (M * ‖S‖) := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
  exact (ContinuousLinearMap.adjoint.norm_map S).le

variable {ρ : Γ →* Op E} {σ : Γ →* Op F} {C : Set (Wo E)}

theorem MinFam.move (h : MinFam ρ C) (S : F →L[ℂ] E)
    (hs : ∀ g x, ρ g (S x) = S (σ g x)) : MinFam σ (pull S '' C) := by
  have he (g : Γ) (B : Wo E) : act (σ g) (pull S B) = pull S (act (ρ g) B) := by
    apply ContinuousLinearMapWOT.ext_inner
    intro x y
    rw [coeff,pull_coeff,pull_coeff,coeff,hs,hs]
  refine ⟨⟨h.1.ne.image _,h.1.cp.image (pull_cont S),?_,?_⟩,?_⟩
  · rintro _ ⟨B,hB,rfl⟩ _ ⟨D,hD,rfl⟩ a b ha hb hab
    exact ⟨_,h.1.cv hB hD ha hb hab,pull_aff _ _ _ _ _⟩
  · rintro g _ ⟨B,hB,rfl⟩
    exact ⟨_,h.1.inv g B hB,(he _ _).symm⟩
  · intro D hD hsub
    have hf : Family ρ (C ∩ pull S ⁻¹' D) := by
      obtain ⟨d,hd⟩ := hD.ne
      obtain ⟨B,hB,rfl⟩ := hsub hd
      refine ⟨⟨B,hB,hd⟩,h.1.cp.inter_right (hD.cp.isClosed.preimage (pull_cont S)),?_,?_⟩
      · intro X hX Y hY a b ha hb hab
        refine ⟨h.1.cv hX.1 hY.1 ha hb hab,?_⟩
        rw [mem_preimage,pull_aff]
        exact hD.cv hX.2 hY.2 ha hb hab
      · rintro g X ⟨hx,hy⟩
        refine ⟨h.1.inv g X hx,?_⟩
        rw [mem_preimage,← he]
        exact hD.inv g _ hy
    rintro _ ⟨X,hX,rfl⟩
    exact (h.2 hf inter_subset_left hX).2

section
omit [CompleteSpace E]

def twist (ρ : Γ →* Op E) (S : (Op E)ˣ) : Γ →* Op E where
  toFun g := S.val * ρ g * (↑S⁻¹ : Op E)
  map_one' := by simp
  map_mul' g k := by
    rw [map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (↑S⁻¹ : Op E) S.val,Units.inv_mul,one_mul]

theorem twist_def (ρ : Γ →* Op E) (S : (Op E)ˣ) (g : Γ) :
    twist ρ S g = S.val * ρ g * (↑S⁻¹ : Op E) := rfl

theorem twist_sub (ρ : Γ →* Op E) (S : (Op E)ˣ) (g : Γ) :
    twist ρ S g - 1 = S.val * (ρ g - 1) * (↑S⁻¹ : Op E) := by
  rw [twist_def,mul_sub,sub_mul,mul_one,Units.mul_inv]

theorem twist_compact (ρ : Γ →* Op E) (S : (Op E)ˣ)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) (g : Γ) :
    IsCompactOperator (twist ρ S g - 1 : Op E) := by
  rw [twist_sub]
  exact ((hk g).clm_comp S.val).comp_clm (↑S⁻¹ : Op E)

theorem twist_bound (ρ : Γ →* Op E) (S : (Op E)ˣ)
    (h : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) :
    ‖twist ρ S g‖ ≤ ‖S.val‖ * M * ‖(↑S⁻¹ : Op E)‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (h g) (norm_nonneg _))) (norm_nonneg _))

end

theorem twist_move (h : MinFam ρ C) (S : (Op E)ˣ) :
    MinFam (twist ρ S) (pull (↑S⁻¹ : Op E) '' C) := by
  apply h.move
  intro g x
  simp only [twist_def,mul_apply_eq_comp]
  rw [← mul_apply_eq_comp (↑S⁻¹ : Op E) S.val,Units.inv_mul,one_apply_eq_self]
end Thin
end

/- ## Reduction to rigidity on the orthogonal complement of the common kernel -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def core (ρ : Γ →* Op E) : Submodule ℂ E where
  carrier := {x | ∀ g, star (ρ g) (ρ g x) = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy g
    rw [map_add,map_add,hx g,hy g]
  smul_mem' := by
    intro c x hx g
    rw [map_smul,map_smul,hx g]

theorem core_closed (ρ : Γ →* Op E) : IsClosed (core ρ : Set E) := by
  change IsClosed {x | ∀ g, star (ρ g) (ρ g x) = x}
  rw [ofPred_forall]
  exact isClosed_iInter fun g =>
    isClosed_eq ((star (ρ g)).continuous.comp (ρ g).continuous) continuous_id

theorem core_inv (ρ : Γ →* Op E) (g : Γ) (x : E) (hx : x ∈ core ρ) :
    ρ g x ∈ core ρ := by
  intro k
  have hk : star (ρ (k*g)) (ρ (k*g) x) = x := hx (k*g)
  rw [map_mul,star_mul,mul_apply_eq_comp,mul_apply_eq_comp] at hk
  calc
    _ = star (ρ g⁻¹) (star (ρ g) (star (ρ k) (ρ k (ρ g x)))) := (star_undo _ _ _).symm
    _ = _ := by
      rw [hk]
      exact (congrArg (fun z => star (ρ g⁻¹) z) (show star (ρ g) (ρ g x) = x from hx g)).symm.trans
        (star_undo _ _ _)

theorem core_pair (ρ : Γ →* Op E) (g : Γ) (x y : E) (hx : x ∈ core ρ) :
    ⟪ρ g x,ρ g y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left (ρ g)]
  exact congrArg (fun z => ⟪z,y⟫_ℂ) (hx g)

theorem perp_inv (ρ : Γ →* Op E) (g : Γ) (x : E) (hx : x ∈ (core ρ)ᗮ) :
    ρ g x ∈ (core ρ)ᗮ := by
  intro y hy
  have hh := core_inv ρ g⁻¹ y hy
  have he := core_pair ρ g _ x hh
  rw [← mul_apply_eq_comp,invR,one_apply_eq_self] at he
  exact he.trans (hx _ hh)

def rest (ρ : Γ →* Op E) : Γ →* Op (core ρ)ᗮ where
  toFun g := (ρ g).restrict (perp_inv ρ g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x = (x : E)
    rw [map_one,one_apply_eq_self]
  map_mul' g k := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (g*k) x = ρ g (ρ k x)
    rw [map_mul,mul_apply_eq_comp]

theorem rest_apply (ρ : Γ →* Op E) (g : Γ) (x : (core ρ)ᗮ) :
    (rest ρ g x : E) = ρ g x := rfl

theorem rest_compact (ρ : Γ →* Op E)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) (g : Γ) :
    IsCompactOperator (rest ρ g - 1 : Op (core ρ)ᗮ) := by
  have hf : IsCompactOperator (ρ g - 1 : Op E).toLinearMap := hk g
  exact hf.restrict' (V := (core ρ)ᗮ) (fun x hx =>
    Submodule.sub_mem _ (perp_inv ρ g x hx) hx)

theorem rest_bound (ρ : Γ →* Op E) (hM : 0 ≤ M) (hb : ∀ g, ‖ρ g‖ ≤ M) (g : Γ) :
    ‖rest ρ g‖ ≤ M :=
  (rest ρ g).opNorm_le_bound hM fun x => (ρ g).le_of_opNorm_le (hb g) x

theorem rest_sep (ρ : Γ →* Op E) (x : (core ρ)ᗮ)
    (hx : x ∈ core (rest ρ)) : x = 0 := by
  have : CompleteSpace (core ρ) := (core_closed ρ).completeSpace_coe
  have hk : (x : E) ∈ core ρ := by
    intro g
    apply ext_inner_left ℂ
    intro y
    let P := (core ρ).starProjection
    let z : (core ρ)ᗮ := ⟨y - P y,Submodule.sub_starProjection_mem_orthogonal y⟩
    have hz : ⟪ρ g (z : E),ρ g (x : E)⟫_ℂ = ⟪(z : E),(x : E)⟫_ℂ :=
      by
        change ⟪rest ρ g z,rest ρ g x⟫_ℂ = ⟪z,x⟫_ℂ
        rw [← inner_conj_symm,core_pair _ _ _ _ hx,inner_conj_symm]
    have hp := core_pair ρ g (P y) x ((core ρ).starProjection_apply_mem y)
    have he : y = P y + (z : E) := by change y = P y + (y - P y); abel
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,he,
      map_add,inner_add_left,inner_add_left,hp,hz]
  apply Subtype.ext
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (x.property _ hk)
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

structure Residual (ρ : Γ →* Op E) (C : Set (Wo E)) (M : ℝ) : Prop where
  one : 1 ≤ M
  bd : ∀ g, ‖ρ g‖ ≤ M
  ko : ∀ g, IsCompactOperator (ρ g - 1 : Op E)
  mn : MinFam ρ C
  id : 1 ∈ C
  sep : ∀ x ∈ core ρ, x = 0
  zero : Paired ρ 0 0
  lim : ∃ L, ∀ B ∈ C, ‖B.toCLM‖ ≤ L

variable {ρ : Γ →* Op E} {C : Set (Wo E)}

theorem make_residual (h : MinFam ρ C) (h1 : (1 : Wo E) ∈ C)
    (hM : 1 ≤ M) (hb : ∀ g, ‖ρ g‖ ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E))
    {L : ℝ} (hl : ∀ B ∈ C, ‖B.toCLM‖ ≤ L) :
    ∃ D, Residual (rest ρ) D M := by
  let V := (core ρ)ᗮ
  let D := pull V.subtypeL '' C
  have hm : MinFam (rest ρ) D := h.move V.subtypeL fun _ _ => rfl
  have hid : (1 : Wo V) ∈ D := by
    refine ⟨1,h1,?_⟩
    apply ContinuousLinearMapWOT.ext_inner
    intro x y
    rw [pull_coeff]
    rfl
  have hbd : ∀ B ∈ D, ‖B.toCLM‖ ≤ ‖V.subtypeL‖ * (L * ‖V.subtypeL‖) := by
    rintro _ ⟨B,hB,rfl⟩
    exact pull_bdd _ (hl B hB)
  have hp := zero_lt_one.trans_le hM
  have hr := rest_bound ρ hp.le hb
  refine ⟨D,hM,hr,rest_compact ρ hk,hm,hid,rest_sep ρ,escape hr ?_,_,hbd⟩
  intro x hx
  apply rest_sep
  intro g
  have hh := hm.agree hp hr hbd hx (hm.1.inv g _ hid) hid
  simp only [act,mul_one] at hh
  exact hh

def Rigidity (Γ : Type) [Group Γ] : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : Γ →* Op F) (D : Set (Wo F)) (m : ℝ), Residual σ D m → Subsingleton F

theorem fixed_normal (hr : Rigidity Γ) (h : MinFam ρ C) (h1 : (1 : Wo E) ∈ C)
    (hM : 1 ≤ M) (hb : ∀ g, ‖ρ g‖ ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E))
    {L : ℝ} (hl : ∀ B ∈ C, ‖B.toCLM‖ ≤ L) (g : Γ) :
    star (ρ g) * ρ g = 1 := by
  obtain ⟨D,hD⟩ := make_residual h h1 hM hb hk hl
  have hi := hr (rest ρ) D M hD
  have : CompleteSpace (core ρ) := (core_closed ρ).completeSpace_coe
  have ht : core ρ = ⊤ := Submodule.orthogonal_eq_bot_iff.mp
    Submodule.eq_bot_of_subsingleton
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ core ρ := by rw [ht]; trivial
  exact hx g

theorem fixed_fg (hr : Rigidity Γ) (h : Family ρ C)
    (hM : 0 < M) (hb : ∀ g, ‖ρ g‖ ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) (hg : ∀ B ∈ C, Good M B) :
    ∃ B ∈ C, ∀ g, act (ρ g) B = B := by
  obtain ⟨D,hsub,hm⟩ := minimal_exists h
  obtain ⟨B,hB⟩ := hm.1.ne
  obtain ⟨S,hs,_,_⟩ := (hg B (hsub hB)).factor hM
  let T : Op E := ↑S⁻¹
  have ht : pull T B = 1 := by
    apply toCLM_injective
    change star T * (B.toCLM * T) = 1
    rw [← hs,mul_assoc,show S.val * T = 1 from S.mul_inv,mul_one,← star_mul,
      show S.val * T = 1 from S.mul_inv,star_one]
  have hi : 1 ∈ pull T '' D := ⟨B,hB,ht⟩
  have hl : ∀ X ∈ pull T '' D, ‖X.toCLM‖ ≤ ‖T‖ * (M^2 * ‖T‖) := by
    rintro _ ⟨X,hX,rfl⟩
    exact pull_bdd T (hg X (hsub hX)).bd
  have hh := fixed_normal hr (twist_move hm S) hi (le_max_left 1 _)
    (fun g => (twist_bound ρ S hb g).trans (le_max_right _ _)) (twist_compact ρ S hk) hl
  refine ⟨B,hsub hB,fun g => ?_⟩
  have he : twist ρ S g * S.val = S.val * ρ g := by
    rw [twist_def,mul_assoc _ (↑S⁻¹ : Op E),Units.inv_mul,mul_one]
  apply toCLM_injective
  change star (ρ g) * B.toCLM * ρ g = B.toCLM
  rw [← hs,← mul_assoc,← star_mul,mul_assoc,← he,star_mul,mul_assoc,
    ← mul_assoc (star (twist ρ S g)),hh,one_mul]

def FiniteRigidity : Prop := ∀ (G : Type) [Group G] [Group.FG G], Rigidity G

theorem fixed_all (hr : FiniteRigidity) (ρ : Γ →* Op E) (hM : 0 < M)
    (hb : ∀ g, ‖ρ g‖ ≤ M) (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) :
    ∃ B : Wo E, Good M B ∧ ∀ g, act (ρ g) B = B := by
  obtain ⟨C,hC,hg⟩ := initial ρ hM hb
  obtain ⟨B,hB,hh⟩ := hC.cp.inter_iInter_nonempty
    (fun g => {B | act (ρ g) B = B}) (fun g => isClosed_eq (act_cont _) continuous_id) (by
      intro s
      let H := Subgroup.closure (s : Set Γ)
      have hf : Family (ρ.comp H.subtype) C :=
        ⟨hC.ne,hC.cp,hC.cv,fun g => hC.inv g.val⟩
      obtain ⟨D,hD,ht⟩ := fixed_fg (hr H) hf hM (fun g => hb g.val) (fun g => hk g.val) hg
      exact ⟨D,hD,mem_iInter₂.mpr fun g h => ht ⟨g,Subgroup.subset_closure h⟩⟩)
  refine ⟨B,hg _ hB,fun g => ?_⟩
  have he := mem_iInter.mp hh g
  exact he

theorem similarity (hr : FiniteRigidity) (ρ : Γ →* Op E)
    (hb : ∀ g, ‖ρ g‖ ≤ M) (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E)) :
    ∃ S : E ≃L[ℂ] E, ∀ g x, ‖S (ρ g (S.symm x))‖ = ‖x‖ := by
  have hp := zero_lt_one.trans_le (le_max_left (1 : ℝ) M)
  obtain ⟨B,hB,he⟩ := fixed_all hr ρ hp (fun g => (hb g).trans (le_max_right _ _)) hk
  obtain ⟨S,hs,_,_⟩ := hB.factor hp
  let U := ContinuousLinearEquiv.ofUnit S
  have hq (y : E) : ‖U y‖^2 = quad B y := by
    rw [← ofCLM_toCLM B,← hs,gram]
    rfl
  refine ⟨U,fun g x => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hq,← quad_act,he,← hq,ContinuousLinearEquiv.apply_symm_apply]
end Thin
end

/- ## Finite-rank operators and approximation by finite sums of eigenspaces -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End

def FR (A : Op E) : Prop :=
  ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ x, A x ∈ V

def Keeps (A : Op E) (V : Submodule ℂ E) := ∀ x ∈ V, A x ∈ V

def spanF (V : ι → Submodule ℂ E) (s : Finset ι) := ⨆ i : s, V i

section
omit [CompleteSpace E]
variable {A B : Op E} {V : Submodule ℂ E}

theorem FR.compact (h : FR A) : IsCompactOperator A := by
  obtain ⟨U,hU,hu⟩ := h
  have hi := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr hU
  exact (hi.comp_clm (A.codRestrict U hu)).clm_comp U.subtypeL

theorem FR.add (h : FR A) (k : FR B) : FR (A+B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨W,hW,hw⟩ := k
  exact ⟨U ⊔ W,inferInstance,fun x => Submodule.mem_sup.mpr ⟨A x,hu x,B x,hw x,rfl⟩⟩

theorem FR.mul (h : FR A) (T : Op E) : FR (A*T) := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨U,hU,fun x => hu (T x)⟩

theorem FR.lmul (h : FR A) (T : Op E) : FR (T*A) := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨U.map T.toLinearMap,inferInstance,fun x => ⟨A x,hu x,rfl⟩⟩

theorem fr_proj (V : Submodule ℂ E) [FiniteDimensional ℂ V] :
    FR V.starProjection := ⟨V,inferInstance,V.starProjection_apply_mem⟩

theorem spanF_fd {V : ι → Submodule ℂ E} (h : ∀ i, FiniteDimensional ℂ (V i))
    (s : Finset ι) : FiniteDimensional ℂ (spanF V s) :=
  (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_iSup _
    fun i => (Submodule.fg_iff_finiteDimensional _).mpr (h i.val))

theorem spanF_le {V : ι → Submodule ℂ E} {s t : Finset ι} (hst : s ⊆ t) :
    spanF V s ≤ spanF V t := by
  apply iSup_le
  exact fun i => le_iSup (fun j : t => V j) ⟨i.val,hst i.property⟩

theorem keeps_sup {V : ι → Submodule ℂ E} (h : ∀ i, Keeps A (V i)) :
    Keeps A (⨆ i, V i) := by
  suffices ht : (⨆ i, V i) ≤ (⨆ i, V i).comap A.toLinearMap from fun _ hx => ht hx
  exact iSup_le fun i _ hx => (le_iSup V i) (h i _ hx)

theorem keeps_spanF {V : ι → Submodule ℂ E} (h : ∀ i, Keeps A (V i))
    (s : Finset ι) : Keeps A (spanF V s) := keeps_sup fun i : s => h i.val

theorem ortho_sup {V : ι → Submodule ℂ E} {x : E} :
    x ∈ (⨆ i, V i)ᗮ ↔ ∀ i, x ∈ (V i)ᗮ := by
  rw [← Submodule.iInf_orthogonal,Submodule.mem_iInf]

theorem proj_self {V : Submodule ℂ E} [V.HasOrthogonalProjection] {x : E}
    (hx : x ∈ V) : V.starProjection x = x := V.starProjection_eq_self_iff.mpr hx

end

theorem approx_fin (V : ι → Submodule ℂ E) {T : Op E} (ht : IsCompactOperator T)
    (hk : ∀ x ∈ (⨆ i, V i)ᗮ, T x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ι, ∀ x ∈ (spanF V s)ᗮ, ‖T x‖ ≤ ε * ‖x‖ := by
  classical
  by_contra! hn
  have pick (s : Finset ι) : ∃ x ∈ (spanF V s)ᗮ, ‖x‖ ≤ 1 ∧ ε < ‖T x‖ := by
    obtain ⟨x,hx,hh⟩ := hn s
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr (by intro hz; simp [hz] at hh)
    refine ⟨(‖x‖ : ℝ)⁻¹ • x, ?_,?_,?_⟩
    · rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact Submodule.smul_mem _ _ hx
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    · rw [LinearMapClass.map_smul_of_tower,norm_smul,Real.norm_of_nonneg (by positivity),
        ← div_eq_inv_mul,lt_div_iff₀ hp]
      exact hh
  choose x hx hb he' using pick
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter (Finset ι))
  obtain ⟨y,_,hy⟩ := weakLimit u x (Eventually.of_forall hb)
  have hy' : y ∈ (⨆ i, V i)ᗮ := by
    apply ortho_sup.mpr
    intro i z hz
    apply tendsto_nhds_unique (hy z)
    apply tendsto_const_nhds.congr'
    filter_upwards [hu (eventually_ge_atTop ({i} : Finset ι))] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self i)
    exact (hx s z (le_iSup (fun j : s => V j) ⟨i,hi⟩ hz)).symm
  have hz := (compactWeak u ht (Eventually.of_forall hb) hy).norm
  rw [hk y hy',norm_zero] at hz
  exact (not_le.mpr he) (ge_of_tendsto hz (Eventually.of_forall fun s => (he' s).le))

theorem spectral_zero {T : Op E} (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (x : E) (hx : ∀ μ : ℂ, μ ≠ 0 → x ∈ (eigenspace T.toLinearMap μ)ᗮ) : T x = 0 := by
  suffices hh : T x ∈ (⨆ μ, eigenspace T.toLinearMap μ)ᗮ by
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ht hs,
      Submodule.mem_bot] at hh
  apply ortho_sup.mpr
  intro μ y hy
  have he : T y = μ • y := mem_eigenspace_iff.mp hy
  change ⟪y,T x⟫_ℂ = 0
  rw [← show ⟪T y,x⟫_ℂ = ⟪y,T x⟫_ℂ from hs y x, he, inner_smul_left]
  by_cases hz : μ = 0
  · simp [hz]
  · rw [hx μ hz y hy,mul_zero]
end Thin
end

/- ## Estimates for powers of small perturbations -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

section
omit [CompleteSpace E]
variable {A B : Op E}

theorem powerDiff (h : ∀ j : ℕ, ‖A^j‖ ≤ M) (k : ℕ) :
    ‖A^k-1‖ ≤ (k : ℝ) * M * ‖A-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show A^(k+1)-1 = A^k-1+A^k*(A-1) by rw [pow_succ]; noncomm_ring]
    have h1 := (norm_mul_le (A^k) (A-1)).trans (mul_le_mul_of_nonneg_right (h k)
      (norm_nonneg _))
    apply (norm_add_le _ _).trans
    push_cast
    linarith

theorem powerLin (h : ∀ j : ℕ, ‖A^j‖ ≤ M) (k : ℕ) :
    ‖A^k-1-(k : ℝ) • (A-1)‖ ≤ M * ((k : ℝ) * ‖A-1‖)^2 := by
  have hm := (norm_nonneg _).trans (h 0)
  induction k with
  | zero => simp
  | succ k ih =>
    have he : A^(k+1)-1-((k+1 : ℕ) : ℝ) • (A-1) =
        A^k-1-(k : ℝ) • (A-1) + (A^k-1)*(A-1) := by
      rw [pow_succ,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      noncomm_ring
    rw [he]
    have h1 := (norm_mul_le (A^k-1) (A-1)).trans (mul_le_mul_of_nonneg_right (powerDiff h k)
      (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add ih h1).trans ?_)
    push_cast
    have hn : 0 ≤ M * ((k:ℝ) + 1) * ‖A-1‖^2 := by positivity
    linarith

theorem powerTail (h : ∀ j : ℕ, ‖A^j‖ ≤ M) (Q : Op E) (k : ℕ) :
    ‖Q * (A^k-1)‖ ≤ (k : ℝ) * M * ‖Q * (A-1)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Q * (A^(k+1)-1) = Q * (A^k-1) + Q * (A-1) * A^k by
      rw [pow_succ']; noncomm_ring]
    have h1 := (norm_mul_le (Q*(A-1)) (A^k)).trans (mul_le_mul_of_nonneg_left (h k)
      (norm_nonneg _))
    apply (norm_add_le _ _).trans
    push_cast
    linarith

theorem powerCancel (ha : ∀ j : ℕ, ‖A^j‖ ≤ M) (hb : ∀ j : ℕ, ‖B^j‖ ≤ M) (k : ℕ) :
    ‖A^k * B^k-1‖ ≤ (k : ℝ) * M^2 * ‖A*B-1‖ := by
  have hm := (norm_nonneg _).trans (ha 0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show A^(k+1)*B^(k+1)-1 = A^k*B^k-1 + A^k*(A*B-1)*B^k by
      rw [pow_succ,pow_succ' B]; noncomm_ring]
    have h1 : ‖A^k*(A*B-1)*B^k‖ ≤ M * ‖A*B-1‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _))) (hb k) (norm_nonneg _)
          (by positivity))
    apply (norm_add_le _ _).trans
    push_cast
    linarith

theorem approxLin {X : Op E} {k : ℕ} {t d R : ℝ} (h : ∀ j : ℕ, ‖A^j‖ ≤ M)
    (hM : 0 ≤ M) (hk : (k : ℝ) * t ≤ d)
    (hr : 0 ≤ R) (ha : ‖A-1‖ ≤ t * R) :
    ‖A^k-1-((k : ℝ)*t) • X‖ ≤ M * (d*R)^2 + (k : ℝ) * ‖A-1-t • X‖ := by
  have he : A^k-1-((k : ℝ)*t) • X =
      A^k-1-(k : ℝ) • (A-1) + (k : ℝ) • (A-1-t • X) := by
    simp only [smul_sub,smul_smul]; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((powerLin h k).trans ?_) ?_)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hM
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hr)
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]

end
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {X : Op E} {R : ℝ}

def WL (u : Ultrafilter ι) (v : ι → Op E) (A : Op E) :=
  Tendsto (fun i => ofCLM (v i)) u (𝓝 (ofCLM A))

omit [CompleteSpace E] in
theorem wl_err (u : Ultrafilter ι) {v : ι → Op E}
    {d : ι → ℝ} (h : ∀ i, ‖v i‖ ≤ d i) (ht : Tendsto d u (𝓝 0)) :
    WL u v 0 := by
  have hv := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun i => norm_nonneg (v i)) h ht)
  exact (continuous_ofCLM.tendsto _).comp hv

theorem wlPower (u : Ultrafilter ι) {A : Op E} {f Z : ι → Op E}
    {t : ι → ℝ} {k : ι → ℕ} {d : ℝ}
    (hm : 0 ≤ M) (_hr : 0 ≤ R)
    (hb : ∀ i j, ‖f i ^ (j : ℕ)‖ ≤ M)
    (ht : ∀ i, 0 < t i)
    (he : ∀ i, f i - 1 = t i • Z i) (hZ : ∀ i, ‖Z i‖ ≤ R)
    (hz : WL u Z X) (hA : WL u (fun i => f i ^ k i) A)
    (hk : ∀ i, (k i : ℝ) * t i ≤ d)
    (hl : Tendsto (fun i => (k i : ℝ) * t i) u (𝓝 d)) :
    ‖A-1-d • X‖ ≤ M * (d*R)^2 := by
  have hu (i : ι) : ‖f i ^ k i - 1 - ((k i : ℝ) * t i) • Z i‖ ≤ M * (d*R)^2 := by
    have h := powerLin (hb i) (k i)
    rw [he i,smul_smul,norm_smul,Real.norm_of_nonneg (ht i).le] at h
    refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ht i).le (norm_nonneg _))) ?_ 2) hm)
    rw [← mul_assoc]
    exact mul_le_mul (hk i) (hZ i) (norm_nonneg _)
      ((mul_nonneg (Nat.cast_nonneg _) (ht i).le).trans (hk i))
  unfold WL at hz hA
  exact wotBound (f := fun i => f i ^ k i - 1 - ((k i : ℝ) * t i) • Z i)
    (by positivity) (Eventually.of_forall hu) ((hA.sub_const (ofCLM (1 : Op E))).sub (hl.smul hz))

theorem firstPowers (u : Ultrafilter ι) (hb : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M)
    {v : ι → Γ} {t : ι → ℝ} {Z : ι → Op E} (hr : 0 < R)
    (ht : ∀ i, 0 < t i) (htz : Tendsto t u (𝓝 0))
    (he : ∀ i, ρ (v i) - 1 = t i • Z i) (hZ : ∀ i, ‖Z i‖ ≤ R)
    (hz : WL u Z X) {d : ℝ} (hd : 0 < d) :
    ∃ A B, Paired ρ A B ∧
      ‖A-1-d • X‖ ≤ M * (d * (M*R))^2 ∧ ‖B-1-d • (-X)‖ ≤ M * (d * (M*R))^2 := by
  have hM := zero_lt_one.trans_le hm
  let k (i : ι) := ⌊d / t i⌋₊
  have hk (i : ι) : (k i : ℝ) * t i ≤ d :=
    (le_div_iff₀ (ht i)).mp (Nat.floor_le (div_nonneg hd.le (ht i).le))
  have hl : Tendsto (fun i => (k i : ℝ) * t i) u (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun i => d-t i) u (𝓝 d) by simpa using htz.const_sub d)
      tendsto_const_nhds ?_ hk
    intro i
    have hh : d < ((k i : ℝ)+1)*t i := (div_lt_iff₀ (ht i)).mp (Nat.lt_floor_add_one _)
    linarith
  let W (i : ι) := ρ ((v i)⁻¹)
  let Y (i : ι) := -(W i * Z i)
  have hyb (i : ι) : ‖Y i‖ ≤ M*R := by
    unfold Y
    rw [norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul (hb _) (hZ _) (norm_nonneg _) hM.le)
  have hye (i : ι) : W i - 1 = t i • Y i := by
    rw [show Y i = -(W i * Z i) from rfl, smul_neg,← mul_smul_comm,← he,mul_sub,
      show W i * ρ (v i) = 1 from invL _ _,mul_one,neg_sub]
  have hy : WL u Y (-X) := by
    have herr : WL u (fun i => Y i + Z i) 0 := by
      apply wl_err (d := fun i => t i * (M*R) * R)
      · intro i
        rw [show Y i + Z i = -((W i - 1) * Z i) by unfold Y; noncomm_ring,norm_neg,hye]
        apply (norm_mul_le _ _).trans
        rw [norm_smul,Real.norm_of_nonneg (ht i).le]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hyb i) (ht i).le) (hZ i)
          (norm_nonneg _) (by have := ht i; positivity)
      · simpa using (htz.mul_const (M*R)).mul_const R
    unfold WL at *
    simpa only [ofCLM_add,ofCLM_zero,ofCLM_neg,add_sub_cancel_right,zero_sub] using herr.sub hz
  have hp (i : ι) := (paired ρ (v i)).pow (k i)
  obtain ⟨A,_,ha⟩ := wotLimit u (fun i => ρ (v i)^k i) hM.le
    (Eventually.of_forall fun i => (hp i).bound hb)
  obtain ⟨B,_,hB⟩ := wotLimit u (fun i => W i^k i) hM.le
    (Eventually.of_forall fun i => (hp i).swap.bound hb)
  have hbr (i : ι) : ‖Z i‖ ≤ M*R := (hZ i).trans (le_mul_of_one_le_left hr.le hm)
  refine ⟨A,B,paired_closed hp ha hB,?_,?_⟩
  · exact wlPower u hM.le (mul_nonneg hM.le hr.le)
      (fun i j => ((paired ρ (v i)).pow j).bound hb) ht he hbr hz ha hk hl
  · exact wlPower u (f := W) hM.le (mul_nonneg hM.le hr.le)
      (fun i j => ((paired ρ (v i)).swap.pow j).bound hb) ht hye hyb hy hB hk hl
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {A X Q : Op E} {R : ℝ}

theorem strongHead (u : Ultrafilter ι) {v : ι → Op E} {V : Submodule ℂ E}
    [FiniteDimensional ℂ V] (hv : ∀ i, ‖v i‖ ≤ M) (ha : WL u v A)
    (hq : ∀ x, Tendsto (fun i => (1-V.starProjection : Op E) (v i x)) u (𝓝 0)) :
    (∀ x, Tendsto (fun i => v i x) u (𝓝 (A x))) ∧ FR A := by
  have hh (x : E) : Tendsto (fun i => v i x) u (𝓝 (V.starProjection (A x))) := by
    have hx : Weakly u (fun i => v i x) (A x) := tendsto_iff_forall_inner_apply_tendsto.mp ha x
    have ht := compactWeak u (fr_proj V).compact
      (Eventually.of_forall fun i => (v i).le_of_opNorm_le (hv i) x) hx
    simpa only [_root_.sub_apply,one_apply_eq_self,sub_add_cancel,zero_add]
      using (hq x).add ht
  have he (x : E) : A x = V.starProjection (A x) :=
    Weakly.unique (v := fun i => v i x) (tendsto_iff_forall_inner_apply_tendsto.mp ha x)
      (strongWeak (hh x))
  exact ⟨fun x => (he x).symm ▸ hh x,V,inferInstance,fun x =>
    V.starProjection_eq_self_iff.mp (he x).symm⟩

omit [CompleteSpace E] in
theorem eval_zero {l : Filter ι} {v : ι → Op E}
    (hv : Tendsto v l (𝓝 0)) (x : E) : Tendsto (fun i => v i x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun i => norm_nonneg _) (fun i => (v i).le_opNorm x)
    (by simpa using hv.norm.mul_const ‖x‖)

theorem headLimit (u : Ultrafilter ι) {v : ι → Op E} {V : Submodule ℂ E}
    [FiniteDimensional ℂ V] (hv : ∀ i, ‖v i‖ ≤ M) (ha : WL u v A)
    (hq : Tendsto (fun i => (1-V.starProjection) * (v i-1)) u (𝓝 (0 : Op E))) :
    (∀ x, Tendsto (fun i => v i x) u (𝓝 (A x))) ∧ FR (A-1) := by
  have hb (i : ι) : ‖v i-1‖ ≤ M+‖(1 : Op E)‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hv i) _)
  have hw : WL u (fun i => v i - 1) (A-1) := by
    unfold WL at *
    exact ha.sub_const (ofCLM (1 : Op E))
  obtain ⟨hs,hf⟩ := strongHead u (V := V) hb hw (fun x => eval_zero hq x)
  exact ⟨fun x => by simpa using (hs x).add_const x,hf⟩

omit [CompleteSpace E] in
theorem strongProduct {l : Filter ι} [l.NeBot] {v w : ι → Op E} {B : Op E}
    (hv : ∀ i, ‖v i‖ ≤ M)
    (ha : ∀ x, Tendsto (fun i => v i x) l (𝓝 (A x)))
    (hb : ∀ x, Tendsto (fun i => w i x) l (𝓝 (B x)))
    (he : Tendsto (fun i => v i * w i - 1) l (𝓝 0)) : A*B = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have ht := strongVary (T := v) (Eventually.of_forall hv) (hb x) (ha (B x))
  have hu : Tendsto (fun i => v i (w i x)) l (𝓝 x) := by
    simpa only [_root_.sub_apply,one_apply_eq_self,mul_apply_eq_comp,
      sub_add_cancel, zero_add] using (eval_zero he x).add_const x
  exact tendsto_nhds_unique ht hu
end Thin
end

/- ## A second limit of powers extracts a finite-rank motion -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {X A B Q : Op E} {C s t : ℝ}
def Taylor (X A : Op E) (t C : ℝ) : Prop := ‖A-1-t • X‖ ≤ C * t^2

section
omit [CompleteSpace E]
theorem Taylor.linear (h : Taylor X A t C) (hc : 0 ≤ C) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖A-1‖ ≤ t * (‖X‖+C) := by
  calc
    _ ≤ ‖A-1-t • X‖ + ‖t • X‖ := norm_le_norm_sub_add _ _
    _ ≤ C * t^2 + t * ‖X‖ := add_le_add h (by rw [norm_smul,Real.norm_of_nonneg ht])
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) hc]

theorem Taylor.cancel (h : Taylor X A t C) (k : Taylor (-X) B t C)
    (hc : 0 ≤ C) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖A*B-1‖ ≤ (2*C + (‖X‖+C)^2)*t^2 := by
  rw [show A*B-1 = (A-1-t • X)+(B-1-t • (-X))+(A-1)*(B-1) by
    rw [smul_neg]; noncomm_ring]
  have hb := k.linear hc ht hu
  rw [norm_neg] at hb
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add h k))
    ((norm_mul_le _ _).trans (mul_le_mul (h.linear hc ht hu) hb
      (norm_nonneg _) (by positivity)))).trans_eq ?_
  ring

theorem Taylor.tail (h : Taylor X A t C) (hq : Q*X = 0) :
    ‖Q*(A-1)‖ ≤ ‖Q‖ * (C*t^2) := by
  have hh := (norm_mul_le Q _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rwa [mul_sub Q (A-1),mul_smul_comm,hq,smul_zero,sub_zero] at hh

theorem Taylor.powers (h : Taylor X A t C)
    (hm : 0 ≤ M) (hc : 0 ≤ C) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hb : ∀ n : ℕ, ‖A^n‖ ≤ M) {k : ℕ} (hk : (k : ℝ)*t = s) :
    ‖A^k-1-s • X‖ ≤ (M*(‖X‖+C)^2+C)*s^2 := by
  have hl := approxLin (X := X) hb hm hk.le (add_nonneg (norm_nonneg X) hc)
    (h.linear hc ht hu)
  rw [hk] at hl
  refine hl.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))).trans ?_)
  rw [← hk]
  have hn : (k : ℝ) ≤ (k : ℝ)^2 := by
    cases k with
    | zero => simp
    | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ C*t^2 by positivity)]

def step (s : ℝ) (n : ℕ) := s / (n+1 : ℝ)
theorem step_pos (hs : 0 < s) (n : ℕ) : 0 < step s n := by unfold step; positivity
theorem step_le (hs : 0 < s) (n : ℕ) : step s n ≤ s :=
  div_le_self hs.le (by simp)
theorem step_mul (s : ℝ) (n : ℕ) : ((n+1 : ℕ) : ℝ)*step s n = s := by
  unfold step
  push_cast
  field_simp
theorem step_lim (s : ℝ) : Tendsto (step s) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => s / (n+1 : ℝ)) atTop (𝓝 0)
  simpa only [mul_one_div,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s

theorem rate_zero {f : ℕ → Op E} {D : ℝ}
    (h : ∀ n, ‖f n‖ ≤ ((n+1 : ℕ) : ℝ) * D * (step s n)^2) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n => s * D * step s n) atTop (𝓝 0) by
      simpa using (step_lim s).const_mul (s*D))
  intro n
  exact (h n).trans_eq (by
    calc
      _ = (((n+1 : ℕ) : ℝ) * step s n) * D * step s n := by ring
      _ = _ := by rw [step_mul])

end

variable {a b : ℕ → Op E}

omit [CompleteSpace E] in
theorem secondCancel (_hm : 0 ≤ M) (hc : 0 ≤ C) (hs : 0 < s) (hs' : s ≤ 1)
    (ha : ∀ n, Taylor X (a n) (step s n) C) (hb : ∀ n, Taylor (-X) (b n) (step s n) C)
    (hu : ∀ n (j : ℕ), ‖a n ^ j‖ ≤ M) (hv : ∀ n (j : ℕ), ‖b n ^ j‖ ≤ M) :
    Tendsto (fun n => a n ^ (n+1) * b n ^ (n+1)-1) atTop (𝓝 0) := by
  apply rate_zero (s := s) (D := M^2 * (2*C + (‖X‖+C)^2))
  intro n
  refine (powerCancel (hu n) (hv n) (n+1)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((ha n).cancel (hb n) hc (step_pos hs n).le
    ((step_le hs n).trans hs')) (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ) * M^2)).trans_eq ?_
  ring

omit [CompleteSpace E] in
theorem secondTail (hm : 0 ≤ M) (hQ : Q*X = 0)
    (ha : ∀ n, Taylor X (a n) (step s n) C) (hu : ∀ n (j : ℕ), ‖a n ^ j‖ ≤ M) :
    Tendsto (fun n => Q*(a n^(n+1)-1)) atTop (𝓝 0) := by
  apply rate_zero (s := s) (D := M * ‖Q‖ * C)
  intro n
  refine (powerTail (hu n) Q (n+1)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((ha n).tail hQ)
    (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ) * M)).trans_eq ?_
  ring

def Motion (ρ : Γ →* Op E) :=
  ∃ A B : Op E, Paired ρ A B ∧ A*B = 1 ∧ B*A = 1 ∧ A ≠ 1 ∧ FR (A-1)

theorem secondPowers (hg : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M) (hc : 0 ≤ C)
    (hx : X ≠ 0) (hf : FR X)
    (h : ∀ t : ℝ, 0 < t → ∃ A B, Paired ρ A B ∧ Taylor X A t C ∧ Taylor (-X) B t C) :
    Motion ρ := by
  have hM := zero_lt_one.trans_le hm
  let D := M * (‖X‖+C)^2+C
  have hd : 0 ≤ D := by unfold D; positivity
  have hn := norm_pos_iff.mpr hx
  let s := min 1 (‖X‖/(D+1))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have hsx : D*s < ‖X‖ := by
    have hss : s ≤ ‖X‖/(D+1) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < D+1)).mp hss]
  obtain ⟨V,hV,hv⟩ := hf
  let Q : Op E := 1 - V.starProjection
  have hq : Q*X = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change X x - V.starProjection (X x) = 0
    rw [proj_self (hv x),sub_self]
  choose a b hp ha hb using fun n => h (step s n) (step_pos hs n)
  have hu (n j : ℕ) : ‖a n ^ j‖ ≤ M := ((hp n).pow j).bound hg
  have hw (n j : ℕ) : ‖b n ^ j‖ ≤ M := ((hp n).pow j).swap.bound hg
  let f (n : ℕ) := a n ^ (n+1)
  let g (n : ℕ) := b n ^ (n+1)
  have hu' (n : ℕ) : ‖f n‖ ≤ M := hu n _
  have hw' (n : ℕ) : ‖g n‖ ≤ M := hw n _
  obtain ⟨u,hi⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨A,_,hA⟩ := wotLimit u f hM.le (Eventually.of_forall hu')
  obtain ⟨B,_,hB⟩ := wotLimit u g hM.le (Eventually.of_forall hw')
  obtain ⟨hta,hfr⟩ := headLimit u (V := V) hu' hA
    ((secondTail hM.le hq ha hu).mono_left hi)
  have hq' : Q*(-X) = 0 := by rw [mul_neg,hq,neg_zero]
  obtain ⟨htb,_⟩ := headLimit u (V := V) hw' hB
    ((secondTail hM.le hq' hb hw).mono_left hi)
  have ha' : ∀ n, Taylor (- -X) (a n) (step s n) C := by simpa using ha
  refine ⟨A,B,paired_closed (fun n => (hp n).pow (n+1)) hA hB,
    strongProduct hu' hta htb ((secondCancel hM.le hc hs hs' ha hb hu hw).mono_left hi),
    strongProduct hw' htb hta ((secondCancel hM.le hc hs hs' hb ha' hw hu).mono_left hi),
    ?_,hfr⟩
  have ht (n : ℕ) : ‖f n - 1 - s • X‖ ≤ D*s^2 :=
    (ha n).powers hM.le hc (step_pos hs n).le ((step_le hs n).trans hs')
      (hu n) (step_mul s n)
  have hlim : ‖A-1-s • X‖ ≤ D*s^2 :=
    wotBound (f := fun n => f n - 1 - s • X) (by positivity) (Eventually.of_forall ht)
      ((hA.sub_const (ofCLM (1 : Op E))).sub_const (ofCLM (s • X)))
  intro h1
  rw [h1,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hs.le] at hlim
  linarith [mul_lt_mul_of_pos_left hsx hs]

theorem tangent (u : Ultrafilter ι) (hg : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M)
    {v : ι → Γ} {t : ι → ℝ} {Z : ι → Op E} {R : ℝ} (hr : 0 < R)
    (ht : ∀ i, 0 < t i) (htz : Tendsto t u (𝓝 0))
    (he : ∀ i, ρ (v i) - 1 = t i • Z i) (hZ : ∀ i, ‖Z i‖ ≤ R)
    (hz : WL u Z X) (hx : X ≠ 0) (hf : FR X) : Motion ρ := by
  have hM := zero_lt_one.trans_le hm
  apply secondPowers hg hm (by positivity : 0 ≤ M*(M*R)^2) hx hf
  intro t ht'
  obtain ⟨A,B,hp,h1,h2⟩ := firstPowers u hg hm hr ht htz he hZ hz ht'
  exact ⟨A,B,hp,by unfold Taylor; linarith,by unfold Taylor; linarith⟩
end Thin
end

/- ## Quadratic estimates in a varying invariant metric -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def en (B : Wo E) (x y : E) := Complex.re ⟪B x,y⟫_ℂ

section
omit [CompleteSpace E]

theorem en_addL (B : Wo E) (x y z : E) :
    en B (x+y) z = en B x z + en B y z := by
  simp [en]

theorem en_addR (B : Wo E) (x y z : E) :
    en B x (y+z) = en B x y + en B x z := by
  simp [en]

theorem en_smulL (B : Wo E) (t : ℝ) (x y : E) :
    en B (t • x) y = t * en B x y := by
  change Complex.re ⟪B.toCLM (t • x), y⟫_ℂ = _
  rw [LinearMapClass.map_smul_of_tower,inner_smul_left_eq_smul,Complex.smul_re]
  rfl

theorem en_smulR (B : Wo E) (t : ℝ) (x y : E) :
    en B x (t • y) = t * en B x y := by
  unfold en
  rw [inner_smul_right_eq_smul,Complex.smul_re]
  rfl

end

theorem en_sym (B : Wo E) (h : star B = B) (x y : E) : en B x y = en B y x := by
  change Complex.re ⟪B x,y⟫_ℂ = _
  conv_lhs => rw [← h,ContinuousLinearMapWOT.star_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,← inner_conj_symm,Complex.conj_re]
  rfl

theorem en_bound {B : Wo E} (h : Good M B) (x y : E) :
    |en B x y| ≤ M^2 * ‖x‖ * ‖y‖ := by
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (B.toCLM.le_of_opNorm_le h.bd x) (norm_nonneg _)))

theorem en_inv {B : Wo E} {U : Op E} (h : act U B = B) (x y : E) :
    en B (U x) (U y) = en B x y := by
  simpa only [en,inner_conj_symm] using
    congrArg (fun z => Complex.re (conj z)) (show ⟪U y,B (U x)⟫_ℂ = ⟪y,B x⟫_ℂ by
      rw [← coeff,h])

theorem en_energy {B : Wo E} {U X : Op E} {t : ℝ} (ht : 0 < t)
    (hu : U - 1 = t • X) (hi : act U B = B) (x : E) :
    en B (X (X x)) x + en B (X x) (X x) + t * en B (X (X x)) (X x) = 0 := by
  have he (y : E) : U y = y + t • X y := by
    rw [sub_eq_iff_eq_add.mp hu,add_comm]
    rfl
  have h := en_inv hi (X x) x
  rw [he,he,en_addR,en_addL,en_smulL,en_smulR,en_addL,en_smulL] at h
  apply (mul_eq_zero.mp (show t * (en B (X (X x)) x + en B (X x) (X x) +
    t * en B (X (X x)) (X x)) = 0 by linarith)).resolve_left ht.ne'

theorem en_ineq {B : Wo E} {U X : Op E} {t : ℝ} (ht : 0 < t)
    (hu : U - 1 = t • X) (hi : act U B = B) (hg : Good M B)
    (hz : ‖X‖ ≤ 1) (hs : t * M^2 * M^2 ≤ 1/2) (x : E) :
    ‖X x‖^2 ≤ -(2*M^2) * en B (X (X x)) x := by
  have h1 := en_energy ht hu hi x
  have h2 : ‖X x‖^2 ≤ M^2 * en B (X x) (X x) := hg.lo _
  have h3 : - (M^2 * ‖X x‖^2) ≤ en B (X (X x)) (X x) := by
    apply neg_le_of_abs_le
    apply (en_bound hg _ _).trans
    rw [sq ‖X x‖,← mul_assoc]
    have he : ‖X (X x)‖ ≤ ‖X x‖ := by simpa using X.le_of_opNorm_le hz (X x)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (norm_nonneg _)
  linarith [congrArg (fun z : ℝ => M^2*z) h1,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ t*M^2 by positivity),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖X x‖)]

theorem en_lim (u : Ultrafilter ι) {B : ι → Wo E} {R : Wo E}
    (hb : ∀ i, Good M (B i)) (hr : Tendsto B u (𝓝 R))
    {v : ι → E} {y : E} (hv : Tendsto v u (𝓝 y)) (x : E) :
    Tendsto (fun i => en (B i) (v i) x) u (𝓝 (en R y x)) := by
  have h := vary (T := fun i => (B i).toCLM) (Eventually.of_forall fun i => (hb i).bd) hv
  have h1 := (tendsto_iff_forall_inner_apply_tendsto.mp hr y x)
  have h2 : Tendsto (fun i => ⟪x, B i (v i)⟫_ℂ) u (𝓝 ⟪x, R y⟫_ℂ) := by
    simpa only [toCLM_apply,inner_sub_right,inner_zero_right,sub_add_cancel,zero_add]
      using ((strongWeak h) x).add h1
  simpa only [Function.comp_def,inner_conj_symm,en] using
    (Complex.continuous_re.comp Complex.continuous_conj).continuousAt.tendsto.comp h2
end Thin
end

/- ## Strong convergence and products of normalized differences -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {Z : ι → Op E} {P Q D : Op E}

omit [CompleteSpace E] in
theorem zero_mulL {l : Filter ι} {v w : ι → Op E}
    (hv : Tendsto v l (𝓝 0)) (hw : ∀ i, ‖w i‖ ≤ M) :
    Tendsto (fun i => v i * w i) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)))
    (by simpa using hv.norm.mul_const M)

omit [CompleteSpace E] in
theorem zero_mulR {l : Filter ι} {v w : ι → Op E}
    (hv : Tendsto v l (𝓝 0)) (hw : ∀ i, ‖w i‖ ≤ M) :
    Tendsto (fun i => w i * v i) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)))
    (by simpa using hv.norm.const_mul M)

theorem square_lim (u : Ultrafilter ι) {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hz : ∀ i, ‖Z i‖ ≤ 1) (hw : WL u Z 0) (hQ : Q = 1 - V.starProjection)
    (ht : Tendsto (fun i => Q * Z i * Q) u (𝓝 0)) :
    ∃ D : Op E, (∀ x, Tendsto (fun i => Z i (Z i x)) u (𝓝 (D x))) ∧ ∀ x, D x ∈ V := by
  let P := V.starProjection
  have hb (i : ι) : ‖Z i * Z i‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (hz i) (hz i) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  obtain ⟨D,_,hd⟩ := wotLimit u _ zero_le_one (Eventually.of_forall hb)
  have htail (x : E) : Tendsto (fun i => Q (Z i (Z i x))) u (𝓝 0) := by
    have hx : Weakly u (fun i => Z i x) 0 := tendsto_iff_forall_inner_apply_tendsto.mp hw x
    have hp := compactWeak u (fr_proj V).compact (Eventually.of_forall fun i =>
      (Z i).le_of_opNorm_le (hz i) x) hx
    have h1 : Tendsto (fun i => Q (Z i (P (Z i x)))) u (𝓝 0) := by
      have hh := vary (T := Z) (Eventually.of_forall hz) hp
      simpa only [Function.comp_def,map_zero,sub_zero,P] using (Q.continuous.tendsto _).comp hh
    have h2 := eval_zero (zero_mulL ht hz) x
    have he (i : ι) : Q (Z i (Z i x)) =
        Q (Z i (P (Z i x))) + (Q * Z i * Q * Z i) x := by
      simp only [mul_apply_eq_comp,← map_add]
      have hh (z : E) : P z + Q z = z := by
        rw [hQ]; change P z + (z - P z) = z; abel
      rw [hh]
    simp_rw [he]
    simpa only [add_zero] using h1.add h2
  have hs := (strongHead u (V := V) hb hd (by rw [← hQ]; exact htail)).1
  refine ⟨D,hs,fun x => ?_⟩
  have hh : Q (D x) = 0 := tendsto_nhds_unique ((Q.continuous.tendsto _).comp (hs x)) (htail x)
  rw [hQ,_root_.sub_apply,one_apply_eq_self] at hh
  exact V.starProjection_eq_self_iff.mp (sub_eq_zero.mp hh).symm

theorem square_zero (u : Ultrafilter ι) (hP : IsCompactOperator P) (hQ : Q = 1-P)
    (hz : ∀ i, ‖Z i‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun i => Z i x) u (𝓝 0))
    (ht : Tendsto (fun i => Q * Z i * Q) u (𝓝 0)) :
    Tendsto (fun i => Z i * Z i) u (𝓝 0) := by
  have hp := strongCompact u hP (Eventually.of_forall hz) hs
  have h1 := zero_mulL hp hz
  have h2 := zero_mulR hp hz
  have h3 := hp.mul hp
  have h4 := zero_mulR ht hz
  have he (i : ι) : Z i * Z i = Z i * P * Z i + Z i * (Z i * P) -
      Z i * P * (Z i * P) + Z i * (Q * Z i * Q) := by
    rw [hQ]; noncomm_ring
  simp_rw [he]
  simpa only [zero_mul,add_zero,sub_zero] using ((h1.add h2).sub h3).add h4
end Thin
end

/- ## Recovery of a nonzero direction when the first weak limit vanishes -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {Z : ι → Op E} {D : Op E}

theorem square_nonzero (u : Ultrafilter ι) {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hz : ∀ i, ‖Z i‖ = 1)
    (ht : Tendsto (fun i => (1-V.starProjection)*Z i*(1-V.starProjection)) u (𝓝 0))
    (hd : ∀ x, Tendsto (fun i => Z i (Z i x)) u (𝓝 (D x)))
    {R : ι → Wo E} (hr : ∀ i, Good M (R i))
    (hi : ∀ᶠ i in (u : Filter ι), ∀ x, ‖Z i x‖^2 ≤ -(2*M^2) * en (R i) (Z i (Z i x)) x) :
    D ≠ 0 := by
  intro h0
  subst D
  have step' (v : ι → E) {L : ℝ} (hb : ∀ i, ‖v i‖ ≤ L)
      (he : Tendsto (fun i => Z i (Z i (v i))) u (𝓝 0)) :
      Tendsto (fun i => Z i (v i)) u (𝓝 0) := by
    have hh : Tendsto (fun i => ‖Z i (v i)‖^2) u (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_
        (show Tendsto (fun i => (2*M^2)*(M^2*‖Z i (Z i (v i))‖*L)) u (𝓝 0) by
          simpa using ((he.norm.const_mul (M^2)).mul_const L).const_mul (2*M^2))
      filter_upwards [hi] with i h
      refine (h (v i)).trans ?_
      rw [neg_mul,← mul_neg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (neg_le_abs _).trans ((en_bound (hr i) _ _).trans
        (mul_le_mul_of_nonneg_left (hb _) (by positivity)))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt)
  have hs (x : E) : Tendsto (fun i => Z i x) u (𝓝 0) :=
    step' (fun _ => x) (fun _ => le_rfl) (hd x)
  have ht' := square_zero u (fr_proj V).compact rfl (fun i => (hz i).le) hs ht
  have hlim : Tendsto Z u (𝓝 0) := by
    apply normZero
    intro v hv
    apply step' v hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      (Z i * Z i).le_of_opNorm_le_of_le le_rfl (hv i)) (by simpa using ht'.norm.mul_const 1)
  have he : Tendsto (fun i => ‖Z i‖) u (𝓝 (1 : ℝ)) := by simp only [hz]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique he (by simpa using hlim.norm))

structure Negative (D : Op E) (B : Wo E) : Prop where
  real : ∀ x : E, (Complex.re ⟪B x,x⟫_ℂ : ℂ) = ⟪B x,x⟫_ℂ
  pos : ∀ x : E, x ≠ 0 → 0 < en B x x
  neg : ∀ x : E, D x ≠ 0 → en B (D x) x < 0

theorem negative_limit (u : Ultrafilter ι) {ρ : Γ →* Op E} (hb : ∀ g, ‖ρ g‖ ≤ M)
    (hm : 0 < M) {t : ι → ℝ} {v : ι → Γ}
    (ht : ∀ i, 0 < t i) (htz : Tendsto t u (𝓝 0))
    (he : ∀ i, ρ (v i) - 1 = t i • Z i) (hz : ∀ i, ‖Z i‖ = 1)
    {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hq : Tendsto (fun i => (1-V.starProjection)*Z i*(1-V.starProjection)) u (𝓝 0))
    (hd : ∀ x, Tendsto (fun i => Z i (Z i x)) u (𝓝 (D x))) :
    D ≠ 0 ∧ ∃ B : Wo E, Negative D B := by
  choose R hr hi using fun i => metric ρ hm hb (v i)
  have hsmall : ∀ᶠ i in (u : Filter ι), t i * M^2 * M^2 ≤ 1/2 := by
    have hl : Tendsto (fun i => t i * M^2 * M^2) u (𝓝 0) := by
      simpa using (htz.mul_const (M^2)).mul_const (M^2)
    exact hl.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  have hineq := hsmall.mono fun i h => en_ineq (ht i) (he i) (hi i) (hr i) (hz i).le h
  obtain ⟨B,_,hB⟩ := ulim (wotBall E (sq_nonneg M)) u R
    (Eventually.of_forall fun i => (hr i).bd)
  have hg : Good M B := (good_closed M).mem_of_tendsto hB (Eventually.of_forall hr)
  refine ⟨square_nonzero u hz hq hd hr hineq,B,?_,?_,?_⟩
  · exact fun x => ((ContinuousLinearMap.isPositive_iff_complex _).mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hg.pos hm)) x).1
  · intro x hx
    exact pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hx) 2) (hg.lo x))
      (sq_nonneg M)
  · intro x hx
    have hh : ‖D x‖^2 ≤ -(2*M^2) * en B (D x) x := by
      refine le_of_tendsto_of_tendsto ((hd x).norm.pow 2)
        ((en_lim u hr hB (hd x) x).const_mul _) ?_
      filter_upwards [hineq] with i hh
      exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖Z i (Z i x)‖ ≤ ‖Z i x‖ by
        simpa using (Z i).le_of_opNorm_le (hz i).le (Z i x)) 2).trans (hh x)
    by_contra! hn
    exact (not_le.mpr (pow_pos (norm_pos_iff.mpr hx) 2))
      (hh.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hn))
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End

omit [CompleteSpace E] in
theorem eigenOn {D : Op E} {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hne : ∃ x ∈ V, x ≠ (0 : E)) (h : Keeps D V) :
    ∃ (c : ℂ) (x : E), x ∈ V ∧ x ≠ 0 ∧ D x = c • x := by
  obtain ⟨y,hy,hy'⟩ := hne
  have : Nontrivial V := ⟨⟨⟨y,hy⟩,0,fun e => hy' (congrArg Subtype.val e)⟩⟩
  let f := D.toLinearMap.restrict (p := V) h
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x,hx,hn⟩ := hc.exists_hasEigenvector
  exact ⟨c,x,x.property,fun e => hn (Subtype.ext e),
    congrArg Subtype.val (mem_eigenspace_iff.mp hx)⟩

variable {D A B : Op E} {R : Wo E}

omit [CompleteSpace E]

theorem Negative.inj (h : Negative D R) (x : E) (hn : D x ≠ 0) : D (D x) ≠ 0 := by
  intro he
  let t := -en R (D x) x / en R (D x) (D x)
  have hp := h.pos _ hn
  have hh : D (x + t • D x) = D x := by
    rw [map_add,LinearMapClass.map_smul_of_tower,he,smul_zero,add_zero]
  have hi := h.neg _ (show D (x + t • D x) ≠ 0 from hh.trans_ne hn)
  rw [hh,en_addR,en_smulR] at hi
  have ht : t * en R (D x) (D x) = -en R (D x) x := div_mul_cancel₀ _ hp.ne'
  linarith

theorem Negative.eigen (h : Negative D R) {x : E} {c : ℂ}
    (hx : x ≠ 0) (hc : D x = c • x) (hn : D x ≠ 0) : c.re < 0 := by
  have hh := h.neg x hn
  rw [hc] at hh
  have he : en R (c • x) x = c.re * en R x x := by
    unfold en
    rw [map_smul,inner_smul_left,← h.real x,Complex.mul_re,Complex.conj_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [he] at hh
  exact neg_of_mul_neg_left hh (h.pos x hx).le

theorem Negative.anti (h : Negative D R) (hn : D ≠ 0) (hf : FR D)
    (hi : ∀ x, D x ≠ 0 → B (D x) ≠ 0) : D * B ≠ -(B * D) := by
  intro he
  obtain ⟨V,hV,hv⟩ := hf
  let W := LinearMap.range D.toLinearMap
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ V by rintro _ ⟨x,rfl⟩; exact hv x)
  have hne : ∃ x ∈ W, x ≠ (0 : E) := by
    by_contra! hh
    exact hn (ContinuousLinearMap.ext fun x => hh _ ⟨x,rfl⟩)
  obtain ⟨c,y,⟨x,hx⟩,hy,hc⟩ := eigenOn (D := D) hne (fun z _ => ⟨z,rfl⟩)
  change D x = y at hx
  subst y
  have hx' := h.inj x hy
  have hh := h.eigen hy hc hx'
  have hb := hi x hy
  have hc' : D (B (D x)) = (-c) • B (D x) := by
    rw [← mul_apply_eq_comp, he, _root_.neg_apply, mul_apply_eq_comp,hc,map_smul,neg_smul]
  have hn' : D (B (D x)) ≠ 0 := by
    rw [hc']
    exact smul_ne_zero (neg_ne_zero.mpr (by intro e; simp [e] at hh)) hb
  have h' := h.eigen hb hc' hn'
  rw [Complex.neg_re] at h'
  linarith

theorem Negative.detect (h : Negative D R) (hn : D ≠ 0) (hf : FR D)
    (_hab : A*B = 1) (hba : B*A = 1) (hi : ∀ x, D x ≠ 0 → (A-B) (D x) ≠ 0) :
    D * B - A * D ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  have h' : D * A = B * D := by
    have hu := congrArg (fun T => B * T * A) hh
    rw [mul_assoc B (D * B),mul_assoc D,hba,mul_one,← mul_assoc B A,hba,one_mul] at hu
    exact hu.symm
  apply h.anti hn hf hi
  rw [mul_sub,sub_mul,hh,h',neg_sub]
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

section
omit [CompleteSpace E]
theorem FR.sub {A B : Op E} (h : FR A) (k : FR B) : FR (A-B) := by
  obtain ⟨V,hV,hv⟩ := k
  rw [sub_eq_add_neg]
  exact h.add ⟨V,hV,fun x => V.neg_mem (hv x)⟩

theorem diff_conj (ρ : Γ →* Op E) (g k : Γ) :
    ρ (g*k*g⁻¹) - 1 = ρ g * (ρ k-1) * ρ g⁻¹ := by
  rw [map_mul,map_mul,mul_sub,sub_mul,mul_one,invR]

theorem bil_comm {ρ : Γ →* Op E} {p q : Γ} {t : ℝ} {X Y : Op E}
    (hp : ρ p - 1 = t • X) (hq : ρ q - 1 = t • Y) :
    ρ (p⁻¹*q⁻¹*p*q)-1 = t^2 • (ρ (p⁻¹*q⁻¹) * (X*Y-Y*X)) := by
  have hh : ρ p * ρ q - ρ q * ρ p = t^2 • (X*Y-Y*X) := by
    calc
      _ = (ρ p - 1)*(ρ q-1) - (ρ q-1)*(ρ p-1) := by noncomm_ring
      _ = _ := by rw [hp,hq,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
        mul_smul_comm,smul_smul,smul_smul,← smul_sub,sq]
  rw [← mul_smul_comm,← hh,mul_sub,← map_mul,← map_mul,← map_mul,← map_mul,
    show p⁻¹*q⁻¹*(q*p) = 1 by rw [mul_assoc,← mul_assoc q⁻¹,inv_mul_cancel,one_mul,inv_mul_cancel],map_one,mul_assoc (p⁻¹*q⁻¹) p q]

theorem prod_bound {A B : Op E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem inv_lim {ρ : Γ →* Op E} (hg : ∀ g, ‖ρ g‖ ≤ M) {l : Filter ι} {v : ι → Γ}
    (h : Tendsto (fun i => ρ (v i)-1) l (𝓝 0)) :
    Tendsto (fun i => ρ ((v i)⁻¹)) l (𝓝 1) := by
  have he := zero_mulR h (fun i => hg ((v i)⁻¹))
  simp only [mul_sub,invL,mul_one] at he
  simpa only [sub_sub_cancel,sub_zero] using he.const_sub (1 : Op E)

end

theorem square_sand (u : Ultrafilter ι) {Z : ι → Op E} {D A : Op E}
    (hz : ∀ i, ‖Z i‖ ≤ 1) (hw : WL u Z 0)
    (hd : ∀ x, Tendsto (fun i => Z i (Z i x)) u (𝓝 (D x)))
    (hk : IsCompactOperator (A-1 : Op E)) (x : E) :
    Tendsto (fun i => Z i (A (Z i x))) u (𝓝 (D x)) := by
  have hx : Weakly u (fun i => Z i x) 0 := tendsto_iff_forall_inner_apply_tendsto.mp hw x
  have ht := compactWeak u hk (Eventually.of_forall fun i => (Z i).le_of_opNorm_le (hz i) x) hx
  have hv := vary (T := Z) (Eventually.of_forall hz) ht
  simpa only [_root_.sub_apply,one_apply_eq_self,map_zero,sub_zero,map_sub,sub_add_cancel,
    zero_add] using hv.add (hd x)

theorem bracket (u : Ultrafilter ι) {ρ : Γ →* Op E} (hg : ∀ g, ‖ρ g‖ ≤ M)
    (hm : 1 ≤ M) (hk : ∀ g, IsCompactOperator (ρ g-1 : Op E))
    {v : ι → Γ} {t : ι → ℝ} {Z : ι → Op E} {D : Op E}
    (ht : ∀ i, 0 < t i) (htz : Tendsto t u (𝓝 0))
    (he : ∀ i, ρ (v i) - 1 = t i • Z i) (hz : ∀ i, ‖Z i‖ ≤ 1)
    (hw : WL u Z 0) (hd : ∀ x, Tendsto (fun i => Z i (Z i x)) u (𝓝 (D x)))
    (g : Γ) (hne : D*ρ g⁻¹ - ρ g*D ≠ 0) (hfr : FR D) : Motion ρ := by
  have hM := zero_lt_one.trans_le hm
  let q (i : ι) := g*v i*g⁻¹
  let Y (i : ι) := ρ g * Z i * ρ g⁻¹
  let F (i : ι) := Z i*Y i-Y i*Z i
  let r (i : ι) := (v i)⁻¹*(q i)⁻¹
  have hy (i : ι) : ρ (q i) - 1 = t i • Y i := by
    unfold q Y
    rw [diff_conj,he,mul_smul_comm,smul_mul_assoc]
  have hyb (i : ι) : ‖Y i‖ ≤ M^2 := by
    simpa only [mul_one,sq] using prod_bound (prod_bound (hg g) (hz i)) (hg g⁻¹)
  have hfb (i : ι) : ‖ρ (r i) * F i‖ ≤ M * (M^2+M^2) := by
    apply prod_bound (hg _)
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using prod_bound (hz i) (hyb i))
      (by simpa using prod_bound (hyb i) (hz i)))
  have htv : Tendsto (fun i => ρ (v i)-1) u (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) htz
    rw [he,norm_smul,Real.norm_of_nonneg (ht i).le]
    exact mul_le_of_le_one_right (ht i).le (hz i)
  have htq : Tendsto (fun i => ρ (q i)-1) u (𝓝 0) := by
    simp only [q,diff_conj]
    simpa using (htv.const_mul (ρ g)).mul_const (ρ g⁻¹)
  have htr : Tendsto (fun i => ρ (r i)) u (𝓝 1) := by
    simpa only [r,map_mul,one_mul] using (inv_lim hg htv).mul (inv_lim hg htq)
  have hf (x : E) : Tendsto (fun i => F i x) u (𝓝 ((D*ρ g⁻¹-ρ g*D) x)) :=
    (square_sand u hz hw hd (hk g) (ρ g⁻¹ x)).sub
      (((ρ g).continuous.tendsto _).comp (square_sand u hz hw hd (hk g⁻¹) x))
  have hu : WL u (fun i => ρ (r i)*F i) (D*ρ g⁻¹-ρ g*D) := by
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    have hh : Tendsto (fun i => ρ (r i) (F i x)) u (𝓝 ((D*ρ g⁻¹-ρ g*D) x)) := by
      have ev (z : E) : Tendsto (fun i => ρ (r i) z) u (𝓝 z) := by
        have hv : Tendsto (fun i => ρ (r i)-1) u (𝓝 0) := by simpa using htr.sub_const 1
        simpa only [_root_.sub_apply,one_apply_eq_self,sub_add_cancel,zero_add]
          using (eval_zero hv z).add_const z
      exact strongVary (T := fun i => ρ (r i)) (Eventually.of_forall fun i => hg (r i))
        (hf x) (ev _)
    exact strongWeak hh y
  exact tangent u hg hm (by positivity : 0 < M * (M^2+M^2))
    (fun i => pow_pos (ht i) 2) (by simpa using htz.pow 2)
    (fun i => bil_comm (he i) (hy i)) hfb hu hne
    ((hfr.mul _).sub (hfr.lmul _))
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

theorem recover (u : Ultrafilter ι) {ρ : Γ →* Op E} (hg : ∀ g, ‖ρ g‖ ≤ M)
    (hm : 1 ≤ M) (hk : ∀ g, IsCompactOperator (ρ g-1 : Op E))
    {v : ι → Γ} {t : ι → ℝ} {Z : ι → Op E} (ht : ∀ i, 0 < t i)
    (htz : Tendsto t u (𝓝 0)) (he : ∀ i, ρ (v i) - 1 = t i • Z i)
    (hz : ∀ i, ‖Z i‖ = 1) {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hq : Tendsto (fun i => (1-V.starProjection)*Z i*(1-V.starProjection)) u (𝓝 0))
    (g : Γ) (hi : ∀ x ∈ V, x ≠ (0 : E) → (ρ g - ρ g⁻¹) x ≠ 0) : Motion ρ := by
  have hzb (i : ι) := (hz i).le
  obtain ⟨X,_,hw⟩ := wotLimit u Z zero_le_one (Eventually.of_forall hzb)
  by_cases hx : X = 0
  · subst X
    obtain ⟨D,hd,hv⟩ := square_lim u hzb hw (V := V) rfl hq
    obtain ⟨hn,R,hR⟩ := negative_limit u hg (zero_lt_one.trans_le hm) ht htz he hz hq hd
    have hf : FR D := ⟨V,inferInstance,hv⟩
    exact bracket u hg hm hk ht htz he hzb hw hd g
      (hR.detect hn hf (invR _ _) (invL _ _) (fun x => hi _ (hv x))) hf
  apply tangent u hg hm zero_lt_one ht htz he hzb hw hx
  let P := V.starProjection
  let Q : Op E := 1-P
  have hu : Q * X * Q = 0 := by
    apply ofCLM_injective
    exact tendsto_nhds_unique ((hw.const_mul (ofCLM Q)).mul_const (ofCLM Q))
      ((continuous_ofCLM.tendsto _).comp hq)
  have he' : X = P*X + Q*X*P := by
    calc
      X = P*X + Q*X*P + Q*X*Q := by unfold Q; noncomm_ring
      _ = _ := by rw [hu,add_zero]
  rw [he']
  exact ((fr_proj V).mul _).add ((fr_proj V).lmul _)
end Thin
end

/- ## Spectral estimates for a unitary close to the identity -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End

structure Near (A B : Op E) : Prop where
  left : B * A = 1
  right : A * B = 1
  starEq : star A = B
  small : ‖A-1‖ ≤ 1/16
  ko : IsCompactOperator (A-1 : Op E)
  ki : IsCompactOperator (B-1 : Op E)

variable {A B T : Op E}

def imagPart (A B : Op E) : Op E := Complex.I • (A-B)

theorem Near.sa (h : Near A B) : (imagPart A B).IsSymmetric := by
  have he : star B = A := by rw [← h.starEq,star_star]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (Complex.I • (A-B)) = _
  rw [star_smul,star_sub,h.starEq,he,Complex.star_def,Complex.conj_I,neg_smul,
    ← smul_neg,neg_sub]
  rfl

theorem Near.co (h : Near A B) : IsCompactOperator (imagPart A B) := by
  have hc : IsCompactOperator (A-1-(B-1) : Op E) := h.ko.sub h.ki
  rw [sub_sub_sub_cancel_right] at hc
  exact hc.smul Complex.I

theorem Near.norm (h : Near A B) (x : E) : ‖A x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hi := gram A x
  rw [h.starEq,h.left,ofCLM_one,quad_one] at hi
  exact hi.symm

theorem Near.normB (h : Near A B) (x : E) : ‖B x‖ = ‖x‖ := by
  rw [← h.norm (B x),← mul_apply_eq_comp,h.right,one_apply_eq_self]

theorem Near.norm_le (h : Near A B) : ‖A‖ ≤ 1 := by
  exact A.opNorm_le_bound zero_le_one (fun x => by rw [h.norm,one_mul])

theorem Near.normB_le (h : Near A B) : ‖B‖ ≤ 1 :=
  B.opNorm_le_bound zero_le_one (fun x => by rw [h.normB,one_mul])

theorem Near.one (h : Near A B) (x : E) (hx : A x = B x) :
    A x = x := by
  have he : A (A x) = x := by rw [hx,← mul_apply_eq_comp,h.right,one_apply_eq_self]
  have hd := (A-1).le_of_opNorm_le h.small (A x - x)
  have hi : (A-1) (A x-x) = -((2 : ℝ) • (A x-x)) := by
    rw [_root_.sub_apply,one_apply_eq_self,map_sub,he,two_smul]
    abel
  rw [hi,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (A x-x)]))

theorem Near.fixed (h : Near A B) (x : E) (hx : imagPart A B x = 0) : A x = x := by
  apply h.one
  change Complex.I • (A x - B x) = 0 at hx
  exact sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left Complex.I_ne_zero)

omit [CompleteSpace E] in
theorem keeps_eigen (h : A*T = T*A) (c : ℂ) : Keeps A (eigenspace T.toLinearMap c) := by
  intro x hx
  have he : T x = c • x := mem_eigenspace_iff.mp hx
  apply mem_eigenspace_iff.mpr
  change T (A x) = _
  rw [← mul_apply_eq_comp,← h,mul_apply_eq_comp,he,map_smul]

theorem Near.ka (h : Near A B) (c : ℂ) :
    Keeps A (eigenspace (imagPart A B).toLinearMap c) := by
  apply keeps_eigen
  rw [imagPart,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h.left,h.right]

theorem Near.kb (h : Near A B) (c : ℂ) :
    Keeps B (eigenspace (imagPart A B).toLinearMap c) := by
  apply keeps_eigen
  rw [imagPart,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h.left,h.right]

theorem Near.closeEig (h : Near A B) {x : E} (hx : x ≠ 0) {c : ℂ} (he : A x = c • x) :
    ‖c-1‖ ≤ 1/16 := by
  have hh := (A-1).le_of_opNorm_le h.small x
  rw [_root_.sub_apply,one_apply_eq_self,he,← show (c-1) • x = c • x - x from
    by rw [sub_smul,one_smul],norm_smul] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx)

theorem Near.swap (h : Near A B) : Near B A := by
  refine ⟨h.right,h.left,by rw [← h.starEq,star_star],?_,h.ki,h.ko⟩
  simpa only [star_sub,star_one,h.starEq] using (norm_star (A-1)).trans_le h.small

omit [CompleteSpace E] in
theorem imag_eig {μ : ℂ} {x : E} (hx : x ∈ eigenspace (imagPart A B).toLinearMap μ) :
    A x - B x = (Complex.I⁻¹ * μ) • x := by
  have he : Complex.I • (A x - B x) = μ • x := mem_eigenspace_iff.mp hx
  rw [mul_smul,← he,inv_smul_smul₀ Complex.I_ne_zero]

theorem Near.scalar (h : Near A B) {μ : ℂ} {x : E} {c : ℂ}
    (hx : x ∈ eigenspace (imagPart A B).toLinearMap μ) (hn : x ≠ 0) (he : A x = c • x)
    (y : E) (hy : y ∈ eigenspace (imagPart A B).toLinearMap μ) : A y = c • y := by
  let d := c - Complex.I⁻¹ * μ
  have hb : B x = d • x := by
    unfold d
    rw [sub_smul,← he,← imag_eig hx,sub_sub_cancel]
  have hdc : d*c = 1 := by
    have hh : (d*c) • x = (1 : ℂ) • x := by
      rw [one_smul,mul_comm,mul_smul,← hb,← map_smul,← he,← mul_apply_eq_comp,h.left,
        one_apply_eq_self]
    exact smul_left_injective ℂ hn hh
  let z := A y - c • y
  have hz : z = B y - d • y := by
    unfold z d
    rw [sub_smul,← imag_eig hy]
    abel
  have ha : A z = -d • z := by
    calc
      A z = A (B y - d • y) := congrArg A hz
      _ = y - d • A y := by rw [map_sub,map_smul,← mul_apply_eq_comp,h.right,one_apply_eq_self]
      _ = -d • z := by rw [neg_smul]; unfold z; rw [smul_sub,smul_smul,hdc,one_smul,neg_sub]
  by_contra hne
  have h1 := h.closeEig (sub_ne_zero.mpr hne) ha
  have h2 := h.swap.closeEig hn hb
  have h3 := norm_add_le (-d-1) (d-1)
  rw [show -d-1+(d-1) = -(2 : ℂ) by ring,norm_neg] at h3
  norm_num at h3
  linarith
end Thin
end

/- ## Detection on a single eigenspace -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End
variable {A B T : Op E} {c : ℂ}

def eig (A : Op E) (c : ℂ) := eigenspace A.toLinearMap c

omit [CompleteSpace E] in
theorem eig_iff {x : E} : x ∈ eig A c ↔ A x = c • x := mem_eigenspace_iff

theorem Near.eig_fd (h : Near A B) (hc : c ≠ 1) : FiniteDimensional ℂ (eig A c) := by
  have hd : FiniteDimensional ℂ (eig (A-1) (c-1)) := ContinuousLinearMap.finite_dimensional_eigenspace h.ko (c-1) (sub_ne_zero.mpr hc)
  apply Submodule.finiteDimensional_of_le (S₂ := eig (A-1) (c-1))
  intro x hx
  rw [eig_iff,_root_.sub_apply,one_apply_eq_self,eig_iff.mp hx,sub_smul,one_smul]

theorem Near.on_eig (h : Near A B) {μ : ℂ} (hμ : μ ≠ 0)
    {x : E} (hx : x ∈ eig (imagPart A B) μ) (hn : x ≠ 0) :
    ∃ c : ℂ, c ≠ 1 ∧ x ∈ eig A c := by
  have : FiniteDimensional ℂ (eig (imagPart A B) μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace h.co _ hμ
  obtain ⟨c,y,hy,hy',he⟩ := eigenOn (D := A) (V := eig (imagPart A B) μ)
    ⟨x,hx,hn⟩ (h.ka μ)
  refine ⟨c,?_,eig_iff.mpr (h.scalar hy hy' he x hx)⟩
  intro hc
  subst c
  rw [one_smul] at he
  have hh : B y = y := by
    calc
      _ = B (A y) := by rw [he]
      _ = _ := by rw [← mul_apply_eq_comp,h.left,one_apply_eq_self]
  have hy1 := eig_iff.mp hy
  unfold imagPart at hy1
  rw [_root_.smul_apply,_root_.sub_apply,he,hh,sub_self,smul_zero] at hy1
  exact smul_ne_zero hμ hy' hy1.symm

theorem Near.annihilate (h : Near A B)
    (ht : ∀ c : ℂ, c ≠ 1 → ∀ x ∈ eig A c, T x = 0) : T * (A-1) = 0 := by
  have hh (y : E) : A (star T y) = star T y := by
    apply h.fixed
    apply spectral_zero h.co h.sa
    intro μ hμ x hx
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    by_cases hn : x = 0
    · rw [hn,map_zero,inner_zero_left]
    obtain ⟨c,hc,he⟩ := h.on_eig hμ hx hn
    rw [ht c hc x he,inner_zero_left]
  apply star_injective
  rw [star_mul,star_sub,h.starEq,star_one,star_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self]
  change B (star T y) - star T y = 0
  have he : B (A (star T y)) = star T y := by rw [← mul_apply_eq_comp,h.left,one_apply_eq_self]
  rwa [hh,← sub_eq_zero] at he

omit [CompleteSpace E] in
theorem keeps_inverse {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (h : Keeps A V) (hi : B*A = 1) : Keeps B V := by
  let f := A.toLinearMap.restrict (p := V) h
  have he (x : V) : B (f x) = (x : E) := by
    change B (A x) = _
    rw [← mul_apply_eq_comp,hi,one_apply_eq_self]
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← he x,← he y,hxy]
  intro x hx
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hf ⟨x,hx⟩
  have hb := he z
  rw [hz] at hb
  exact (show B x = _ from hb).symm ▸ z.property

omit [CompleteSpace E] in
theorem shear (ρ : Γ →* Op E) (hb : ∀ g, ‖ρ g‖ ≤ M) (g : Γ)
    (hn : (ρ g-1)*(ρ g-1) = 0) : ρ g = 1 := by
  have hp (n : ℕ) : ρ (g^n) - 1 = (n : ℝ) • (ρ g-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (ρ (g^n)-1)*(ρ g-1) = 0 := by rw [ih,smul_mul_assoc,hn,smul_zero]
      rw [pow_succ,map_mul,Nat.cast_add,Nat.cast_one,add_smul,one_smul,← ih]
      calc
        _ = (ρ (g^n)-1)+(ρ g-1)+(ρ (g^n)-1)*(ρ g-1) := by noncomm_ring
        _ = _ := by rw [he,add_zero]
  by_contra h
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt ((M + ‖(1 : Op E)‖)/‖ρ g - 1‖)
  have hl := (norm_sub_le (ρ (g^n)) 1).trans (add_le_add_left (hb _) _)
  rw [hp,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)] at hl
  exact not_lt.mpr hl ((div_lt_iff₀ hh).mp hn)

theorem column (ρ : Γ →* Op E) (hb : ∀ g, ‖ρ g‖ ≤ M) (a b : Γ)
    (h : Near (ρ a) (ρ a⁻¹)) (hn : ρ a * ρ b ≠ ρ b * ρ a) :
    ∃ (c : ℂ) (x : E), c ≠ 1 ∧ x ∈ eig (ρ a) c ∧ ρ b x ∉ eig (ρ a) c := by
  by_contra! hf
  let p := b⁻¹*a*b*a⁻¹
  let U : Op E := ρ p - 1
  have hu (c : ℂ) (hc : c ≠ 1) (x : E) (hx : x ∈ eig (ρ a) c) : U x = 0 := by
    have hx' : ρ a⁻¹ x ∈ eig (ρ a) c := keeps_eigen (A := ρ a⁻¹) (T := ρ a)
      ((invL ρ a).trans (invR ρ a).symm) c x hx
    have he := eig_iff.mp (hf c _ hc hx')
    unfold U p
    simp only [map_mul,mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self]
    rw [he,← map_smul,← eig_iff.mp hx',← mul_apply_eq_comp (ρ a) (ρ a⁻¹),invR,
      one_apply_eq_self,undo,sub_self]
  have h1 := h.annihilate hu
  have h2 : U * ρ b⁻¹ * (ρ a-1) = 0 := by
    apply h.annihilate
    intro c hc x hx
    have := h.eig_fd hc
    exact hu c hc _ (keeps_inverse (V := eig (ρ a) c) (A := ρ b) (fun z hz => hf c z hc hz) (invL ρ b) x hx)
  have he : U * ρ b⁻¹ * ρ a = U * ρ b⁻¹ := by
    rwa [mul_sub,mul_one,sub_eq_zero] at h2
  have he' : U * ρ a⁻¹ = U := by
    rw [mul_sub,mul_one,sub_eq_zero] at h1
    exact (show U * ρ a⁻¹ = U * ρ a * ρ a⁻¹ by rw [h1]).trans
      (by rw [mul_assoc,invR,mul_one])
  have hp : ρ p = 1 := by
    apply shear ρ hb
    change U * (ρ (b⁻¹*a*b*a⁻¹)-1) = 0
    rw [mul_sub,mul_one,map_mul,map_mul,map_mul,← mul_assoc,← mul_assoc,← mul_assoc,
      he,mul_assoc U,invL,mul_one,he',sub_self]
  apply hn
  have heq := congrArg (fun T => ρ b * T * ρ a) hp
  unfold p at heq
  simp only [map_mul, mul_one] at heq
  rw [← mul_assoc (ρ b) _ (ρ a⁻¹),← mul_assoc (ρ b) _ (ρ b),
    ← mul_assoc (ρ b) _ (ρ a),invR,one_mul,mul_assoc _ (ρ a⁻¹),invL,mul_one] at heq
  exact heq
end Thin
end

/- ## Controlling the orthogonal complement of a finite spectral sum -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End

def shift (A : Op E) (c : ℂ) : Op E := A - c • (1 : Op E)

variable {A B : Op E} {c : ℂ}

omit [CompleteSpace E] in
theorem shift_at (A : Op E) (c : ℂ) (x : E) : shift A c x = A x - c • x := rfl

omit [CompleteSpace E] in
theorem shift_zero (A : Op E) (c : ℂ) (x : E) :
    shift A c x = 0 ↔ x ∈ eig A c := by rw [shift_at,sub_eq_zero,eig_iff]

theorem Near.orth (h : Near A B) (hc : ‖c‖ = 1) (x : E) :
    shift A c x ∈ (eig A c)ᗮ := by
  intro y hy
  have he : B y = conj c • y := by
    have hl : B (A (conj c • y)) = conj c • y := by
      rw [← mul_apply_eq_comp,h.left,one_apply_eq_self]
    rwa [map_smul,eig_iff.mp hy,smul_smul,Complex.conj_mul',hc,Complex.ofReal_one,one_pow,
      one_smul] at hl
  have hh : ⟪y,A x⟫_ℂ = c * ⟪y,x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      h.starEq,he,inner_smul_left,starRingEnd_self_apply]
  rw [shift_at,inner_sub_right,inner_smul_right,hh,sub_self]

theorem Near.gap (h : Near A B) (hc : ‖c‖ = 1) (hn : c ≠ 1) :
    ∃ d > (0 : ℝ), ∀ x ∈ (eig A c)ᗮ, d*‖x‖ ≤ ‖shift A c x‖ := by
  let V := (eig A c)ᗮ
  have hi : Keeps (A-1) V := by
    intro x hx
    have he : (A-1 : Op E) x = shift A c x + (c-1) • x := by
      rw [shift_at,_root_.sub_apply,one_apply_eq_self,sub_smul,one_smul]; abel
    rw [he]
    exact V.add_mem (h.orth hc x) (V.smul_mem _ hx)
  let T : Op V := (A-1 : Op E).restrict (p := V) (q := V) hi
  have hk : IsCompactOperator T :=
    IsCompactOperator.restrict' (f := (A-1 : Op E).toLinearMap) h.ko (V := V) hi
  have he (x : V) : ((T - (c-1) • (1 : Op V)) x : E) = shift A c x := by
    change A x - x.val - (c-1) • x.val = _
    rw [shift_at,sub_smul,one_smul]; abel
  have hh : ¬ HasEigenvalue T.toLinearMap (c-1) := by
    intro hv
    obtain ⟨x,hx,hx'⟩ := hv.exists_hasEigenvector
    have ha : T x = (c-1) • x := mem_eigenspace_iff.mp hx
    have h0 : (x : E) ∈ eig A c := by
      apply (shift_zero _ _ _).mp
      rw [← he,_root_.sub_apply,_root_.smul_apply,one_apply_eq_self,ha,sub_self]
      rfl
    exact hx' (Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (x.property _ h0)))
  obtain ⟨d,hd,hd'⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp
    (hk.antilipschitz_of_not_hasEigenvalue (sub_ne_zero.mpr hn) hh)
  refine ⟨d,hd,fun x hx => ?_⟩
  have hl := hd' (⟨x,hx⟩ : V)
  rw [← he (⟨x,hx⟩ : V)]
  exact hl

omit [CompleteSpace E] in
theorem proj_delta {V : Submodule ℂ E} [V.HasOrthogonalProjection]
    (x : E) (hx : x ∈ Vᗮ) (y : E) :
    ‖x‖ - ‖y-x‖ ≤ ‖y - V.starProjection y‖ := by
  have he := Vᗮ.starProjection.le_of_opNorm_le Vᗮ.starProjection_norm_le (y-x)
  rw [map_sub,proj_self hx,Submodule.starProjection_orthogonal_val,one_mul] at he
  linarith [norm_sub_norm_le x (y-V.starProjection y),norm_sub_rev x (y-V.starProjection y)]

theorem shift_lower (h : Near A B) (hn : c ≠ 1) {d : ℝ} (hd : 0 < d)
    (hb : ∀ x ∈ (eig A c)ᗮ, d*‖x‖ ≤ ‖shift A c x‖)
    {x : E} (hx : x ∈ (eig A c)ᗮ) {U : Op E} (hu : ‖U-1‖ ≤ 1/2) :
    d/2*‖x‖ ≤ ‖shift A c (U x)‖ := by
  have := h.eig_fd hn
  let V := eig A c
  let z := U x - V.starProjection (U x)
  have hz := hb z (Submodule.sub_starProjection_mem_orthogonal _)
  have he : shift A c z = shift A c (U x) := by
    unfold z
    rw [map_sub,(shift_zero _ _ _).mpr (V.starProjection_apply_mem _),sub_zero]
  rw [he] at hz
  have hu' : ‖U x - x‖ ≤ 1/2 * ‖x‖ := (U-1).le_of_opNorm_le hu x
  have hp : ‖x‖/2 ≤ ‖z‖ := by unfold z; linarith [proj_delta x hx (U x)]
  linarith [mul_le_mul_of_nonneg_left hp hd.le]
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

open Module.End
variable {A B T Q : Op E}

theorem proj_comm {V : Submodule ℂ E} [V.HasOrthogonalProjection]
    (ha : Keeps A V) (hb : Keeps (star A) V) :
    V.starProjection * A = A * V.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.eq_starProjection_of_mem_orthogonal (ha _ (V.starProjection_apply_mem x))
  intro y hy
  change ⟪y,A x - A (V.starProjection x)⟫_ℂ = 0
  rw [← map_sub,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact (show x - V.starProjection x ∈ Vᗮ from
    Submodule.sub_starProjection_mem_orthogonal x) _ (hb y hy)

structure Tail (A B Q : Op E) (r : ℝ) : Prop where
  n : ‖Q‖ ≤ 1
  e : Q*Q = Q
  a : Q*A = A*Q
  b : Q*B = B*Q
  l : ‖(A-1)*Q‖ ≤ r
  k : ‖Q*(B-1)‖ ≤ r

theorem Near.tail (h : Near A B) {r : ℝ} (hr : 0 < r) :
    ∃ V : Submodule ℂ E, ∃ _ : FiniteDimensional ℂ V,
      Tail A B (1-V.starProjection) r ∧ ∀ x ∈ V, x ≠ (0 : E) → (A-B) x ≠ 0 := by
  let Z := imagPart A B
  let U (i : {μ : ℂ // μ ≠ 0}) := eig Z i.val
  have hd (i) : FiniteDimensional ℂ (U i) :=
    ContinuousLinearMap.finite_dimensional_eigenspace h.co _ i.property
  have hk (x : E) (hx : x ∈ (⨆ i, U i)ᗮ) : (A-1 : Op E) x = 0 := by
    have hz := spectral_zero h.co h.sa x (fun μ hm => ortho_sup.mp hx ⟨μ,hm⟩)
    exact sub_eq_zero.mpr (h.fixed x hz)
  obtain ⟨s,hs⟩ := approx_fin U h.ko hk hr
  let V := spanF U s
  have hv : FiniteDimensional ℂ V := spanF_fd hd s
  let Q := Vᗮ.starProjection
  have hq : Q = 1 - V.starProjection := Submodule.starProjection_orthogonal V
  have ha : Keeps A V := keeps_spanF (V := U) (fun i => h.ka _) _
  have hb : Keeps B V := keeps_spanF (V := U) (fun i => h.kb _) _
  have he : Q * A = A * Q := by
    rw [hq,sub_mul,mul_sub,one_mul,mul_one,proj_comm ha (by rw [h.starEq]; exact hb)]
  have he' : Q * B = B * Q := by
    rw [hq,sub_mul,mul_sub,one_mul,mul_one,
      proj_comm hb (by rw [h.swap.starEq]; exact ha)]
  have hn : ‖Q‖ ≤ 1 := Vᗮ.starProjection_norm_le
  have hl : ‖(A-1)*Q‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hr.le
    intro x
    exact (hs (Q x) (Vᗮ.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (by simpa using Q.le_of_opNorm_le hn x) hr.le)
  have hq' : ‖Q*(B-1)‖ ≤ r := by
    have hh := (norm_star ((A-1)*Q)).trans_le hl
    rwa [star_mul,(isSelfAdjoint_starProjection Vᗮ).star_eq,star_sub,h.starEq,star_one] at hh
  refine ⟨V,hv,?_,?_⟩
  · rw [← hq]
    exact ⟨hn,Vᗮ.isIdempotentElem_starProjection,he,he',hl,hq'⟩
  · intro x hx hn he
    have hz : Z x = 0 := by
      change Complex.I • (A-B) x = 0
      rw [he,smul_zero]
    have hu : x ∈ Vᗮ := by
      apply (ortho_sup (V := fun i : s => U i)).mpr
      intro i y hy
      have he' : Z y = i.val.val • y := eig_iff.mp hy
      have hh : ⟪Z y,x⟫_ℂ = ⟪y,Z x⟫_ℂ := h.sa y x
      rw [hz,inner_zero_right,he',inner_smul_left] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by simpa using i.val.property)
    exact hn ((inner_self_eq_zero (𝕜 := ℂ)).mp (hu _ hx))

def delta (A B T : Op E) := A*T*B-T

omit [CompleteSpace E] in
theorem delta_id (A B T : Op E) :
    delta A B T = (A-1)*T*B + T*(B-1) := by unfold delta; noncomm_ring

theorem Near.delta_le (h : Near A B) (T : Op E) :
    ‖delta A B T‖ ≤ (1/8) * ‖T‖ := by
  rw [delta_id]
  refine (norm_add_le _ _).trans ((add_le_add (prod_bound
    (prod_bound h.small (le_refl ‖T‖)) h.normB_le) (prod_bound (le_refl ‖T‖) h.swap.small)).trans_eq ?_)
  ring

theorem Tail.estimate {r : ℝ} (h : Tail A B Q r) (ha : Near A B) (T : Op E) :
    ‖Q * delta A B T * Q‖ ≤ (2*r) * ‖Q*T*Q‖ := by
  let Y := Q*T*Q
  have hh : Q * delta A B T * Q = delta A B Y := by
    unfold Y delta
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc,h.a,mul_assoc _ B Q,← h.b]
    simp only [mul_assoc]
  have hy : Q*Y = Y := by unfold Y; simp only [← mul_assoc,h.e]
  have hy' : Y*Q = Y := by unfold Y; rw [mul_assoc,h.e]
  rw [hh,delta_id,show (A-1)*Y = (A-1)*Q*Y by rw [mul_assoc,hy],
    show Y*(B-1) = Y*(Q*(B-1)) by rw [← mul_assoc,hy']]
  refine (norm_add_le _ _).trans ((add_le_add (prod_bound (prod_bound h.l
    (le_refl ‖Y‖)) ha.normB_le) (prod_bound (le_refl ‖Y‖) h.k)).trans_eq ?_)
  change r * ‖Y‖ * 1 + ‖Y‖*r = 2*r*‖Y‖
  ring
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

theorem pickTail {t z y : ℕ → ℝ} {r L ε : ℝ}
    (hr : 0 < r) (hL : 0 < L) (he : 0 < ε)
    (ht : ∀ n, 0 < t n) (htz : Tendsto t atTop (𝓝 0))
    (hy : ∀ n, 0 < y n) (hy' : ∀ n, y n ≤ L * t n)
    (hyl : ∀ n, 2*r * y n ≤ y (n+1))
    (hz : ∀ n, z (n+1) ≤ r/2 * z n + (t n)^2)
    (N : ℕ) : ∃ n ≥ N, z n < ε * t n := by
  by_contra! h
  obtain ⟨n,hx⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (htz.eventually (ge_mem_nhds
      (show (0:ℝ) < r/2*ε by positivity))))
  have hb (i : ℕ) (hi : n ≤ i) : ε * t i ≤ z i := h i (hx i hi).1
  have hz' (i : ℕ) (hi : n ≤ i) : z (i+1) ≤ r * z i := by
    have hh := mul_le_mul_of_nonneg_right (hx i hi).2 (ht i).le
    linarith [hz i,mul_le_mul_of_nonneg_left (hb i hi) (by positivity : 0 ≤ r/2)]
  have hu (j : ℕ) : z (n+j) ≤ r^j * z n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      exact (hz' _ (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_left ih hr.le)
  have hl (j : ℕ) : (2*r)^j * y n ≤ y (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hyl _)
  have hu' (j : ℕ) : 2^j * (ε * y n) ≤ L * z n := by
    have hi := (hl j).trans (hy' _)
    have hh := (hb (n+j) (Nat.le_add_right _ _)).trans (hu j)
    rw [mul_pow] at hi
    apply le_of_mul_le_mul_left _ (pow_pos hr j)
    linarith [mul_le_mul_of_nonneg_left hi he.le, mul_le_mul_of_nonneg_left hh hL.le]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L * z n / (ε*y n)) (by norm_num : (1:ℝ)<2)
  exact (not_lt_of_ge (hu' j)) ((div_lt_iff₀ (mul_pos he (hy n))).mp hj)

theorem chooseTail {t z y : ℕ → ℝ} {r L : ℝ}
    (hr : 0 < r) (hL : 0 < L)
    (ht : ∀ n, 0 < t n) (htz : Tendsto t atTop (𝓝 0))
    (hy : ∀ n, 0 < y n) (hy' : ∀ n, y n ≤ L * t n)
    (hyl : ∀ n, 2*r * y n ≤ y (n+1))
    (hz : ∀ n, z (n+1) ≤ r/2 * z n + (t n)^2)
    (hz' : ∀ n, 0 ≤ z n) :
    ∃ u : Ultrafilter ℕ, Tendsto t u (𝓝 0) ∧ Tendsto (fun i => (t i)⁻¹ * z i) u (𝓝 0) := by
  choose f hf hf' using fun n => pickTail hr hL (step_pos one_pos n) ht htz hy hy' hyl hz n
  have hfz : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hz0 : Tendsto (fun i => (t (f i))⁻¹ * z (f i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => mul_nonneg (inv_nonneg.mpr (ht _).le) (hz' _)) ?_ (step_lim 1)
    intro n
    rw [← div_eq_inv_mul,div_le_iff₀ (ht _)]
    exact (hf' n).le
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨u.map f,?_,?_⟩
  · rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact (htz.comp hfz).mono_left hu
  · rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact hz0.mono_left hu
end Thin
end

/- ## Iterated commutators and normalization -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

def nextG (a b : Γ) := b⁻¹*a*b*a⁻¹
def it (a b : Γ) (n : ℕ) := (nextG a)^[n] b

theorem it_succ (a b : Γ) (n : ℕ) : it a b (n+1) = nextG a (it a b n) :=
  Function.iterate_succ_apply' _ _ _

variable {ρ : Γ →* Op E} {a b : Γ} {Q : Op E}

omit [CompleteSpace E] in
theorem nearInv (ρ : Γ →* Op E) (b : Γ) (hb : ‖ρ b-1‖ ≤ 1/16) :
    ‖ρ b⁻¹‖ ≤ 2 ∧ ‖ρ b⁻¹-1‖ ≤ 2*‖ρ b-1‖ := by
  have h1 : ‖(1 : Op E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_apply_eq_self,one_mul])
  have hh : ‖ρ b⁻¹-1‖ ≤ ‖ρ b⁻¹‖*‖ρ b-1‖ := by
    simpa only [mul_sub,invL,mul_one,norm_sub_rev (1 : Op E)] using norm_mul_le (ρ b⁻¹) (ρ b-1)
  have hi : ‖ρ b⁻¹‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add (ρ b⁻¹) 1,mul_le_mul_of_nonneg_left hb (norm_nonneg (ρ b⁻¹))]
  exact ⟨hi,hh.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))⟩

omit [CompleteSpace E] in
theorem next_eq (ρ : Γ →* Op E) (a b : Γ) :
    ρ (nextG a b)-1 = ρ b⁻¹ * delta (ρ a) (ρ a⁻¹) (ρ b-1) := by
  unfold nextG delta
  rw [mul_sub (ρ a),mul_one,sub_mul,invR]
  simp only [map_mul]
  calc
    _ = ρ b⁻¹ * (ρ a * ρ b * ρ a⁻¹) - ρ b⁻¹ * ρ b := by rw [invL]; simp only [mul_assoc]
    _ = _ := by noncomm_ring

theorem next_norm (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16) :
    ‖ρ (nextG a b)-1‖ ≤ 1/4 * ‖ρ b-1‖ := by
  rw [next_eq]
  exact (prod_bound (nearInv ρ b hb).1 (ha.delta_le _)).trans_eq (by ring)

theorem next_err (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16) :
    ‖ρ (nextG a b)-1-delta (ρ a) (ρ a⁻¹) (ρ b-1)‖ ≤ ‖ρ b-1‖^2 := by
  rw [next_eq,← sub_one_mul]
  apply (prod_bound (nearInv ρ b hb).2 (ha.delta_le _)).trans
  nlinarith [sq_nonneg ‖ρ b-1‖]

theorem next_tail (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16)
    {r : ℝ} (hq : Tail (ρ a) (ρ a⁻¹) Q (r/4)) :
    ‖Q*(ρ (nextG a b)-1)*Q‖ ≤ r/2 * ‖Q*(ρ b-1)*Q‖ + ‖ρ b-1‖^2 := by
  let L := delta (ρ a) (ρ a⁻¹) (ρ b-1)
  have he := prod_bound (prod_bound hq.n (next_err ha hb)) hq.n
  rw [mul_sub,sub_mul,one_mul,mul_one] at he
  have hl := hq.estimate ha (ρ b-1)
  linarith [norm_le_norm_sub_add (Q*(ρ (nextG a b)-1)*Q) (Q*L*Q)]

theorem it_small (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16) (n : ℕ) :
    ‖ρ (it a b n)-1‖ ≤ 1/16 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [it_succ]; linarith [next_norm ha ih]

theorem it_lim (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16) :
    Tendsto (fun n => ‖ρ (it a b n)-1‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => (1/4 : ℝ)^n * (1/16)) atTop (𝓝 0) by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).mul_const (1/16 : ℝ))
  intro n
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hb
  | succ n ih =>
    rw [it_succ,pow_succ']
    linarith [next_norm ha (it_small ha hb n)]

omit [CompleteSpace E] in
theorem next_col {c : ℂ} {x : E} (hx : x ∈ eig (ρ a) c) (b : Γ) :
    c • shift (ρ a) c (ρ (nextG a b) x) =
      shift (ρ a) c (ρ b⁻¹ (shift (ρ a) c (ρ b x))) := by
  have he := eig_iff.mp hx
  have hh : c • ρ (nextG a b) x = ρ b⁻¹ (shift (ρ a) c (ρ b x)) + c • x := by
    rw [← map_smul,← he,← mul_apply_eq_comp (ρ (nextG a b)),← map_mul,
      show nextG a b * a = b⁻¹*a*b by unfold nextG; rw [mul_assoc _ a⁻¹,inv_mul_cancel,mul_one],
      map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,shift_at,map_sub,map_smul,undo,he,
      sub_add_cancel]
  rw [← map_smul,hh,map_add,map_smul,(shift_zero _ _ _).mpr hx,smul_zero,add_zero]
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {a b : Γ}

theorem norm_motion (hg : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E))
    {v : ℕ → Γ} {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (hp : ∀ n, 0 < ‖ρ (v n) - 1‖) (u : Ultrafilter ℕ)
    (ht : Tendsto (fun i => ‖ρ (v i)-1‖) u (𝓝 0))
    (hz : Tendsto (fun i => ‖ρ (v i)-1‖⁻¹ *
      ‖(1-V.starProjection)*(ρ (v i)-1)*(1-V.starProjection)‖) u (𝓝 0))
    (a : Γ) (hi : ∀ x ∈ V, x ≠ (0 : E) → (ρ a - ρ a⁻¹) x ≠ 0) : Motion ρ := by
  let Z (i : ℕ) := ‖ρ (v i)-1‖⁻¹ • (ρ (v i)-1)
  have he (i : ℕ) : ρ (v i) - 1 = ‖ρ (v i)-1‖ • Z i := (smul_inv_smul₀ (hp i).ne' _).symm
  have hw (i : ℕ) : ‖Z i‖ = 1 := by
    unfold Z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (hp i).ne']
  refine recover u hg hm hk hp ht he hw ?_ a hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he' (i : ℕ) : ‖(1-V.starProjection)*Z i*(1-V.starProjection)‖ =
      ‖ρ (v i)-1‖⁻¹ * ‖(1-V.starProjection)*(ρ (v i)-1)*(1-V.starProjection)‖ := by
    unfold Z
    rw [mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_of_nonneg (by positivity)]
  simp_rw [he']
  exact hz

theorem near_motion (hg : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g - 1 : Op E))
    (ha : Near (ρ a) (ρ a⁻¹)) (hb : ‖ρ b-1‖ ≤ 1/16)
    (hn : ρ a * ρ b ≠ ρ b * ρ a) : Motion ρ := by
  obtain ⟨c,x,hc,hx,hne⟩ := column ρ hg a b ha hn
  have hnx : x ≠ 0 := by rintro rfl; exact hne (by rw [map_zero]; exact Submodule.zero_mem _)
  have hc' : ‖c‖ = 1 := by
    have h := ha.norm x
    rw [eig_iff.mp hx,norm_smul] at h
    exact mul_right_cancel₀ (norm_pos_iff.mpr hnx).ne' (h.trans (one_mul _).symm)
  obtain ⟨d,hd,hd'⟩ := ha.gap hc' hc
  let r := d/4
  have hr : 0 < r := by unfold r; positivity
  let v := it a b
  let t (i : ℕ) := ‖ρ (v i)-1‖
  let T := shift (ρ a) c
  let y (i : ℕ) := ‖T (ρ (v i) x)‖
  have hy0 : 0 < y 0 := norm_pos_iff.mpr (mt (shift_zero _ _ _).mp hne)
  have hy (i : ℕ) : 2*r*y i ≤ y (i+1) := by
    have hi := it_small ha hb i
    have h1 : ‖ρ ((v i)⁻¹) - 1‖ ≤ 1/2 := (nearInv ρ _ hi).2.trans (by linarith)
    have hh := shift_lower ha hc hd hd' (ha.orth hc' (ρ (v i) x)) h1
    rw [← next_col hx (v i),norm_smul,hc',one_mul] at hh
    rw [show 2*r = d/2 by unfold r; ring]
    unfold y v
    rw [it_succ]
    exact hh
  have hyp (i : ℕ) : 0 < y i := by
    induction i with
    | zero => exact hy0
    | succ i ih => exact lt_of_lt_of_le (by positivity) (hy i)
  let L := ‖T‖ * ‖x‖ + 1
  have hl : 0 < L := by unfold L; positivity
  have hy' (i : ℕ) : y i ≤ L * t i := by
    have he : T ((ρ (v i)-1 : Op E) x) = T (ρ (v i) x) := by
      rw [_root_.sub_apply,one_apply_eq_self,map_sub,show T x = 0 from (shift_zero _ _ _).mpr hx,
        sub_zero]
    change ‖T (ρ (v i) x)‖ ≤ _
    rw [← he]
    refine (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((ρ (v i)-1 : Op E).le_opNorm x) (norm_nonneg T)).trans ?_)
    unfold L t
    linarith [norm_nonneg (ρ (v i)-1)]
  have hp (i : ℕ) : 0 < t i := pos_of_mul_pos_right ((hyp i).trans_le (hy' i)) hl.le
  obtain ⟨V,hV,hq,hi⟩ := ha.tail (show 0 < r/4 by positivity)
  let Q := (1 : Op E) - V.starProjection
  let z (i : ℕ) := ‖Q*(ρ (v i)-1)*Q‖
  have hz (i : ℕ) : z (i+1) ≤ r/2*z i + (t i)^2 :=
    by unfold z v; rw [it_succ]; exact next_tail ha (it_small ha hb i) hq
  obtain ⟨u,ht,hz'⟩ := chooseTail hr hl hp (it_lim ha hb) hyp hy' hy hz (fun _ => norm_nonneg _)
  exact norm_motion hg hm hk hp u ht hz' a hi
end Thin
end

/- ## Undoing the cyclic change of metric -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {A B : Op E} {a b : Γ}
section
omit [CompleteSpace E]

def back (S : (Op E)ˣ) (T : Op E) := (↑S⁻¹ : Op E) * T * S.val

theorem back_twist (ρ : Γ →* Op E) (S : (Op E)ˣ) (g : Γ) :
    back S (twist ρ S g) = ρ g := by
  rw [back,twist_def,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,
    mul_assoc,Units.inv_mul,mul_one]

theorem backEquiv (S : (Op E)ˣ) (A : Op E) : back S A = 1 ↔ A = 1 := by
  constructor
  · intro h
    have he := congrArg (fun T => S.val * T * (↑S⁻¹ : Op E)) h
    change S.val * ((↑S⁻¹ : Op E)*A*S.val) * (↑S⁻¹ : Op E) = S.val*1*(↑S⁻¹ : Op E) at he
    rwa [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one,
      mul_one,Units.mul_inv] at he
  · rintro rfl
    rw [back,mul_one,Units.inv_mul]

theorem backMul (S : (Op E)ˣ) (A B : Op E) (h : A*B = 1) :
    back S A * back S B = 1 := by
  simp only [back,mul_assoc]
  rw [← mul_assoc S.val (↑S⁻¹ : Op E),Units.mul_inv,one_mul,← mul_assoc A B,h,one_mul,
    Units.inv_mul]

theorem Motion.back {S : (Op E)ˣ} (h : Motion (twist ρ S)) : Motion ρ := by
  obtain ⟨X,Y,hp,hxy,hyx,hn,hf⟩ := h
  obtain ⟨u,hu,hv⟩ := hp.limit
  have he {f : Γ → Γ} {Z : Op E} (ht : Tendsto (fun g => ofCLM (twist ρ S (f g))) u
      (𝓝 (ofCLM Z))) :
      Tendsto (fun g => ofCLM (ρ (f g))) u (𝓝 (ofCLM (Thin.back S Z))) := by
    have hh : Tendsto (fun g => ofCLM (Thin.back S (twist ρ S (f g)))) u
        (𝓝 (ofCLM (Thin.back S Z))) :=
      (ht.const_mul (ofCLM (↑S⁻¹ : Op E))).mul_const (ofCLM S.val)
    simpa only [back_twist] using hh
  refine ⟨Thin.back S X,Thin.back S Y,paired_closed (paired ρ) (he (f := id) hu)
    (he (f := fun g => g⁻¹) hv),backMul S X Y hxy,backMul S Y X hyx,
    mt (backEquiv _ _).mp hn,?_⟩
  rw [show Thin.back S X-1 = (↑S⁻¹ : Op E)*(X-1)*S.val by
    rw [Thin.back,mul_sub,sub_mul,mul_one,Units.inv_mul]]
  exact (hf.lmul _).mul _

end

theorem smallMotion (hg : ∀ g, ‖ρ g‖ ≤ M) (hm : 1 ≤ M)
    (hk : ∀ g, IsCompactOperator (ρ g-1 : Op E))
    (ha : ‖ρ a-1‖ ≤ 1/(16*M^2)) (hb : ‖ρ b-1‖ ≤ 1/(16*M^2))
    (hn : ρ a * ρ b ≠ ρ b * ρ a) : Motion ρ := by
  have hM := zero_lt_one.trans_le hm
  obtain ⟨B,hB,he⟩ := metric ρ hM hg a
  obtain ⟨S,hs,hu,hv⟩ := hB.factor hM
  have hh : star (ρ a)*B.toCLM*ρ a = B.toCLM := congrArg toCLM he
  let σ := twist ρ S
  have hi : star (σ a) * σ a = 1 := by
    unfold σ
    rw [twist_def,star_mul,star_mul]
    calc
      _ = star (↑S⁻¹ : Op E) * (star (ρ a)*(star S.val*S.val)*ρ a) * (↑S⁻¹ : Op E) := by
        simp only [mul_assoc]
      _ = _ := by
        rw [hs,hh,← hs,← mul_assoc,← star_mul,Units.mul_inv,star_one,one_mul,Units.mul_inv]
  have hstar : star (σ a) = σ a⁻¹ := by
    calc
      _ = star (σ a)*σ a*σ a⁻¹ := by rw [mul_assoc,invR,mul_one]
      _ = _ := by rw [hi,one_mul]
  have ht (g : Γ) (h : ‖ρ g-1‖ ≤ 1/(16*M^2)) : ‖σ g-1‖ ≤ 1/16 := by
    unfold σ
    rw [twist_sub]
    exact (prod_bound (prod_bound hu h) hv).trans_eq (by field_simp)
  have hko := twist_compact ρ S hk
  have hp : Near (σ a) (σ a⁻¹) :=
    ⟨invL σ _,invR σ _,hstar,ht _ ha,hko a,hko a⁻¹⟩
  have hne : σ a * σ b ≠ σ b * σ a := by
    intro hu
    rw [← map_mul,← map_mul] at hu
    have hh' := congrArg (back S) hu
    simp only [σ,back_twist] at hh'
    rw [map_mul,map_mul] at hh'
    exact hn hh'
  apply Motion.back (S := S)
  exact near_motion (fun g => (twist_bound ρ S hg g).trans (le_max_right 1 _))
    (le_max_left _ _) hko hp (ht _ hb) hne
end Thin
end

/- ## Common fixed forms for commuting and finite-rank actions -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {C : Set (Wo E)}

def conjOp (ρ : Γ →* Op E) (A : Op E) (g : Γ) := ρ g * A * ρ g⁻¹

theorem fixed_all_conj (hm : MinFam ρ C) (A : Op E)
    (hn : ∃ B ∈ C, ∀ g, act (conjOp ρ A g) B = B) :
    ∀ B ∈ C, ∀ g, act (conjOp ρ A g) B = B := by
  let D := ⋂ g, {B | act (conjOp ρ A g) B = B}
  have hD : IsClosed D := isClosed_iInter fun g => isClosed_eq (act_cont _) continuous_id
  have he (B : Wo E) : B ∈ D ↔ ∀ g, act (conjOp ρ A g) B = B := mem_iInter
  have hf : Family ρ (C ∩ D) := by
    obtain ⟨B,hB,h⟩ := hn
    refine ⟨⟨B,hB,(he _).mpr h⟩,hm.1.cp.inter_right hD,?_,?_⟩
    · intro X hX Y hY a b ha hb hab
      refine ⟨hm.1.cv hX.1 hY.1 ha hb hab,(he _).mpr fun g => ?_⟩
      rw [act_aff,(he _).mp hX.2 g,(he _).mp hY.2 g]
    · rintro k X ⟨hx,hy⟩
      refine ⟨hm.1.inv k X hx,(he _).mpr fun g => ?_⟩
      have hmul : ρ k * conjOp ρ A g = conjOp ρ A (k*g) * ρ k := by
        simp only [conjOp,map_mul,mul_inv_rev,mul_assoc,invL,mul_one]
      rw [← act_mul,hmul,act_mul,(he _).mp hy _]
  exact fun B hB => (he B).mp (hm.2 hf inter_subset_left hB).2

theorem commuting_fixed {f : ι → Op E} (hc : ∀ i j, f i * f j = f j * f i)
    (hs : C.Nonempty) (hp : IsCompact C) (hv : Convex ℝ C)
    (ha : ∀ i, ∀ B ∈ C, act (f i) B ∈ C) :
    ∃ B ∈ C, ∀ i, act (f i) B = B := by
  classical
  let K (i : ι) := {B | act (f i) B = B}
  have ck (i : ι) : IsClosed (K i) := isClosed_eq (act_cont _) continuous_id
  obtain ⟨B,hB,he⟩ := hp.inter_iInter_nonempty K ck (by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hs
    | @insert i s _ ih =>
      let D := C ∩ ⋂ j ∈ s, K j
      have hd : IsCompact D := hp.inter_right (isClosed_biInter fun j _ => ck j)
      have mem (X : Wo E) : X ∈ D ↔ X ∈ C ∧ ∀ j ∈ s, act (f j) X = X := by
        simp only [D,K,mem_inter_iff,mem_iInter,mem_ofPred_eq]
      have cv : Convex ℝ D := by
        intro X hX Y hY a b h1 h2 h3
        refine (mem _).mpr ⟨hv hX.1 hY.1 h1 h2 h3,fun j hj => ?_⟩
        rw [act_aff,((mem X).mp hX).2 j hj,((mem Y).mp hY).2 j hj]
      have st : ∀ X ∈ D, act (f i) X ∈ D := by
        intro X hX
        refine (mem _).mpr ⟨ha i X hX.1,fun j hj => ?_⟩
        rw [← act_mul,hc,act_mul,((mem X).mp hX).2 j hj]
      obtain ⟨X,hX,he⟩ := cyclic (f i) ih hd cv st
      refine ⟨X,hX.1,mem_iInter₂.mpr fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · exact ((mem X).mp hX).2 j hj)
  exact ⟨B,hB,fun i => (mem_iInter.mp he i : B ∈ K i)⟩

def Attached (ρ : Γ →* Op E) (W : (Op E)ˣ) := Paired ρ W.val (↑W⁻¹)

def MovesIn (V : Submodule ℂ E) (W : (Op E)ˣ) :=
  ∀ x, W.val x - x ∈ V

section
omit [CompleteSpace E]
variable {V : Submodule ℂ E} {W U : (Op E)ˣ}

theorem MovesIn.mul (hw : MovesIn V W) (hu : MovesIn V U) : MovesIn V (W*U) := by
  intro x
  change W.val (U.val x) - x ∈ V
  exact (sub_add_sub_cancel _ _ _ : W.val (U.val x) - U.val x + (U.val x - x) =
    W.val (U.val x) - x) ▸ V.add_mem (hw _) (hu _)

theorem MovesIn.inv (hw : MovesIn V W) : MovesIn V W⁻¹ := by
  intro x
  have hh := V.neg_mem (hw ((↑W⁻¹ : Op E) x))
  rwa [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self,neg_sub] at hh

theorem attached_words {S : Set (Op E)ˣ} (hs : ∀ T ∈ S, Attached ρ T ∧ MovesIn V T)
    (hw : W ∈ Subgroup.closure S) : Attached ρ W ∧ MovesIn V W := by
  induction hw using Subgroup.closure_induction with
  | mem T hT => exact hs _ hT
  | one => exact ⟨pairOne ρ,fun x => by change x-x ∈ V; rw [sub_self]; exact V.zero_mem⟩
  | mul T U _ _ ht hu =>
    have hp : Attached ρ (T*U) := by
      unfold Attached
      rw [mul_inv_rev]
      exact Paired.mul ht.1 hu.1
    exact ⟨hp,ht.2.mul hu.2⟩
  | inv T _ ht =>
    refine ⟨?_,ht.2.inv⟩
    unfold Attached
    rw [inv_inv]
    exact Paired.swap ht.1
end

theorem fixed_finite {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (h : Residual ρ C M) {S : Set (Op E)ˣ} (hs : ∀ T ∈ S, Attached ρ T ∧ MovesIn V T) :
    ∃ B ∈ C, ∀ T ∈ S, act T.val B = B := by
  let H := Subgroup.closure S
  let σ : H →* Op E := { toFun := fun g => g.val.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hw (g : H) := attached_words hs g.property
  have hp (g : H) : Paired ρ (σ g) (σ g⁻¹) := (hw g).1
  have hb (g : H) := (hp g).bound h.bd
  have hf : Family σ C := ⟨h.mn.1.ne,h.mn.1.cp,h.mn.1.cv,fun g => (hp g).acts h.bd
    (invL σ g) h.mn.1⟩
  obtain ⟨D,hsd,hm⟩ := minimal_exists hf
  obtain ⟨B,hB⟩ := hm.1.ne
  obtain ⟨L,hL⟩ := h.lim
  have ho (x : E) : SmallOrbit σ x := by
    let K := Metric.closedBall (0 : V) (M*‖x‖+‖x‖)
    refine ⟨(fun z : V => (z : E)+x) '' K,
      (isCompact_closedBall _ _).image (continuous_subtype_val.add continuous_const),fun g => ?_⟩
    refine ⟨⟨σ g x - x,(hw g).2 x⟩,?_,sub_add_cancel _ _⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add_left ((σ g).le_of_opNorm_le (hb g) _) _)
  refine ⟨B,hsd hB,fun T hT => ?_⟩
  let g : H := ⟨T,Subgroup.subset_closure hT⟩
  apply ContinuousLinearMapWOT.ext
  intro x
  exact hm.agree (zero_lt_one.trans_le h.one) hb (fun X hx => hL X (hsd hx))
    (ho x) (hm.1.inv g B hB) hB
end Thin
end

/- ## Conjugates of a motion in the paired closure -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}

variable {ρ : Γ →* Op E} {C : Set (Wo E)} {A B : Op E}

omit [CompleteSpace E] in
theorem conj_mul (ρ : Γ →* Op E) (A B : Op E) (g : Γ) :
    conjOp ρ A g * conjOp ρ B g = conjOp ρ (A*B) g := by
  simp only [conjOp,mul_assoc]
  rw [← mul_assoc (ρ g⁻¹) (ρ g),invL,one_mul]

omit [CompleteSpace E] in
theorem conj1 (ρ : Γ →* Op E) (g : Γ) : conjOp ρ 1 g = 1 := by
  rw [conjOp,mul_one,invR]

omit [CompleteSpace E] in
theorem unit_conj {ρ : Γ →* Op E} (g : Γ) (ha : Paired ρ A B) (hab : A*B = 1)
    (hba : B*A = 1) (hf : FR (A-1)) :
    ∃ W : (Op E)ˣ, W.val = conjOp ρ A g ∧ Attached ρ W ∧ FR (W.val - 1) := by
  refine ⟨⟨conjOp ρ A g,conjOp ρ B g,by rw [conj_mul,hab,conj1],
    by rw [conj_mul,hba,conj1]⟩,rfl,?_,?_⟩
  · have hp := ((paired ρ g).mul ha).mul (paired ρ g).swap
    rw [← mul_assoc (ρ g) B] at hp
    exact hp
  · change FR (ρ g * A * ρ g⁻¹ - 1)
    rw [show ρ g * A * ρ g⁻¹ - 1 = ρ g * (A-1) * ρ g⁻¹ by
      rw [mul_sub,sub_mul,mul_one,invR]]
    exact (hf.lmul _).mul _

theorem fixed_motion (h : Residual ρ C M)
    (ha : Paired ρ A B) (hab : A*B = 1) (hba : B*A = 1) (hf : FR (A-1)) :
    ∀ X ∈ C, ∀ g, act (conjOp ρ A g) X = X := by
  choose W hw hp hk using fun g => unit_conj (ρ := ρ) g ha hab hba hf
  choose V hv hi using fun g => show ∃ V : Submodule ℂ E,
    FiniteDimensional ℂ V ∧ ∀ x, (W g).val x - x ∈ V from hk g
  apply fixed_all_conj h.mn
  obtain ⟨X,hX,he⟩ := h.mn.1.cp.inter_iInter_nonempty
    (fun g => {X | act (conjOp ρ A g) X = X}) (fun _ => isClosed_eq (act_cont _) continuous_id) (by
      intro s
      have := spanF_fd hv s
      have hs : ∀ T ∈ W '' (s : Set Γ), Attached ρ T ∧ MovesIn (spanF V s) T := by
        rintro _ ⟨g,hg,rfl⟩
        exact ⟨hp g,fun x => le_iSup (fun i : s => V i.val) ⟨g,hg⟩ (hi g x)⟩
      obtain ⟨Y,hY,hf'⟩ := fixed_finite h hs
      refine ⟨Y,hY,mem_iInter₂.mpr fun g hg => ?_⟩
      have hgy := hf' (W g) ⟨g,hg,rfl⟩
      rw [hw] at hgy
      exact hgy)
  exact ⟨X,hX,fun g => (mem_iInter.mp he g : act (conjOp ρ A g) X = X)⟩

def AbelianConj (ρ : Γ →* Op E) (b : Γ) :=
  ∀ g k, ρ (g*b*g⁻¹) * ρ (k*b*k⁻¹) = ρ (k*b*k⁻¹) * ρ (g*b*g⁻¹)

theorem fixed_commuting (h : Residual ρ C M) {b : Γ} (ha : AbelianConj ρ b) :
    ∀ X ∈ C, ∀ g, act (conjOp ρ (ρ b) g) X = X := by
  apply fixed_all_conj h.mn
  have he (g : Γ) : conjOp ρ (ρ b) g = ρ (g*b*g⁻¹) := by rw [map_mul,map_mul,conjOp]
  simp_rw [he]
  exact commuting_fixed ha h.mn.1.ne h.mn.1.cp h.mn.1.cv (fun _ => h.mn.1.inv _)
end Thin
end

/- ## Small commutators, spectral subspaces and the contradiction to escape -/

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}


variable {ρ : Γ →* Op E} {C : Set (Wo E)}

def crossing (s k : Γ) := s*k*(k*s)⁻¹

theorem crossing_limit (h : Residual ρ C M) (u : Ultrafilter Γ)
    (hu : Tendsto (fun g => ofCLM (ρ g)) u (𝓝 0))
    (hv : Tendsto (fun g => ofCLM (ρ g⁻¹)) u (𝓝 0)) (s b : Γ) :
    Tendsto (fun g => ρ (crossing s (g*b*g⁻¹)) - 1) u (𝓝 0) := by
  have hl := zero_mulL (sandwich u (h.ko s) (h.ko b) (Eventually.of_forall h.bd) hu)
    (fun g => h.bd g⁻¹)
  have hr := zero_mulR (sandwich u (h.ko b) (h.ko s)
    (Eventually.of_forall fun g => h.bd g⁻¹) hv) h.bd
  have he := hl.sub hr
  rw [sub_zero] at he
  apply (zero_mulL he (fun g => h.bd ((g*b*g⁻¹)*s)⁻¹)).congr
  intro g
  have hk : (ρ s-1)*ρ g*(ρ b-1)*ρ g⁻¹ - ρ g*((ρ b-1)*ρ g⁻¹*(ρ s-1)) =
      ρ (s*(g*b*g⁻¹)) - ρ ((g*b*g⁻¹)*s) := by
    rw [map_mul ρ s,map_mul ρ (g*b*g⁻¹) s]
    calc
      _ = (ρ s-1)*(ρ (g*b*g⁻¹)-1) - (ρ (g*b*g⁻¹)-1)*(ρ s-1) := by
        rw [diff_conj]
        simp only [mul_assoc]
      _ = _ := by noncomm_ring
  rw [hk,sub_mul,invR,crossing,map_mul ρ (s * (g*b*g⁻¹))]

omit [CompleteSpace E] in
theorem central_test {S : Set Γ} (ht : Submonoid.closure S = ⊤) (k : Γ)
    (hs : ∀ s ∈ S, ρ (crossing s k) = 1) : AbelianConj ρ k := by
  have hc (g : Γ) : ρ g * ρ k = ρ k * ρ g := by
    have hg : g ∈ Submonoid.closure S := by rw [ht]; trivial
    induction hg using Submonoid.closure_induction_left with
    | one => rw [map_one,mul_one,one_mul]
    | mul_left s hS y _ ih =>
      have he : ρ s * ρ k = ρ k * ρ s := by
        have hh := congrArg (fun X : Op E => X * ρ (k*s)) (hs s hS)
        rwa [crossing,← map_mul,mul_assoc,inv_mul_cancel,mul_one,one_mul,map_mul,map_mul] at hh
      rw [map_mul,mul_assoc,ih,← mul_assoc,he,mul_assoc]
  have eq (g : Γ) : ρ (g*k*g⁻¹) = ρ k := by
    rw [map_mul,map_mul,hc,mul_assoc,invR,mul_one]
  intro g j
  rw [eq,eq]

theorem tiny [Group.FG Γ] (h : Residual ρ C M) {b : Γ} (hb : ρ b ≠ 1)
    (hna : ∀ k, ρ k ≠ 1 → ¬AbelianConj ρ k) {ε : ℝ} (he : 0 < ε) :
    ∃ p, ρ p ≠ 1 ∧ ‖ρ p-1‖ ≤ ε := by
  obtain ⟨S,ht,hs⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  obtain ⟨u,hu,hv⟩ := h.zero.limit
  have hn : ∀ᶠ g in (u : Filter Γ), ∀ s ∈ S,
      ‖ρ (crossing s (g*b*g⁻¹))-1‖ ≤ ε := by
    apply (eventually_all_finite hs).mpr
    intro s _
    exact ((tendsto_zero_iff_norm_tendsto_zero.mp
      (crossing_limit h u hu hv s b)).eventually (gt_mem_nhds he)).mono fun _ hi => le_of_lt hi
  obtain ⟨g,hg⟩ := hn.exists
  have hne : ρ (g*b*g⁻¹) ≠ 1 := by
    intro heq
    have hh := congrArg (fun X : Op E => ρ g⁻¹ * X * ρ g) heq
    rw [map_mul,map_mul,← mul_assoc,← mul_assoc,invL,one_mul,mul_assoc,invL,mul_one,
      mul_one,invL] at hh
    exact hb hh
  by_contra! hp
  exact hna _ hne (central_test ht _ (fun s hs => by
    by_contra hh
    exact (hp _ hh).not_ge (hg s hs)))

theorem find_motion [Group.FG Γ] [Nontrivial E] (h : Residual ρ C M) :
    ∃ A B : Op E, A * B = 1 ∧ B * A = 1 ∧ A ≠ 1 ∧ IsCompactOperator (A-1 : Op E) ∧
      ∀ X ∈ C, ∀ g, act (conjOp ρ A g) X = X := by
  by_cases hh : ∃ b, ρ b ≠ 1 ∧ AbelianConj ρ b
  · obtain ⟨b,hb,hc⟩ := hh
    exact ⟨_,_,invR ρ b,invL ρ b,hb,h.ko b,fixed_commuting h hc⟩
  push Not at hh
  have hn : ∃ b, ρ b ≠ 1 := by
    by_contra! he
    obtain ⟨x,hx⟩ := exists_ne (0 : E)
    exact hx (h.sep x (fun g => by rw [he,star_one,one_apply_eq_self,one_apply_eq_self]))
  obtain ⟨b,hb⟩ := hn
  have hm := zero_lt_one.trans_le h.one
  obtain ⟨p,hp,hq⟩ := tiny h hb hh (ε := 1/(16*M^4)) (by positivity)
  have ht (g : Γ) : ‖ρ (g*p*g⁻¹)-1‖ ≤ 1/(16*M^2) := by
    rw [diff_conj]
    exact (prod_bound (prod_bound (h.bd g) hq) (h.bd g⁻¹)).trans_eq (by field_simp)
  have hc := hh p hp
  unfold AbelianConj at hc
  push Not at hc
  obtain ⟨g,k,hne⟩ := hc
  obtain ⟨A,B,ha,hab,hba,hn,hf⟩ := smallMotion h.bd h.one h.ko (ht g) (ht k) hne
  exact ⟨A,B,hab,hba,hn,hf.compact,fixed_motion h ha hab hba hf⟩
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}


variable {ρ : Γ →* Op E} {C : Set (Wo E)} {A B : Op E}

def defect (ρ : Γ →* Op E) (k : Γ) := star (ρ k) * ρ k - 1

theorem defect_star (ρ : Γ →* Op E) (k : Γ) : star (defect ρ k) = defect ρ k := by
  rw [defect,star_sub,star_mul,star_star,star_one]

theorem defect_compact (h : Residual ρ C M) (k : Γ) :
    IsCompactOperator (defect ρ k) := by
  have hc := compactStar ρ (zero_lt_one.trans_le h.one) h.bd h.ko k
  rw [show defect ρ k = (star (ρ k)-1) * ρ k + (ρ k-1) by
    rw [defect,sub_mul,one_mul]; abel]
  exact (hc.comp_clm (ρ k)).add (h.ko k)

theorem fixed_unit (h : Residual ρ C M) (hab : A*B = 1)
    (hf : ∀ X ∈ C, act A X = X) : star A = B := by
  have he : star A * 1 * A = 1 := congrArg toCLM (hf 1 h.id)
  rw [mul_one] at he
  calc
    _ = star A * A * B := by rw [mul_assoc,hab,mul_one]
    _ = _ := by rw [he,one_mul]

theorem fixed_defect (h : Residual ρ C M) (hab : A*B = 1)
    (hf : ∀ X ∈ C, act A X = X) (k : Γ) : defect ρ k * A = A * defect ρ k := by
  have he : star A * (star (ρ k) * 1 * ρ k) * A = star (ρ k) * 1 * ρ k :=
    congrArg toCLM (hf _ (h.mn.1.inv k _ h.id))
  rw [mul_one,fixed_unit h hab hf] at he
  rw [defect,sub_mul,mul_sub,one_mul,mul_one]
  congr 1
  calc
    _ = A * (B * (star (ρ k) * ρ k) * A) := by rw [← mul_assoc,← mul_assoc,hab,one_mul]
    _ = _ := by rw [he]

def squareDiff (A : Op E) := star (A-1) * (A-1)

theorem squareDiff_expand (ha : star A = B) (hba : B*A = 1) :
    squareDiff A = 1 - B - A + 1 := by
  rw [squareDiff,star_sub,star_one,ha,sub_mul,mul_sub,hba,mul_one,one_mul]
  abel

theorem orbit_comm (h : Residual ρ C M) (hab : A*B = 1) (hba : B*A = 1)
    (hf : ∀ X ∈ C, ∀ g, act (conjOp ρ A g) X = X) (g k : Γ) :
    defect ρ k * conjOp ρ (squareDiff A) g = conjOp ρ (squareDiff A) g * defect ρ k := by
  have ha := fixed_unit h hab (fun X hX => by simpa [conjOp] using hf X hX 1)
  have hu : conjOp ρ A g * conjOp ρ B g = 1 := by rw [conj_mul,hab,conj1]
  have hv := fixed_unit h hu fun X hX => hf X hX g
  have hx := fixed_defect h hu (fun X hX => hf X hX g) k
  have hy := congrArg star hx
  rw [star_mul,star_mul,hv,defect_star] at hy
  have he : conjOp ρ (squareDiff A) g = 1 - conjOp ρ B g - conjOp ρ A g + 1 := by
    rw [squareDiff_expand ha hba]
    simp only [conjOp,mul_add,mul_sub,add_mul,sub_mul,mul_one,invR]
  rw [he,mul_add,add_mul,mul_sub,sub_mul,mul_sub,sub_mul,hx,hy,one_mul,mul_one]

theorem eigen_squareDiff (hn : A ≠ 1) (hk : IsCompactOperator (A-1 : Op E)) :
    ∃ c : ℂ, c ≠ 0 ∧ FiniteDimensional ℂ (eig (squareDiff A) c) ∧
      ∃ x ∈ eig (squareDiff A) c, x ≠ (0 : E) := by
  have ht : IsCompactOperator (squareDiff A) := by
    unfold squareDiff
    exact hk.clm_comp (star (A-1) : Op E)
  have hs : (squareDiff A).IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star (squareDiff A) = squareDiff A
    rw [squareDiff,star_mul,star_star]
  have he : squareDiff A ≠ 0 := by
    intro h
    apply hn
    apply sub_eq_zero.mp
    apply ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp
    exact h
  rw [ne_eq,← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ht hs] at he
  push Not at he
  obtain ⟨c,hc,hne⟩ := he
  obtain ⟨x,hx,hx'⟩ := hc.exists_hasEigenvector
  exact ⟨c,hne,ContinuousLinearMap.finite_dimensional_eigenspace ht c hne,x,hx,hx'⟩
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}


variable {ρ : Γ →* Op E} {C : Set (Wo E)} {T : Op E} {c : ℂ}

def spectral (ρ : Γ →* Op E) (i : Γ × {μ : ℂ // μ ≠ 0}) :=
  eig (defect ρ i.1) i.2.val

theorem spectral_fd (h : Residual ρ C M) (i : Γ × {μ : ℂ // μ ≠ 0}) :
    FiniteDimensional ℂ (spectral ρ i) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (defect_compact h i.1) _ i.2.property

theorem spectral_total (h : Residual ρ C M) :
    ∀ x ∈ (⨆ i, spectral ρ i)ᗮ, x = 0 := by
  intro x hx
  apply h.sep
  intro k
  have hs : (defect ρ k).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (defect_star ρ k)
  have hh := spectral_zero (defect_compact h k) hs x (fun μ hμ =>
    ortho_sup.mp hx (k,⟨μ,hμ⟩))
  exact sub_eq_zero.mp hh

theorem approx_list (V : ι → Submodule ℂ E) (hz : ∀ x ∈ (⨆ i, V i)ᗮ, x = 0)
    {S : Set (Op E)} (hf : S.Finite) (hk : ∀ T ∈ S, IsCompactOperator T) :
    ∃ s : Finset ι, ∀ T ∈ S, ∀ x ∈ (spanF V s)ᗮ, ‖T x‖ ≤ (1/2 : ℝ) * ‖x‖ := by
  classical
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅,fun _ h => h.elim⟩
  | @insert A S _ _ ih =>
    obtain ⟨s,hs⟩ := ih fun B hB => hk B (mem_insert_of_mem _ hB)
    obtain ⟨t,ht⟩ := approx_fin V (hk A (mem_insert _ _))
      (fun x hx => by rw [hz x hx,map_zero]) (ε := 1/2) (by norm_num)
    refine ⟨s ∪ t,fun B hB x hx => ?_⟩
    rcases mem_insert_iff.mp hB with rfl|hB
    · exact ht x (Submodule.orthogonal_le (spanF_le Finset.subset_union_right) hx)
    · exact hs B hB x (Submodule.orthogonal_le (spanF_le Finset.subset_union_left) hx)

omit [CompleteSpace E] in
theorem eig_conj (ρ : Γ →* Op E) (g : Γ) (x : E) :
    x ∈ eig (conjOp ρ T g) c ↔ ρ g⁻¹ x ∈ eig T c := by
  rw [eig_iff,eig_iff,conjOp,mul_apply_eq_comp,mul_apply_eq_comp]
  constructor
  · intro hx
    have he := congrArg (ρ g⁻¹) hx
    rwa [undo,map_smul] at he
  · intro hx
    rw [hx,map_smul,← mul_apply_eq_comp,invR,one_apply_eq_self]

omit [CompleteSpace E] in
theorem eig_step (ρ : Γ →* Op E) (g s : Γ) {x : E} (hx : x ∈ eig (conjOp ρ T g) c) :
    ρ s x ∈ eig (conjOp ρ T (s*g)) c := by
  rw [eig_conj,mul_inv_rev,map_mul,mul_apply_eq_comp,undo]
  exact (eig_conj ρ g x).mp hx

omit [CompleteSpace E] in
theorem eig_conj_fd (ρ : Γ →* Op E) (g : Γ) [FiniteDimensional ℂ (eig T c)] :
    FiniteDimensional ℂ (eig (conjOp ρ T g) c) := by
  apply Submodule.finiteDimensional_of_le (S₂ := (eig T c).map (ρ g).toLinearMap)
  intro x hx
  refine ⟨_,(eig_conj ρ g x).mp hx,?_⟩
  change ρ g (ρ g⁻¹ x) = x
  rw [← mul_apply_eq_comp,invR,one_apply_eq_self]

def Hits (V L : Submodule ℂ E) := ∃ x ∈ V, x ∈ L ∧ x ≠ (0 : E)

omit [CompleteSpace E] in
theorem misses {V L : Submodule ℂ E} [V.HasOrthogonalProjection]
    (hp : Keeps V.starProjection L) (hn : ¬ Hits V L) : V ≤ Lᗮ := by
  intro x hx y hy
  have he : V.starProjection y = 0 := by
    by_contra hh
    exact hn ⟨_,V.starProjection_apply_mem y,hp y hy,hh⟩
  exact (V.mem_orthogonal' y).mp (V.starProjection_apply_eq_zero_iff.mp he) x hx
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}


variable {ρ : Γ →* Op E} {C : Set (Wo E)} {T : Op E} {c : ℂ}

omit [CompleteSpace E] in
theorem hits_step (ρ : Γ →* Op E) (s : Γ) {V W L : Submodule ℂ E}
    [W.HasOrthogonalProjection]
    (hp : Keeps W.starProjection L) (ht : ∀ x ∈ V, ρ s x ∈ W)
    (hb : ∀ y ∈ Lᗮ, ‖(ρ s⁻¹ - 1 : Op E) y‖ ≤ (1/2 : ℝ) * ‖y‖)
    (hh : Hits V L) : Hits W L := by
  obtain ⟨x,hx,hl,hn⟩ := hh
  by_contra hm
  have hy := misses hp hm (ht x hx)
  have he := hb _ hy
  rw [_root_.sub_apply,undo,one_apply_eq_self] at he
  have hq := norm_sub_sq (𝕜 := ℂ) x (ρ s x)
  rw [hy x hl,map_zero,mul_zero,sub_zero] at hq
  have hn' : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  nlinarith [sq_pos_of_pos hn',sq_nonneg ‖ρ s x‖]

omit [CompleteSpace E] in
theorem hits_one {V L : Submodule ℂ E} [V.HasOrthogonalProjection]
    (hp : Keeps V.starProjection L)
    (hb : ∀ y ∈ Lᗮ, ‖V.starProjection y‖ ≤ (1/2 : ℝ) * ‖y‖)
    (hne : ∃ x ∈ V, x ≠ (0 : E)) : Hits V L := by
  obtain ⟨x,hx,hn⟩ := hne
  by_contra hm
  have he := hb x (misses hp hm hx)
  rw [proj_self hx] at he
  linarith [norm_pos_iff.mpr hn]
end Thin
end

noncomputable section
open Filter Set Topology ContinuousLinearMapWOT
open scoped InnerProductSpace ComplexConjugate NNReal
namespace Thin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type} [Group Γ] {ι : Type} {M : ℝ}


variable {ρ : Γ →* Op E} {C : Set (Wo E)} {T : Op E} {c : ℂ}

/-- The projections onto translated eigenspaces preserve the chosen spectral sum. -/
theorem preserves (ρ : Γ →* Op E) {A : Op E} (hc : ∀ k, defect ρ k * A = A * defect ρ k)
    (c : ℂ) [(eig A c).HasOrthogonalProjection] (s : Finset (Γ × {μ : ℂ // μ ≠ 0})) :
    Keeps (eig A c).starProjection (spanF (spectral ρ) s) := by
  apply keeps_spanF
  intro i
  have hk : Keeps (defect ρ i.1) (eig A c) := keeps_eigen (hc i.1) c
  have hl : Keeps (star (defect ρ i.1)) (eig A c) := by rwa [defect_star]
  exact keeps_eigen (proj_comm hk hl) i.2.val

theorem translates [Group.FG Γ] (h : Residual ρ C M)
    (hc : ∀ g k, defect ρ k * conjOp ρ T g = conjOp ρ T g * defect ρ k)
    [FiniteDimensional ℂ (eig T c)] (hne : ∃ x ∈ eig T c, x ≠ (0 : E)) :
    ∃ L : Submodule ℂ E, FiniteDimensional ℂ L ∧ ∀ g, Hits (eig (conjOp ρ T g) c) L := by
  obtain ⟨S,ht,hs⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  let P := (eig T c).starProjection
  let f (s : Γ) := ρ s⁻¹ - 1
  let F := insert P (f '' S)
  have hf : F.Finite := (hs.image f).insert _
  have hk : ∀ A ∈ F, IsCompactOperator A := by
    intro A hA
    rcases mem_insert_iff.mp hA with rfl | ⟨s,_,rfl⟩
    · exact (fr_proj _).compact
    · exact h.ko _
  obtain ⟨t,hb⟩ := approx_list (spectral ρ) (spectral_total h) hf hk
  let L := spanF (spectral ρ) t
  refine ⟨L,spanF_fd (spectral_fd h) t,fun g => ?_⟩
  have hg : g ∈ Submonoid.closure S := by rw [ht]; trivial
  induction hg using Submonoid.closure_induction_left with
  | one =>
    have he : conjOp ρ T 1 = T := by simp [conjOp]
    rw [he]
    have hd := hc 1
    rw [he] at hd
    exact hits_one (preserves ρ hd c t) (hb P (mem_insert _ _)) hne
  | mul_left s hS k _ ih =>
    have := eig_conj_fd (T := T) (c := c) ρ (s*k)
    exact hits_step ρ s (preserves ρ (hc (s*k)) c t) (fun _ => eig_step ρ k s)
      (hb (f s) (mem_insert_of_mem _ ⟨s,hS,rfl⟩)) ih

theorem obstruction (h : Residual ρ C M)
    [FiniteDimensional ℂ (eig T c)] {L : Submodule ℂ E} [FiniteDimensional ℂ L]
    (hh : ∀ g, Hits (eig (conjOp ρ T g) c) L) : False := by
  obtain ⟨u,hu,_⟩ := h.zero.limit
  have he := sandwich u (fr_proj L).compact (fr_proj (eig T c)).compact
    (Eventually.of_forall h.bd) hu
  have hm := zero_lt_one.trans_le h.one
  obtain ⟨g,hg⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp he).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/M by positivity))).exists
  let A := L.starProjection * ρ g * (eig T c).starProjection
  have ha : ‖A‖ * M < 1 := (lt_div_iff₀ hm).mp hg
  obtain ⟨x,hx,hl,hn⟩ := hh g
  have hy := (eig_conj ρ g x).mp hx
  have hid : A (ρ g⁻¹ x) = x := by
    have hr : ρ g (ρ g⁻¹ x) = x := by rw [← mul_apply_eq_comp,invR,one_apply_eq_self]
    unfold A
    rw [mul_apply_eq_comp,proj_self hy,mul_apply_eq_comp,hr,proj_self hl]
  exact (lt_irrefl ‖x‖) (calc
    _ = ‖A (ρ g⁻¹ x)‖ := congrArg norm hid.symm
    _ ≤ ‖A‖ * ‖ρ g⁻¹ x‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (M * ‖x‖) := mul_le_mul_of_nonneg_left
      ((ρ g⁻¹).le_of_opNorm_le (h.bd _) x) (norm_nonneg _)
    _ = ‖A‖ * M * ‖x‖ := (mul_assoc _ _ _).symm
    _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hn)
    _ = _ := one_mul _)

theorem rigidity : FiniteRigidity := by
  intro G _ _ F _ _ _ σ D m h
  by_contra hn
  have : Nontrivial F := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨A,B,hab,hba,hne,hk,hf⟩ := find_motion h
  obtain ⟨c,_,hd,hx⟩ := eigen_squareDiff hne hk
  obtain ⟨L,hl,hh⟩ := translates h (orbit_comm h hab hba hf) hx
  exact obstruction h hh
end Thin
end

open OMA.S_mo_455066

theorem OMA.solution : type_of% @OMA.S_mo_455066.main := by
  intro G hC hk
  obtain ⟨c,h⟩ := hC
  let ρ : G →* Operator :=
    { toFun := fun g => (g.val : Operator)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Thin.similarity Thin.rigidity ρ (M := c) h hk
