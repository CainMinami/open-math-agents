import OMAStatements.S_mo_413266

-- Reduction mo-413266.R1 of A question related to the separable quotient problem
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_413266_R1

universe u

-- For a dual subspace J, its flipped map is evaluation on that subspace.
-- Thin a separable evaluation image to get closed range. The prefix normers
-- in OpenAI, Relative independence of the separable quotient problem,
-- section on the evaluation criterion, motivate this hypothesis.
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ F →
      TopologicalSpace.IsSeparable (Set.range J.toContinuousLinearMap.flip) →
      ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
        (_ : CompleteSpace G) (_ : TopologicalSpace.SeparableSpace G) (i : G →ₗᵢ[ℝ] F),
        ¬ FiniteDimensional ℝ G ∧ IsClosed (Set.range (J.comp i).toContinuousLinearMap.flip)

-- In the remaining nonseparable case seek an algebraic correction D.
-- Require D and the sum to be closed. Over D we exclude an uncountable array
-- with the indicated diagonal gap and functionals vanishing on the kernel.
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ FiniteDimensional ℝ X → ¬ TopologicalSpace.SeparableSpace X →
    (∃ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, Function.Injective T ∧ ¬ IsClosed (Set.range T)) →
    (∀ f : ℕ → X →L[ℝ] ℝ, (∀ i, ‖f i‖ ≤ 1) →
      ∃ (x : ℕ → X) (g : X →L[ℝ] ℝ), (∀ n, ‖x n‖ = 1) ∧
        (∀ (n : ℕ) i, ((n:ℝ) + 4) * ‖f i (x n)‖ < 1) ∧
        ¬ ∃ C : ℝ, ∀ n : ℕ, (n:ℝ) * ‖g (x n)‖ ≤ C) →
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ F → ¬ TopologicalSpace.IsSeparable (Set.range J.toContinuousLinearMap.flip)) →
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : CompleteSpace F) (_ : TopologicalSpace.SeparableSpace F) (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ F ∧
      let R := J.toContinuousLinearMap.flip
      ∃ D : Submodule ℝ (F →L[ℝ] ℝ), IsClosed (D : Set (F →L[ℝ] ℝ)) ∧
        IsClosed ((R.range ⊔ D : Submodule ℝ (F →L[ℝ] ℝ)) : Set (F →L[ℝ] ℝ)) ∧
        ∀ (ι : Type) (x : ι → X) (g : ι → X →L[ℝ] ℝ),
          (∀ i, R (x i) ∈ D ∧ ‖x i‖ ≤ 2 ∧ ‖g i‖ ≤ 1 ∧ R.ker ≤ (g i).ker ∧
            1/3 ≤ g i (x i)) →
          (∀ i j, i ≠ j → ‖g i (x j)‖ < 1/8) → Countable ι

open TopologicalSpace

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- Evaluate a countable bounded family of functionals simultaneously.
private lemma evaluate_seq {ι : Type} [Countable ι] [Nonempty ι]
    (f : ι → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∃ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤,
      (∀ x, ‖T x‖ ≤ ‖x‖) ∧ ∀ x i, ‖f i x‖ ≤ ‖T x‖ := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hb (x : X) (n : ℕ) : ‖f (e n) x‖ ≤ ‖x‖ := by
    simpa using (f (e n)).le_of_opNorm_le (hf (e n)) x
  let A : X →ₗ[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
    { toFun := fun x => ⟨fun n => f (e n) x, memℓp_infty_iff.mpr
        ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact hb x n⟩⟩
      map_add' := by intro x y; ext n; exact map_add (f (e n)) x y
      map_smul' := by intro r x; ext n; exact map_smul (f (e n)) r x }
  have hA (x : X) : ‖A x‖ ≤ ‖x‖ := lp.norm_le_of_forall_le (norm_nonneg x) (hb x)
  refine ⟨A.mkContinuous 1 (by simpa using hA), hA, ?_⟩
  intro x i
  obtain ⟨n, rfl⟩ := he i
  exact lp.norm_apply_le_norm (by simp) (A x) n

-- Add Hahn–Banach witnesses at a dense sequence of V. Continuity gives equality on V.
private lemma detect (V : Submodule ℝ X) [SeparableSpace V]
    (f : ℕ → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∃ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      (∀ v : V, ‖T v‖ = ‖v‖) ∧ ∀ x i, ‖f i x‖ ≤ ‖T x‖ := by
  let a := denseSeq V
  choose g hg he using fun n => exists_dual_vector'' ℝ (a n : X)
  obtain ⟨T, hT, h⟩ := evaluate_seq (Sum.elim f g)
    (by rintro (n | n); exact hf n; exact hg n)
  refine ⟨T, hT, ?_, fun x i => h x (.inl i)⟩
  intro v
  refine (denseRange_denseSeq V).induction_on v
    (isClosed_eq (T.continuous.comp continuous_subtype_val).norm continuous_norm) ?_
  intro n
  refine le_antisymm (hT _) ?_
  have hp : ‖g n (a n)‖ ≤ ‖T (a n)‖ := h _ (.inr n)
  have eq : g n (a n) = ‖(a n : X)‖ := he n
  rw [eq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hp
  exact hp

private lemma probe_subspace (V : Submodule ℝ X) [SeparableSpace V] :
    ∃ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      ∀ v : V, ‖T v‖ = ‖v‖ := by
  obtain ⟨T,hT,he,-⟩ := detect V (fun _ => 0) (by simp)
  exact ⟨T,hT,he⟩

-- Select countably many distinct basis vectors. Their span needs no completeness.
private lemma large_slice (hX : ¬ FiniteDimensional ℝ X) :
    ∃ V : Submodule ℝ X, SeparableSpace V ∧ ¬ FiniteDimensional ℝ V := by
  let b := Module.Basis.ofVectorSpace ℝ X
  let I := ↥(Module.Basis.ofVectorSpaceIndex ℝ X)
  have : Infinite I := ⟨fun h => hX (by
    let : Finite I := h
    exact b.finiteDimensional_of_finite)⟩
  let e := Infinite.natEmbedding I
  let v : ℕ → X := b ∘ e
  have hv : LinearIndependent ℝ v := b.linearIndependent.comp e e.injective
  let V := Submodule.span ℝ (Set.range v)
  have hm (n : ℕ) : v n ∈ V := Submodule.subset_span (Set.mem_range_self n)
  have hV : IsSeparable (V : Set X) := (Set.countable_range v).isSeparable.span
  refine ⟨V, hV.separableSpace, ?_⟩
  intro hfin
  let w : ℕ → V := fun n => ⟨v n, hm n⟩
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp V.subtype (show
    LinearIndependent ℝ (V.subtype ∘ w) from hv)
  exact Module.Finite.not_linearIndependent_of_infinite w hw

-- Factoring out the kernel preserves the infinite dimensional slice.
private lemma reduce_probe (hX : ¬ FiniteDimensional ℝ X) :
    ∃ N : Submodule ℝ X, IsClosed (N : Set X) ∧ ¬ FiniteDimensional ℝ (X ⧸ N) ∧
      ∃ S : (X ⧸ N) →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, Function.Injective S := by
  obtain ⟨V, hV, hdim⟩ := large_slice hX
  obtain ⟨T, -, he⟩ := probe_subspace V
  let N := T.ker
  let S := N.liftQL T le_rfl
  have inj : Function.Injective S :=
    LinearMap.ker_eq_bot.mp (N.ker_liftQ_eq_bot T.toLinearMap le_rfl le_rfl)
  refine ⟨N, T.isClosed_ker, ?_, S, inj⟩
  intro hfin
  apply hdim
  apply FiniteDimensional.of_injective (N.mkQ.comp V.subtype)
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  have htv : T v = 0 := (congrArg S hv).trans (map_zero S)
  exact norm_eq_zero.mp ((he v).symm.trans (by rw [htv, norm_zero]))

-- The open mapping estimate converts a surjection into the desired quotient bound.
private lemma quotient_of_surjection {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X]
    (q : X →L[ℝ] Y) (hq : Function.Surjective q) (hdim : ¬ FiniteDimensional ℝ Y)
    (T : Y →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (hb : ∀ y, ‖y‖ ≤ ‖T y‖) :
    ∃ N : Submodule ℝ X, IsClosed (N : Set X) ∧ ¬ FiniteDimensional ℝ (X ⧸ N) ∧
      ∃ (S : (X ⧸ N) →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (c : ℝ), 0 < c ∧
        ∀ y : X ⧸ N, c * ‖y‖ ≤ ‖S y‖ := by
  let N := q.ker
  let f := N.liftQL q le_rfl
  have inj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (N.ker_liftQ_eq_bot q.toLinearMap le_rfl le_rfl)
  obtain ⟨C, hC, h⟩ := q.exists_preimage_norm_le hq
  refine ⟨N, q.isClosed_ker, ?_, T.comp f, C⁻¹, inv_pos.mpr hC, ?_⟩
  · intro hfin
    exact hdim (q.toLinearMap.quotKerEquivOfSurjective hq).finiteDimensional
  · intro y
    obtain ⟨x,hx,hb'⟩ := h (f y)
    have e : N.mkQ x = y := inj hx
    apply le_trans _ (hb (f y))
    rw [inv_mul_le_iff₀ hC]
    exact le_trans (by rw [← e]; exact Submodule.Quotient.norm_mk_le N x) hb'

private lemma separable_map [SeparableSpace X] :
    ∃ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨T, -, hT⟩ := probe_subspace (⊤ : Submodule ℝ X)
  exact ⟨T, fun x => (hT ⟨x, Submodule.mem_top⟩).ge⟩

private lemma closed_image [CompleteSpace X]
    (T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (hinj : Function.Injective T)
    (hcl : IsClosed (Set.range T)) :
    ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖ := by
  have : IsClosed (T.range : Set (lp (fun _ : ℕ => ℝ) ⊤)) := hcl
  have : CompleteSpace T.range := this.completeSpace_coe
  have hs : Function.Surjective T.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC, h⟩ := T.rangeRestrict.exists_preimage_norm_le hs
  refine ⟨C • T, fun x => ?_⟩
  obtain ⟨z, hz, hn⟩ := h (T.rangeRestrict x)
  have e : z = x := hinj (congrArg Subtype.val hz)
  rw [e] at hn
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hC]
  exact hn

-- If every proposed embedding fails, a unit vector can escape all listed probes
-- and stay a definite distance from any prescribed separable subspace.
private lemma avoid (bad : ¬ ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖)
    (V : Submodule ℝ X) [SeparableSpace V]
    (f : ℕ → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : X, ‖x‖ = 1 ∧ (∀ i, ‖f i x‖ < δ) ∧
      ∀ v : V, ‖v‖ - δ < ‖x - v.val‖ ∧ (1 - δ) / 2 < ‖x - v.val‖ := by
  obtain ⟨T, hT, he, hd⟩ := detect V f hf
  have h : ¬ ∀ x, ‖x‖ ≤ ‖(δ⁻¹ • T) x‖ := fun h => bad ⟨_, h⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  rw [not_le, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
    inv_mul_lt_iff₀ hδ] at hx
  have hx' : 0 < ‖x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) hδ.le
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hx'.ne']
  have ht : ‖T y‖ < δ := by
    rw [show y = ‖x‖⁻¹ • x from rfl, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx'), inv_mul_lt_iff₀ hx', mul_comm]
    exact hx
  refine ⟨y, hy, fun i => (hd y i).trans_lt ht, fun v => ?_⟩
  have h1 := hT (y - v.val)
  rw [map_sub] at h1
  have h2 := norm_sub_norm_le (T v) (T y)
  rw [norm_sub_rev, he] at h2
  have h3 := norm_sub_norm_le y v.val
  rw [hy] at h3
  change 1 - ‖v‖ ≤ ‖y - v.val‖ at h3
  constructor <;> linarith

private lemma far_norm (V : Submodule ℝ X) (x : X) (c : ℝ)
    (h : ∀ v : V, c < ‖x - v.val‖) : c ≤ ‖V.mkQ x‖ := by
  by_contra! hlt
  obtain ⟨y, hy, hs⟩ := Submodule.Quotient.norm_mk_lt (V.mkQ x) (sub_pos.mpr hlt)
  change V.mkQ y = V.mkQ x at hy
  have hm : x - y ∈ V := by
    rw [← V.ker_mkQ, LinearMap.mem_ker, map_sub, hy, sub_self]
  have hv : c < ‖x - (x - y)‖ := h ⟨x-y, hm⟩
  rw [sub_sub_cancel] at hv
  linarith

-- Norm the coset of the escaping vector to annihilate the previous span.
private lemma extend_family (bad : ¬ ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖)
    (V : Submodule ℝ X) [SeparableSpace V]
    (f : ℕ → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (x : X) (g : X →L[ℝ] ℝ), ‖x‖ = 1 ∧ ‖g‖ ≤ 1 ∧ (1 - δ) / 2 ≤ g x ∧
      (∀ i, ‖f i x‖ < δ) ∧ ∀ v : V, g v = 0 := by
  obtain ⟨x, hx, ht, hd⟩ := avoid bad V f hf δ hδ
  have hq := far_norm V x ((1-δ)/2) (fun v => (hd v).2)
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (V.mkQ x)
  refine ⟨x, g.comp V.mkQL, hx, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    have h : ‖g (V.mkQ z)‖ ≤ ‖V.mkQ z‖ := by simpa using g.le_of_opNorm_le hg (V.mkQ z)
    exact h.trans (Submodule.Quotient.norm_mk_le V z)
  · change _ ≤ g (V.mkQ x)
    exact hq.trans_eq (show ‖V.mkQ x‖ = g (V.mkQ x) from he.symm)
  · exact ht
  · intro v
    change g (V.mkQ v.val) = 0
    have hz : V.mkQ v.val = 0 := by
      rw [← LinearMap.mem_ker, V.ker_mkQ]
      exact v.property
    rw [hz, map_zero]

-- A countable maximal family could be enlarged. The new functional vanishes on the
-- old vectors, and the old functionals see less than δ on the new vector.
private lemma spread (bad : ¬ ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖)
    (f : ℕ → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hs : δ < 1/3) :
    ∃ s : Set (X × (X →L[ℝ] ℝ)), ¬ s.Countable ∧
      (∀ p ∈ s, ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 ∧ (1-δ)/2 ≤ p.2 p.1 ∧ ∀ i, ‖f i p.1‖ < δ) ∧
      s.Pairwise (fun p q => ‖p.2 q.1‖ < δ) := by
  let P : X × (X →L[ℝ] ℝ) → Prop :=
    fun p => ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 ∧ (1-δ)/2 ≤ p.2 p.1 ∧ ∀ i, ‖f i p.1‖ < δ
  let R : X × (X →L[ℝ] ℝ) → X × (X →L[ℝ] ℝ) → Prop :=
    fun p q => ‖p.2 q.1‖ < δ
  have m : ∃ s, Maximal (fun s => (∀ p ∈ s, P p) ∧ Set.Pairwise s R) s := by
    apply zorn_subset {s | (∀ p ∈ s, P p) ∧ Set.Pairwise s R}
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, hchain.pairwise_sUnion.mpr (fun t ht => (hc ht).2)⟩,
      fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro p hp
    obtain ⟨t, ht, hpt⟩ := Set.mem_sUnion.mp hp
    exact (hc ht).1 p hpt
  obtain ⟨s, ⟨hP, hR⟩, hmax⟩ := m
  refine ⟨s, ?_, hP, hR⟩
  intro hc
  have : Countable s := hc.to_subtype
  let V := Submodule.span ℝ (Prod.fst '' s)
  have hV : IsSeparable (V : Set X) := (hc.image Prod.fst).isSeparable.span
  have : SeparableSpace V := hV.separableSpace
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ s)
  let F : ℕ ⊕ s → X →L[ℝ] ℝ := Sum.elim f (fun p => p.val.2)
  have hb : ∀ n, ‖(F ∘ e) n‖ ≤ 1 := by
    intro n
    change ‖F (e n)‖ ≤ 1
    cases e n with
    | inl i => exact hf i
    | inr p => exact (hP _ p.property).2.1
  obtain ⟨x, g, hx, hg, hdiag, htest, hz⟩ := extend_family bad V (F ∘ e) hb δ hδ
  have ha (i) : ‖F i x‖ < δ := by
    obtain ⟨n,rfl⟩ := he i
    exact htest n
  have hvan (p) (hp : p ∈ s) : g p.1 = 0 :=
    hz ⟨p.1, Submodule.subset_span ⟨p, hp, rfl⟩⟩
  have hnew : (x,g) ∈ s := by
    have hM : Maximal (fun u => (∀ p ∈ u, P p) ∧ Set.Pairwise u R) s := ⟨⟨hP, hR⟩, hmax⟩
    apply hM.mem_of_prop_insert
    constructor
    · rintro p (rfl | hp)
      · exact ⟨hx,hg,hdiag,fun i => ha (.inl i)⟩
      · exact hP _ hp
    · rintro p (rfl | hp) q (rfl | hq) hn
      · exact (hn rfl).elim
      · change ‖g q.1‖ < δ
        rwa [hvan q hq, norm_zero]
      · exact ha (.inr ⟨p,hp⟩)
      · exact hR hp hq hn
  have hzero : g x = 0 := hvan _ hnew
  linarith

-- Uniform boundedness applied to the rescaled evaluation maps supplies one scalar witness.
private lemma large_eval (x : ℕ → X) (hx : ∀ n, ‖x n‖ = 1) :
    ∃ g : X →L[ℝ] ℝ, ¬ ∃ C : ℝ, ∀ n : ℕ, (n:ℝ) * ‖g (x n)‖ ≤ C := by
  by_contra! h
  let G : ℕ → (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun n => NormedSpace.inclusionInDoubleDual ℝ X ((n:ℝ) • x n)
  have hb (g : X →L[ℝ] ℝ) : ∃ C : ℝ, ∀ n, ‖G n g‖ ≤ C := by
    obtain ⟨C, hC⟩ := h g
    refine ⟨C, fun n => ?_⟩
    change ‖g ((n:ℝ) • x n)‖ ≤ C
    rw [map_smul, norm_smul]
    simpa using hC n
  obtain ⟨C, hC⟩ := banach_steinhaus (g := G) hb
  obtain ⟨n,hn⟩ := exists_nat_gt C
  apply hn.not_ge
  have hnorm : ‖G n‖ = ‖(n:ℝ) • x n‖ :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _
  simpa [hnorm, norm_smul, hx] using hC n

private lemma scalar_escape
    (bad : ¬ ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖)
    (f : ℕ → X →L[ℝ] ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∃ (x : ℕ → X) (g : X →L[ℝ] ℝ),
      (∀ n, ‖x n‖ = 1) ∧ (∀ (n : ℕ) i, ((n:ℝ) + 4) * ‖f i (x n)‖ < 1) ∧
        ¬ ∃ C : ℝ, ∀ n : ℕ, (n:ℝ) * ‖g (x n)‖ ≤ C := by
  have h (n : ℕ) := spread bad f hf ((n:ℝ) + 4)⁻¹ (by positivity)
    (by rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith [(Nat.cast_nonneg (α := ℝ) n)])
  choose s hs using h
  have hn (n : ℕ) : (s n).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro he
    exact (hs n).1 (by rw [he]; exact Set.countable_empty))
  choose p hp using hn
  have hx n := (hs n).2.1 (p n) (hp n)
  obtain ⟨g,hg⟩ := large_eval (fun n => (p n).1) (fun n => (hx n).1)
  refine ⟨fun n => (p n).1, g, fun n => (hx n).1, ?_, hg⟩
  intro n i
  have h' := mul_lt_mul_of_pos_left ((hx n).2.2.2 i) (show 0 < (n:ℝ) + 4 by positivity)
  rwa [mul_inv_cancel₀ (by positivity : (n:ℝ) + 4 ≠ 0)] at h'

-- The original functionals descend injectively to the dual of the quotient.
private lemma eval_dim {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (hi : ¬ FiniteDimensional ℝ E)
    (R : X →L[ℝ] (StrongDual ℝ E)) (he : Function.Injective R.flip) :
    ¬ FiniteDimensional ℝ (X ⧸ R.ker) := by
  intro hfin
  have hL (g : E) : R.ker ≤ (R.flip g).ker := by
    intro x hx
    change R x = 0 at hx
    change R x g = 0
    rw [hx]; rfl
  let L : E →ₗ[ℝ] (StrongDual ℝ (X ⧸ R.ker)) :=
    { toFun := fun g => R.ker.liftQL (R.flip g) (hL g)
      map_add' := by
        intro f g
        ext y
        obtain ⟨x, rfl⟩ := R.ker.mkQ_surjective y
        exact map_add (R x) f g
      map_smul' := by
        intro c f
        ext y
        obtain ⟨x, rfl⟩ := R.ker.mkQ_surjective y
        exact map_smul (R x) c f }
  apply hi
  apply FiniteDimensional.of_injective L
  intro f g h
  apply he
  ext x
  exact congrArg (fun q : (X ⧸ R.ker) →L[ℝ] ℝ => q (R.ker.mkQ x)) h

-- Apply open mapping to the sum map into its closed range. A small evaluation
-- can be moved into D by a small change in the original vector.
private lemma lift_control {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [CompleteSpace X] (R : X →L[ℝ] F) (D : Submodule ℝ F)
    (hd : IsClosed (D : Set F)) (hclosed : IsClosed ((R.range ⊔ D : Submodule ℝ F) : Set F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∃ y : X, R (x-y) ∈ D ∧ ‖y‖ ≤ C * ‖R x‖ := by
  let A := R.coprod D.subtypeL
  have hA : IsClosed (A.range : Set F) := by
    unfold A
    rw [ContinuousLinearMap.range_coprod]
    change IsClosed ((R.range ⊔ D.subtype.range : Submodule ℝ F) : Set F)
    rwa [Submodule.range_subtype]
  have : CompleteSpace A.range := hA.completeSpace_coe
  have : CompleteSpace D := hd.completeSpace_coe
  have hs : Function.Surjective A.rangeRestrict := by
    rintro ⟨y, a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨C, hC, h⟩ := A.rangeRestrict.exists_preimage_norm_le hs
  refine ⟨C,hC,fun x => ?_⟩
  have hm : R x ∈ A.range := ⟨(x,0), by simp [A]⟩
  obtain ⟨⟨y,d⟩, he, hb⟩ := h ⟨R x,hm⟩
  have heq : R y + d.val = R x := congrArg Subtype.val he
  refine ⟨y, ?_, (norm_fst_le (y,d)).trans hb⟩
  rw [map_sub, ← heq, add_sub_cancel_left]
  exact d.property

-- A dense sequence in the unit ball of F controls the evaluation norm.
private lemma probe_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SeparableSpace F] (R : X →L[ℝ] (F →L[ℝ] ℝ)) :
    ∃ (f : ℕ → X →L[ℝ] ℝ) (B : ℝ), 0 < B ∧ (∀ i, ‖f i‖ ≤ 1) ∧
      ∀ x (δ : ℝ), 0 < δ → (∀ i, ‖f i x‖ < δ) → ‖R x‖ ≤ B * δ := by
  let U := ↥(Metric.closedBall (0 : F) 1)
  have : Nonempty U := ⟨⟨0, by simp⟩⟩
  let a := denseSeq U
  let B := ‖R‖ + 1
  have hB : 0 < B := by unfold B; positivity
  let g (n : ℕ) : X →L[ℝ] ℝ := R.flip (a n)
  refine ⟨fun n => B⁻¹ • g n, B, hB, ?_, ?_⟩
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB), inv_mul_le_iff₀ hB, mul_one]
    apply ContinuousLinearMap.opNorm_le_bound _ hB.le
    intro x
    have ha : ‖(a n).val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using (a n).property
    exact ((R x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans
      ((R.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg x))))
  · intro x δ hδ hx
    have hu (v : U) : ‖R x v.val‖ ≤ B * δ := by
      refine (denseRange_denseSeq U).induction_on v
        (isClosed_le ((R x).continuous.comp continuous_subtype_val).norm continuous_const) ?_
      intro n
      have hn := hx n
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB),
        inv_mul_lt_iff₀ hB] at hn
      exact hn.le
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      (fun v hv => hu ⟨v, by simpa using hv.le⟩)

-- First take a representative of norm below 3/2, then correct it.
private lemma move_to_error {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : X →L[ℝ] (F →L[ℝ] ℝ)) (D : Submodule ℝ (F →L[ℝ] ℝ))
    (C : ℝ)
    (h : ∀ x : X, ∃ y : X, R (x-y) ∈ D ∧ ‖y‖ ≤ C * ‖R x‖)
    (z : X ⧸ R.ker) (hz : ‖z‖ = 1)
    (ht : C * ‖R.ker.liftQL R le_rfl z‖ < 1/16) :
    ∃ x : X, R x ∈ D ∧ ‖x‖ ≤ 2 ∧ ‖z - R.ker.mkQ x‖ < 1/16 := by
  obtain ⟨a, ha, hb⟩ := Submodule.Quotient.norm_mk_lt z (by norm_num : (0:ℝ)<1/2)
  change R.ker.mkQ a = z at ha
  obtain ⟨y, hy, hle⟩ := h a
  rw [← ha] at ht
  have hys : ‖y‖ < 1/16 := hle.trans_lt ht
  refine ⟨a-y, hy, ?_, ?_⟩
  · linarith [norm_sub_le a y]
  · rw [map_sub, ha, sub_sub_cancel]
    exact (Submodule.Quotient.norm_mk_le _ _).trans_lt hys

-- If the quotient does not embed, form an uncountable family in a thin evaluation slab.
-- Moving its vectors into the preimage of D costs less than 1/16 in the quotient.
-- Pulling the functionals back preserves the diagonal and off-diagonal margins.
private lemma corrected_eval [CompleteSpace X] {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SeparableSpace F]
    (R : X →L[ℝ] (F →L[ℝ] ℝ)) (D : Submodule ℝ (F →L[ℝ] ℝ))
    (hd : IsClosed (D : Set (F →L[ℝ] ℝ)))
    (hcl : IsClosed ((R.range ⊔ D : Submodule ℝ (F →L[ℝ] ℝ)) : Set (F →L[ℝ] ℝ)))
    (small : ∀ (ι : Type u) (x : ι → X) (g : ι → X →L[ℝ] ℝ),
      (∀ i, R (x i) ∈ D ∧ ‖x i‖ ≤ 2 ∧ ‖g i‖ ≤ 1 ∧ R.ker ≤ (g i).ker ∧
        1/3 ≤ g i (x i)) →
      (∀ i j, i ≠ j → ‖g i (x j)‖ < 1/8) → Countable ι) :
    ∃ S : (X ⧸ R.ker) →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖ := by
  have hker : IsClosed (R.ker : Set X) := R.isClosed_ker
  by_contra bad
  obtain ⟨C, hc, lift⟩ := lift_control R D hd hcl
  let A := R.ker.liftQL R le_rfl
  obtain ⟨f,B,hB,hf,hctrl⟩ := probe_bound A
  let δ : ℝ := min (1/32) (1/32 / (C * B))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1/32 := min_le_left _ _
  have hd2 : C * (B * δ) ≤ 1/32 := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C*B)).mp (min_le_right _ _)
  obtain ⟨s,hu,hp,hr⟩ := spread bad f hf δ hδ (by linarith)
  let z (i : s) := i.val.1
  let G (i : s) := i.val.2
  have hi (i : s) := hp _ i.property
  have hsm (i : s) : C * ‖A (z i)‖ < 1/16 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hctrl _ δ hδ (hi i).2.2.2) hc.le) (by linarith)
  choose x hx hb hy using fun i : s =>
    move_to_error R D C lift (z i) (hi i).1 (hsm i)
  let g (i : s) := (G i).comp R.ker.mkQL
  have herr (i j : s) : ‖G i (z j) - g i (x j)‖ < 1/16 := by
    change ‖G i (z j) - G i (R.ker.mkQ (x j))‖ < 1/16
    rw [← map_sub]
    have h := (G i).le_of_opNorm_le (hi i).2.1 (z j - R.ker.mkQ (x j))
    rw [one_mul] at h
    exact h.trans_lt (hy j)
  apply hu
  apply Set.countable_coe_iff.mp
  apply small s x g
  · intro i
    refine ⟨hx i,hb i,?_,?_,?_⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro a
      have h := (G i).le_of_opNorm_le (hi i).2.1 (R.ker.mkQ a)
      rw [one_mul] at h ⊢
      exact h.trans (Submodule.Quotient.norm_mk_le _ _)
    · intro a ha
      change G i (R.ker.mkQ a) = 0
      have hz : R.ker.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
      rw [hz, map_zero]
    · have hpos : (1-δ)/2 ≤ G i (z i) := (hi i).2.2.1
      have hd := herr i i
      rw [Real.norm_eq_abs, abs_lt] at hd
      linarith
  · intro i j hne
    have hoff : ‖G i (z j)‖ < δ := hr i.property j.property (fun e => hne (Subtype.ext e))
    have hn := norm_sub_norm_le (g i (x j)) (G i (z j))
    rw [norm_sub_rev] at hn
    linarith [herr i j]

-- A countably separated space is small. Transport its norm to an isometric
-- copy in the universe of real sequences. The original input remains arbitrary.
private lemma small_probe [CompleteSpace X]
    (T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (ht : Function.Injective T) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      Nonempty (Y ≃ₗᵢ[ℝ] X) := by
  have : Small.{0} X := small_of_injective ht
  let Y := Shrink.{0} X
  let e : Y ≃ₗ[ℝ] X := Shrink.linearEquiv ℝ X
  let gn : NormedAddCommGroup Y := NormedAddCommGroup.induced Y X e e.injective
  let ns : NormedSpace ℝ Y := NormedSpace.induced ℝ Y X e
  let a : Y ≃ₗᵢ[ℝ] X := { e with norm_map' := fun _ => rfl }
  exact ⟨Y, gn, ns, a.toIsometryEquiv.completeSpace_iff.mpr inferInstance, ⟨a⟩⟩

-- Closed range allows the zero correction. Otherwise use the large-image case.
private lemma select_eval {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (a : H1) (b : H2)
    (hX : ¬ FiniteDimensional ℝ X)
    (T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (hinj : Function.Injective T)
    (bad : ¬ ∃ S : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : CompleteSpace F) (_ : TopologicalSpace.SeparableSpace F) (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ F ∧
      let R := J.toContinuousLinearMap.flip
      ∃ D : Submodule ℝ (F →L[ℝ] ℝ), IsClosed (D : Set (F →L[ℝ] ℝ)) ∧
        IsClosed ((R.range ⊔ D : Submodule ℝ (F →L[ℝ] ℝ)) : Set (F →L[ℝ] ℝ)) ∧
        ∀ (ι : Type) (x : ι → X) (g : ι → X →L[ℝ] ℝ),
          (∀ i, R (x i) ∈ D ∧ ‖x i‖ ≤ 2 ∧ ‖g i‖ ≤ 1 ∧ R.ker ≤ (g i).ker ∧
            1/3 ≤ g i (x i)) →
          (∀ i j, i ≠ j → ‖g i (x j)‖ < 1/8) → Countable ι := by
  by_cases large : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ F → ¬ TopologicalSpace.IsSeparable (Set.range J.toContinuousLinearMap.flip)
  · exact b X hX (fun h => bad separable_map)
      ⟨T, hinj, fun h => bad (closed_image T hinj h)⟩ (scalar_escape bad) large
  push Not at large
  obtain ⟨F,hg,hn,hc,hs,J,hd,he⟩ := large
  obtain ⟨G,gi,gn,gc,gs,i,hG,hcl⟩ := a X F J hd he
  refine ⟨G, gi, gn, gc, gs, J.comp i, hG, ⊥, ?_, ?_, ?_⟩
  · simp
  · rw [sup_bot_eq]
    exact hcl
  · intro ι x g hp _
    have hh : IsEmpty ι := by
      constructor
      intro j
      have hm := (hp j).2.2.2.1 (hp j).1
      change g j (x j) = 0 at hm
      linarith [(hp j).2.2.2.2]
    infer_instance

-- First pass to a countably separated quotient, then compose the two quotient maps.
private lemma assemble [CompleteSpace X] (a : H1) (b : H2)
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ N : Submodule ℝ X, IsClosed (N : Set X) ∧ ¬ FiniteDimensional ℝ (X ⧸ N) ∧
      ∃ (S : (X ⧸ N) →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (c : ℝ), 0 < c ∧
        ∀ y : X ⧸ N, c * ‖y‖ ≤ ‖S y‖ := by
  obtain ⟨N, hn, hd, T, hi⟩ := reduce_probe hX
  obtain ⟨Y, yg, yn, yc, ⟨e⟩⟩ := small_probe T hi
  let q := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp N.mkQL
  have hq : Function.Surjective q := e.symm.surjective.comp N.mkQ_surjective
  have hy : ¬ FiniteDimensional ℝ Y := fun _ => hd e.toLinearEquiv.finiteDimensional
  let U := T.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : Function.Injective U := hi.comp e.injective
  by_cases good : ∃ S : Y →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤, ∀ x, ‖x‖ ≤ ‖S x‖
  · obtain ⟨S,hS⟩ := good
    exact quotient_of_surjection q hq hy S hS
  obtain ⟨F, fg, fn, fc, fs, J, hf, D, hD, hcl, hsmall⟩ := select_eval a b hy U hu good
  let R := J.toContinuousLinearMap.flip
  obtain ⟨S,hS⟩ := corrected_eval R D hD hcl hsmall
  have hdim := eval_dim hf R J.injective
  have hR : IsClosed (R.ker : Set Y) := R.isClosed_ker
  exact quotient_of_surjection (X := X) (Y := Y ⧸ R.ker) (R.ker.mkQL.comp q)
    (R.ker.mkQ_surjective.comp hq) hdim S hS

theorem main : H1 → H2 → type_of% @OMA.S_mo_413266.main := by
  intro a b X _ _ _ hX
  exact assemble a b hX

end OMA.R_mo_413266_R1
