import OMAReductions.R_mo_413266_R1

/-!
The closed-range step in the proof of the evaluation criterion, Proposition 2.2 of
OpenAI, Relative independence of the separable quotient problem (2026).
https://github.com/openai/math/blob/main/preprints/Relative-independence-of-the-separable-quotient-problem-September-23-2026/build/sections/evaluation.tex

Here we use finite-dimensional quotients in place of basic sequences. For every
difference of two members of a countable dense family we reserve a short
representative, by requiring all future functionals to vanish on the correction.
The resulting quotient estimate on pairs lets us lift convergent sequences.
-/

namespace EvalRange
open Module TopologicalSpace

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (J : F →ₗᵢ[ℝ] (X →L[ℝ] ℝ))

private noncomputable abbrev ev (E : Submodule ℝ F) :=
  (J.comp E.subtypeₗᵢ).toContinuousLinearMap.flip

private lemma ker_iff (E : Submodule ℝ F) (x : X) :
    x ∈ (ev J E).ker ↔ ∀ u ∈ E, J u x = 0 := by
  constructor
  · intro hx u hu
    exact DFunLike.congr_fun (show ev J E x = 0 from hx) (⟨u, hu⟩ : E)
  · intro h
    show ev J E x = 0
    ext u
    exact h u u.property

/-- A norming functional on the quotient pulls back into the finite prefix. -/
private lemma prefix_bound (E : Submodule ℝ F) [FiniteDimensional ℝ E]
    (G : Submodule ℝ F) (hEG : E ≤ G) (x : X) :
    ‖(ev J E).ker.mkQ x‖ ≤ ‖ev J G x‖ := by
  let K := (ev J E).ker
  let L : F →ₗ[ℝ] Dual ℝ X := (ContinuousLinearMap.coeLM ℝ).comp J.toLinearMap
  let W := E.map L
  have hK : W.dualCoannihilator = K := by
    ext z
    rw [Submodule.mem_dualCoannihilator, ker_iff]
    constructor
    · exact fun h u hu => h (L u) ⟨u, hu, rfl⟩
    · rintro h _ ⟨u, hu, rfl⟩
      exact h u hu
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ (K.mkQ x)
  let f := g.comp K.mkQL
  have hf : f.toLinearMap ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hK,
      Submodule.mem_dualAnnihilator]
    intro z hz
    change g (K.mkQ z) = 0
    rw [show K.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hz, map_zero]
  obtain ⟨u, hu, huf⟩ := hf
  have eq : J u = f := ContinuousLinearMap.coe_injective huf
  have hnorm : ‖u‖ ≤ 1 := by
    rw [← J.norm_map, eq]
    refine f.opNorm_le_bound (by norm_num) fun z => ?_
    exact (g.le_of_opNorm_le hg (K.mkQ z)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le K z) zero_le_one)
  have heq : ev J G x ⟨u, hEG hu⟩ = ‖K.mkQ x‖ := by
    change J u x = _
    rw [eq]
    exact he
  have h := (ev J G x).le_opNorm (⟨u, hEG hu⟩ : G)
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

private lemma correction (E : Submodule ℝ F) [FiniteDimensional ℝ E] (x : X) :
    ∃ w : X, (∀ u ∈ E, J u w = 0) ∧
      ∀ G : Submodule ℝ F, E ≤ G → ‖x - w‖ ≤ 2 * ‖ev J G x‖ := by
  let K := (ev J E).ker
  have : IsClosed (K : Set X) := (ev J E).isClosed_ker
  by_cases h : K.mkQ x = 0
  · refine ⟨x, (ker_iff J E x).mp ((Submodule.Quotient.mk_eq_zero K).mp h), ?_⟩
    intro G _
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨y, hy, hb⟩ := Submodule.Quotient.norm_mk_lt (K.mkQ x) (norm_pos_iff.mpr h)
  refine ⟨x - y, (ker_iff J E _).mp ((Submodule.Quotient.eq K).mp hy.symm), ?_⟩
  intro G hEG
  rw [sub_sub_cancel, two_mul]
  exact hb.le.trans (add_le_add (prefix_bound J E G hEG x) (prefix_bound J E G hEG x))

private structure Stage where
  E : Submodule ℝ F
  D : Finset X
  fd : FiniteDimensional ℝ E
  vanishes : ∀ x ∈ D, ∀ u ∈ E, J u x = 0

/-- Killing finitely many vectors leaves room for strict growth. -/
private lemma enlarge (hF : ¬ FiniteDimensional ℝ F)
    (E : Submodule ℝ F) [FiniteDimensional ℝ E] (D : Finset X)
    (hD : ∀ x ∈ D, ∀ u ∈ E, J u x = 0) :
    ∃ t : Stage J, E < t.E ∧ t.D = D := by
  classical
  obtain ⟨p, hp⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  let A : F →ₗ[ℝ] (↥D → ℝ) :=
    LinearMap.pi fun x : D => (J.toContinuousLinearMap.flip x.val).toLinearMap
  have hn : ¬ Function.Injective (A.prod p) :=
    fun hi => hF (Module.Finite.of_injective (A.prod p) hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v, hv, hv0⟩ := hn
  have hAv : A v = 0 := congrArg Prod.fst hv
  have hpv : p v = 0 := congrArg Prod.snd hv
  have hve : v ∉ E := by
    intro h
    have hvp : p v = (⟨v,h⟩ : E) := DFunLike.congr_fun hp (⟨v,h⟩ : E)
    exact hv0 (congrArg Subtype.val (hvp.symm.trans hpv))
  let U := E ⊔ Submodule.span ℝ {v}
  have hl : E < U := by
    refine ⟨le_sup_left, fun h => hve (h ?_)⟩
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
  have hz : ∀ x ∈ D, ∀ u ∈ U, J u x = 0 := by
    intro x hx
    suffices U ≤ (J.toContinuousLinearMap.flip x).ker from fun u hu => this hu
    refine sup_le (fun u hu => hD x hx u hu) (Submodule.span_le.mpr ?_)
    rintro _ (rfl : _ = v)
    exact congrFun hAv (⟨x,hx⟩ : D)
  exact ⟨⟨U, D, by unfold U; infer_instance, hz⟩, hl, rfl⟩

private lemma step (hF : ¬ FiniteDimensional ℝ F) (s : Stage J) (x : X) :
    ∃ t : Stage J, s.E < t.E ∧ s.D ⊆ t.D ∧
      ∃ w ∈ t.D, ∀ G : Submodule ℝ F, s.E ≤ G → ‖x - w‖ ≤ 2 * ‖ev J G x‖ := by
  classical
  have := s.fd
  obtain ⟨w, hw, hb⟩ := correction J s.E x
  obtain ⟨t, hl, hd⟩ := enlarge J hF s.E (insert w s.D) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hw
    · exact s.vanishes y h)
  exact ⟨t, hl, hd.symm ▸ Finset.subset_insert _ _, w, by rw [hd]; simp, hb⟩

private lemma construct (hF : ¬ FiniteDimensional ℝ F) (x : ℕ → X) :
    ∃ G : Submodule ℝ F, IsClosed (G : Set F) ∧ ¬ FiniteDimensional ℝ G ∧
      ∀ n, ‖(ev J G).ker.mkQ (x n)‖ ≤ 2 * ‖ev J G (x n)‖ := by
  choose next hn using step J hF
  let base : Stage J := ⟨⊥, ∅, inferInstance, by simp⟩
  let s : ℕ → Stage J := Nat.rec base (fun n t => next t (x n))
  have inc : StrictMono (fun n => (s n).E) :=
    strictMono_nat_of_lt_succ fun n => (hn (s n) (x n)).1
  have grow : Monotone (fun n => (s n).D) :=
    monotone_nat_of_le_succ fun n => (hn (s n) (x n)).2.1
  let G := (⨆ n, (s n).E).topologicalClosure
  have sub (n : ℕ) : (s n).E ≤ G := (le_iSup (fun i => (s i).E) n).trans
    (Submodule.le_topologicalClosure _)
  refine ⟨G, Submodule.isClosed_topologicalClosure _, ?_, ?_⟩
  · intro hf
    have hs : StrictMono (fun n => finrank ℝ (s n).E) := by
      intro a b hab
      have := (s b).fd
      exact Submodule.finrank_lt_finrank_of_lt (inc hab)
    let k := finrank ℝ G
    exact Nat.not_succ_le_self k ((hs.id_le (k+1)).trans (Submodule.finrank_mono (sub (k+1))))
  · intro n
    obtain ⟨w, hw, hb⟩ := (hn (s n) (x n)).2.2
    have hw' : w ∈ (s (n+1)).D := hw
    have vanish : G ≤ (J.toContinuousLinearMap.flip w).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
      refine iSup_le fun m u hu => ?_
      let k := max m (n+1)
      exact (s k).vanishes w (grow (le_max_right m (n+1)) hw') u
        (inc.monotone (le_max_left m (n+1)) hu)
    let K := (ev J G).ker
    have hwK : w ∈ K := (ker_iff J G w).mpr fun u hu => vanish hu
    have heq : K.mkQ (x n) = K.mkQ (x n - w) := by
      rw [map_sub, show K.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hwK, sub_zero]
    rw [heq]
    exact (Submodule.Quotient.norm_mk_le K _).trans (hb G (sub n))

/-- A lower bound on quotient distances on just one dense family suffices. -/
private lemma closed [CompleteSpace X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X →L[ℝ] Y) (a : ℕ → X) (hd : Set.range R ⊆ closure (Set.range (R ∘ a)))
    (hb : ∀ i j, ‖R.ker.mkQ (a i - a j)‖ ≤ 2 * ‖R (a i - a j)‖) :
    IsClosed (Set.range R) := by
  have : IsClosed (R.ker : Set X) := R.isClosed_ker
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (closure_minimal hd isClosed_closure hz)
  choose i hi using hu
  have hc : CauchySeq (fun n => R.ker.mkQ (a (i n))) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    apply (hb (i m) (i n)).trans_lt
    have h := hN m hm n hn
    rw [← hi m, ← hi n, Function.comp_apply, Function.comp_apply, dist_eq_norm] at h
    rw [map_sub]
    linarith
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R.ker q
  let T := R.ker.liftQL R le_rfl
  have hlim := (T.continuous.tendsto _).comp hq
  change Filter.Tendsto (fun n => (R ∘ a) (i n)) _ (nhds (R x)) at hlim
  simp only [hi] at hlim
  exact ⟨x, tendsto_nhds_unique hlim ht⟩

private lemma thin [CompleteSpace X] (hF : ¬ FiniteDimensional ℝ F)
    (hs : IsSeparable (Set.range J.toContinuousLinearMap.flip)) :
    ∃ G : Submodule ℝ F, IsClosed (G : Set F) ∧ ¬ FiniteDimensional ℝ G ∧
      IsClosed (Set.range (ev J G)) := by
  let R := J.toContinuousLinearMap.flip
  let S := Set.range R
  have : Nonempty S := ⟨⟨R 0, Set.mem_range_self _⟩⟩
  have : SeparableSpace S := hs.separableSpace
  let d := denseSeq S
  choose a ha using fun n => (d n).property
  obtain ⟨G, hG, hi, hb⟩ := construct J hF (fun n => a n.unpair.1 - a n.unpair.2)
  refine ⟨G, hG, hi, closed (ev J G) a ?_ ?_⟩
  · let L : (F →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ G F ℝ).flip G.subtypeL
    have eq (x : X) : L (R x) = ev J G x := rfl
    rintro _ ⟨x, rfl⟩
    rw [← eq]
    have H (z : S) : L z.val ∈ closure (Set.range (ev J G ∘ a)) := by
      refine (denseRange_denseSeq S).induction_on z
        (isClosed_closure.preimage (L.continuous.comp continuous_subtype_val)) ?_
      intro n
      apply subset_closure
      exact ⟨n, (eq (a n)).symm.trans (congrArg L (ha n))⟩
    exact H ⟨R x, Set.mem_range_self _⟩
  · intro i j
    simpa only [Nat.unpair_pair] using hb (Nat.pair i j)

end EvalRange

open EvalRange TopologicalSpace

theorem OMA.solution : OMA.R_mo_413266_R1.H1 := by
  intro X _ _ _ F _ _ _ _ J hF hs
  obtain ⟨G, hG, hi, hc⟩ := thin J hF hs
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, G.subtypeₗᵢ, hi, hc⟩
