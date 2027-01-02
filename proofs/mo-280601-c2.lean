import OMAStatements.S_mo_280601_c2

open scoped ENNReal
open Set Filter Topology
namespace OMA.S_mo_280601_c2
variable {k : ℕ} {X : Type} [EMetricSpace X] {d : ℝ → ℝ}
  {K : Set X} {A : Label k → Set X}

private theorem bary_cont : Continuous (bary (k := k)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  apply continuous_pi
  intro i
  unfold bary
  apply Continuous.add
  · by_cases h : i = e.1
    · simp only [if_pos h]; fun_prop
    · simp only [if_neg h]; fun_prop
  · by_cases h : i = e.2
    · simp only [if_pos h]; fun_prop
    · simp only [if_neg h]; fun_prop

private theorem sample {f : Label k → X} (hf : Realizes d f)
    (hK : range f ⊆ K) (hA : ∀ a, f a ∈ A a) : FiniteTest k d K A := by
  have sep (r : ℝ) : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a b : Label k,
      0 < r → r ≤ dist (bary a) (bary b) → c ≤ edist (f a) (f b) := by
    let T : Set (Label k × Label k) := {p | r ≤ dist (bary p.1) (bary p.2)}
    by_cases hr : 0 < r
    · by_cases ht : T.Nonempty
      · have hc : IsCompact T := (isClosed_le continuous_const
          ((bary_cont.comp continuous_fst).dist (bary_cont.comp continuous_snd))).isCompact
        obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ht
          (((hf.1.comp continuous_fst).edist (hf.1.comp continuous_snd)).continuousOn)
        refine ⟨edist (f p.1) (f p.2), edist_pos.mpr ?_, fun a b _ hab => hm (show (a,b) ∈ T from hab)⟩
        intro he
        have hne : bary p.1 ≠ bary p.2 := dist_pos.mp (lt_of_lt_of_le hr hp)
        exact hne ((hf.2.1 _ _).mp he)
      · exact ⟨1, one_pos, fun a b _ hab => (ht ⟨(a,b),hab⟩).elim⟩
    · exact ⟨1, one_pos, fun _ _ h => (hr h).elim⟩
  choose δ hδ hsep using sep
  refine ⟨δ, fun r _ => hδ r, fun S R =>
    ⟨fun a => ⟨f a.val, hK (mem_range_self _)⟩, fun a => hA _, ?_⟩⟩
  intro a b
  exact ⟨fun h => Subtype.ext ((hf.2.1 _ _).mpr h), hf.2.2 _ _,
    fun r _ => hsep r _ _⟩

private theorem closedImp {Y : Type} [TopologicalSpace Y] (P : Prop) {Q : Y → Prop}
    (h : IsClosed {y | Q y}) : IsClosed {y | P → Q y} := by
  by_cases hp : P
  · simpa only [hp, true_implies] using h
  · simp [hp]

private theorem assemble (a₀ : Label k) (hd : Continuous d) (hz : d 0 = 0)
    (hK : IsCompact K) (hA : ∀ a, IsClosed (A a)) (h : FiniteTest k d K A) :
    ∃ f : Label k → X, range f ⊆ K ∧ Realizes d f := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ,hδ,test⟩ := h
  let C (q : Label k × Label k × ℝ) : Set (Label k → K) :=
    {g | (g q.1).val ∈ A q.1 ∧
      (bary q.1 = bary q.2.1 → g q.1 = g q.2.1) ∧
      (q.1.1 = q.2.1.1 → edist (g q.1) (g q.2.1) =
        ENNReal.ofReal (d (dist (bary q.1) (bary q.2.1)))) ∧
      (0 < q.2.2 → q.2.2 ≤ dist (bary q.1) (bary q.2.1) →
        δ q.2.2 ≤ edist (g q.1) (g q.2.1))}
  have hc (q) : IsClosed (C q) := by
    have ca : Continuous (fun g : Label k → K => g q.1) := continuous_apply _
    have cb : Continuous (fun g : Label k → K => g q.2.1) := continuous_apply _
    exact ((hA q.1).preimage (continuous_subtype_val.comp ca)).inter
      ((closedImp _ (isClosed_eq ca cb)).inter
        ((closedImp _ (isClosed_eq (ca.edist cb) continuous_const)).inter
          (closedImp _ (closedImp _ (isClosed_le continuous_const (ca.edist cb))))))
  have fin (u : Finset (Label k × Label k × ℝ)) :
      (univ ∩ ⋂ i ∈ u, C i).Nonempty := by
    let S := insert a₀ (u.image Prod.fst ∪ u.image (fun i => i.2.1))
    obtain ⟨g,ga,gb⟩ := test S (u.image (fun i => i.2.2))
    let G : Label k → K := fun a => if ha : a ∈ S then g ⟨a,ha⟩ else g ⟨a₀,by simp [S]⟩
    refine ⟨G, mem_univ _, mem_iInter.mpr fun q => mem_iInter.mpr fun hq => ?_⟩
    have ha : q.1 ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq))
    have hb : q.2.1 ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => i.2.1) hq))
    have hpair := gb ⟨_,ha⟩ ⟨_,hb⟩
    simp only [C, mem_ofPred_eq, G, dif_pos ha, dif_pos hb]
    exact ⟨ga ⟨_,ha⟩, hpair.1, hpair.2.1, hpair.2.2 _ (Finset.mem_image_of_mem _ hq)⟩
  obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty C hc fin
  let f : Label k → X := fun a => (g a).val
  have all (a b : Label k) (r : ℝ) := mem_iInter.mp hg (a,b,r)
  have edge (a b : Label k) (he : a.1 = b.1) :
      edist (f a) (f b) = ENNReal.ofReal (d (dist (bary a) (bary b))) :=
    (all a b 0).2.2.1 he
  refine ⟨f, range_subset_iff.mpr fun a => (g a).property, ?_, ?_, edge⟩
  · apply continuous_prod_of_discrete_left.mpr
    intro e
    apply continuous_iff_continuousAt.mpr
    intro t
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    have H : Continuous (fun s : Set.Icc (0 : ℝ) 1 =>
        ENNReal.ofReal (d (dist (bary (e,s)) (bary (e,t))))) :=
      ENNReal.continuous_ofReal.comp (hd.comp
        ((bary_cont.comp (continuous_const.prodMk continuous_id)).dist continuous_const))
    filter_upwards [(H.tendsto t).eventually_lt_const
      (show ENNReal.ofReal (d (dist (bary (e,t)) (bary (e,t)))) < ε by simpa [hz])] with s hs
    exact (edge (e,s) (e,t) rfl).trans_lt hs
  · intro a b
    refine ⟨fun he => ?_, fun he => congrArg Subtype.val ((all a b 0).2.1 he)⟩
    by_contra hn
    have hp := dist_pos.mpr hn
    have hh : 0 < edist (g a) (g b) :=
      (hδ _ hp).trans_le ((all a b _).2.2.2 hp le_rfl)
    exact edist_pos.mp hh (Subtype.ext he)

private theorem compactCP (n : ℕ) : IsCompact (CP n) := by
  apply (isCompact_sphere _ _).image
  unfold projector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) × Fin (n+1) => ℂ)).comp
  apply continuous_pi
  intro ij
  fun_prop

private theorem bary_le (a b : Label k) : dist (bary a) (bary b) ≤ 1 := by
  have unit (x : Label k) (i : Fin k) : 0 ≤ bary x i ∧ bary x i ≤ 1 := by
    obtain ⟨hl,hu⟩ := x.2.property
    unfold bary
    split_ifs <;> constructor <;> linarith
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [unit a i, unit b i]

private theorem diameter_vertices (n k : ℕ) :
    CPVertices n k (Real.pi / 2) ↔ k ≤ n + 1 := by
  constructor
  · rintro ⟨z,hz,h⟩
    have ho : Orthonormal ℂ z :=
      ⟨hz, fun i j hij => norm_eq_zero.mp (Real.arccos_eq_pi_div_two.mp (h i j hij))⟩
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      ho.linearIndependent.fintype_card_le_finrank
  · intro h
    have ho := (EuclideanSpace.basisFun (Fin (n+1)) ℂ).orthonormal.comp
      (Fin.castLE h) (Fin.castLE_injective h)
    exact ⟨_,ho.1, fun i j hij =>
      Real.arccos_eq_pi_div_two.mpr (norm_eq_zero.mpr (ho.2 hij))⟩

end OMA.S_mo_280601_c2
open OMA.S_mo_280601_c2

theorem OMA.solution : type_of% @OMA.S_mo_280601_c2.main := by
  intro k hk ℓ hℓ
  let a : Label k := ((⟨0, by omega⟩,⟨0, by omega⟩),⟨0,by simp⟩)
  have hd : Continuous (fun t : ℝ => ℓ * t) := by fun_prop
  constructor
  · intro E _ _ _ M _ _ _ _ _ _
    constructor
    · constructor
      · rintro ⟨f,hf⟩
        exact ⟨range f, isCompact_range hf.1, sample hf (Subset.refl _) (fun _ => mem_univ _)⟩
      · rintro ⟨K,hK,ht⟩
        obtain ⟨f,_,hf⟩ := assemble a hd (mul_zero _) hK (fun _ => isClosed_univ) ht
        exact ⟨f,hf⟩
    · intro trans i p
      let b : Label k := ((i,i),⟨0,by simp⟩)
      constructor
      · rintro ⟨f,hf⟩
        obtain ⟨e,he⟩ := trans (f b) p
        have hg : Realizes (ℓ * ·) (e ∘ f) :=
          ⟨e.continuous.comp hf.1, fun x y => e.injective.eq_iff.trans (hf.2.1 x y),
            fun x y h => (e.edist_eq _ _).trans (hf.2.2 x y h)⟩
        refine ⟨range (e ∘ f), isCompact_range hg.1, sample hg (Subset.refl _) ?_⟩
        intro x hx
        rw [hx]; exact he
      · rintro ⟨K,hK,ht⟩
        have closed (x : Label k) : IsClosed (pin b p x) :=
          closedImp _ (isClosed_eq continuous_id continuous_const)
        obtain ⟨f,_,hf⟩ := assemble a hd (mul_zero _) hK closed ht
        exact ⟨f,hf⟩
  · intro n
    refine ⟨?_, diameter_vertices n k⟩
    constructor
    · rintro ⟨f,hf,hc,hi,he⟩
      let i : Fin k := ⟨0,by omega⟩
      let j : Fin k := ⟨1,by omega⟩
      have hij : i ≠ j := by simp [i,j]
      let x : Label k := ((i,j),⟨0,by simp⟩)
      let y : Label k := ((i,j),⟨1,by simp⟩)
      have hxy : dist (bary x) (bary y) = 1 := by
        refine le_antisymm (bary_le x y) ?_
        simpa [bary, x, y, hij, Real.dist_eq] using dist_le_pi_dist (bary x) (bary y) i
      refine ⟨by simpa [hxy] using (he x y rfl).1.2, ?_⟩
      exact sample (f := f) (d := chord ℓ)
        ⟨hc,hi,fun u v h => (he u v h).2⟩ hf (fun _ => mem_univ _)
    · rintro ⟨hbound,ht⟩
      have cont : Continuous (chord ℓ) := by unfold chord; fun_prop
      obtain ⟨f,hf,hc,hi,he⟩ := assemble a cont (by simp [chord])
        (compactCP n) (fun _ => isClosed_univ) ht
      refine ⟨f,hf,hc,hi,fun x y h => ⟨⟨mul_nonneg hℓ.le dist_nonneg, ?_⟩,he x y h⟩⟩
      exact (mul_le_of_le_one_right hℓ.le (bary_le x y)).trans hbound

