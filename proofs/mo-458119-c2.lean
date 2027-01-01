import OMAStatements.S_mo_458119_c2

open Matrix Filter Topology OMA.S_mo_458119_c2

namespace FractionalCuts
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def rows (g : Network V E) : Index V E → E → Bool
  | .inl a, e => decide (e = a)
  | .inr (.inl a), e => decide (e = a)
  | .inr (.inr q), e => decide (q (g.a e) ≠ q (g.b e))

def enabled : Index V E → Bool
  | .inr (.inr q) => decide (∃ u v, q u ≠ q v)
  | _ => true

def target (k : ℝ) (c : E → ℝ) (i : Index V E) :=
  if enabled i then rhs k c i else 0

omit [DecidableEq V] in
lemma encode (g : Network V E) (k : ℝ) (c x : E → ℝ) :
    feasible g k c x ↔ ∀ i, target k c i ≤ (table (rows g) *ᵥ x) i := by
  have low (a : E) : (table (rows g) *ᵥ x) (.inl a) = x a := by
    simp [mulVec, dotProduct, table, rows, signRow, ite_mul]
  have high (a : E) : (table (rows g) *ᵥ x) (.inr (.inl a)) = -x a := by
    simp [mulVec, dotProduct, table, rows, signRow, ite_mul]
  have cross (q : V → Bool) : (table (rows g) *ᵥ x) (.inr (.inr q)) = cut g x q := by
    simp [mulVec, dotProduct, table, rows, signRow, ite_mul, cut]
  constructor
  · rintro ⟨b, h⟩ (a | a | q)
    · simpa [low, target, enabled, rhs] using (b a).1
    · simpa [high, target, enabled, rhs] using (b a).2
    · rw [cross]
      by_cases hn : ∃ u v, q u ≠ q v
      · simpa [target, enabled, rhs, hn] using h q hn
      · simp [target, enabled, hn]
        exact Finset.sum_nonneg fun e _ => by split <;> simp [(b e).1]
  · intro h
    constructor
    · intro a
      exact ⟨by simpa [low, target, enabled, rhs] using h (.inl a),
        by simpa [high, target, enabled, rhs] using h (.inr (.inl a))⟩
    · intro q hn
      simpa [cross, target, enabled, rhs, hn] using h (.inr (.inr q))

omit [DecidableEq E] in
lemma rigid {I : Type} [Fintype I] (A : Matrix I E ℝ) (b : I → ℝ)
    (hc : IsCompact {x | ∀ i, b i ≤ (A *ᵥ x) i})
    (hn : Set.Nonempty {x | ∀ i, b i ≤ (A *ᵥ x) i}) :
    ∃ x, (∀ i, b i ≤ (A *ᵥ x) i) ∧
      (∀ y, (∀ i, b i ≤ (A *ᵥ y) i) → cost x ≤ cost y) ∧
      ∀ d, (∀ i, b i = (A *ᵥ x) i → (A *ᵥ d) i = 0) → d = 0 := by
  have cc : Continuous (cost (E := E)) := by unfold cost; fun_prop
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hn cc.continuousOn
  obtain ⟨x, ⟨hx, he⟩, hmax⟩ :=
    (hc.inter_right (isClosed_eq cc (continuous_const (y := cost z)))).exists_isMaxOn
      ⟨z, hz, rfl⟩ (continuous_id.dotProduct continuous_id).continuousOn
  change cost x = cost z at he
  change ∀ i, b i ≤ (A *ᵥ x) i at hx
  refine ⟨x, hx, fun y hy => he.le.trans (hmin hy), ?_⟩
  intro d hd
  have near (v : E → ℝ) (hv : ∀ i, b i = (A *ᵥ x) i → (A *ᵥ v) i = 0) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, b i ≤ (A *ᵥ (x + t • v)) i := by
    refine eventually_all.mpr fun i => ?_
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hx i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by simp [hv i hi, hi]
    · have ht : Continuous (fun t : ℝ => (A *ᵥ x) i + t * (A *ᵥ v) i) := by fun_prop
      exact (ht.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hi))).mono
        fun _ h => le_of_lt h
  obtain ⟨t, ⟨hp, hm⟩, ht⟩ := ((near d hd |>.and
    (near (-d) (fun i hi => by simp [mulVec_neg, hd i hi]))).and
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  change 0 < t at ht
  rw [smul_neg, ← sub_eq_add_neg] at hm
  let w := t • d
  have cp : cost z ≤ cost (x + w) := hmin hp
  have cm : cost z ≤ cost (x - w) := hmin hm
  have sum : cost (x + w) + cost (x - w) = 2 * cost x := by
    simp [cost, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have p : (x + w) ⬝ᵥ (x + w) ≤ x ⬝ᵥ x :=
    hmax (show x + w ∈ _ ∩ {y | cost y = cost z} from ⟨hp, by change cost (x+w) = cost z; linarith⟩)
  have m : (x - w) ⬝ᵥ (x - w) ≤ x ⬝ᵥ x :=
    hmax (show x - w ∈ _ ∩ {y | cost y = cost z} from ⟨hm, by change cost (x-w) = cost z; linarith⟩)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at p m
  have hw : w ⬝ᵥ w = 0 := by
    have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    linarith
  exact (smul_eq_zero.mp (dotProduct_self_eq_zero.mp hw)).resolve_left ht.ne'

lemma recover {I : Type} [Fintype I] (A : Matrix I E ℝ) (x : E → ℝ)
    (h : ∀ d, A *ᵥ d = 0 → d = 0) :
    (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = x := by
  have inj : Function.Injective (Aᵀ * A).mulVec := by
    intro u v huv
    have hz : (Aᵀ * A) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    apply sub_eq_zero.mp
    apply h
    apply dotProduct_self_eq_zero.mp
    rw [← vecMul_transpose A (u - v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hz, dotProduct_zero]
  have hu := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)
  rw [mulVec_mulVec x, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

lemma complete (g : Network V E) (k : ℝ) (c y : E → ℝ) (hy : feasible g k c y) :
    ∃ x ∈ candidates g k c, ∀ z, feasible g k c z → cost x ≤ cost z := by
  classical
  let A := table (rows g)
  let b : Index V E → ℝ := target k c
  have hc : IsCompact {x | ∀ i, b i ≤ (A *ᵥ x) i} := by
    apply (isCompact_Icc (a := (0 : E → ℝ)) (b := c)).of_isClosed_subset
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_le continuous_const
        ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))
    · intro x hx
      have hb := ((encode g k c x).mpr hx).1
      exact ⟨fun e => (hb e).1, fun e => (hb e).2⟩
  obtain ⟨x, hx, hmin, hr⟩ := rigid A b hc ⟨y, (encode g k c y).mp hy⟩
  let tight := fun i => b i = (A *ᵥ x) i
  let p := fun i e => if tight i then rows g i e else false
  let s := fun i => if tight i then enabled i else false
  have mask (v : E → ℝ) (i : Index V E) :
      (table p *ᵥ v) i = if tight i then (A *ᵥ v) i else 0 := by
    by_cases hi : tight i <;> simp [mulVec, dotProduct, p, hi, table, A]
  have unique : ∀ d, table p *ᵥ d = 0 → d = 0 := by
    intro d hd
    apply hr
    intro i hi
    have ht : tight i := hi
    simpa only [mask, if_pos ht, Pi.zero_apply] using congrFun hd i
  have eq : (fun i => if s i then rhs k c i else 0) = table p *ᵥ x := by
    funext i
    rw [mask]
    by_cases hi : tight i
    · rw [if_pos hi, ← (show b i = (A *ᵥ x) i from hi)]
      simp [s, hi, b, target]
    · simp [s, hi]
  have hit : sample k c p s = x := by
    unfold sample
    dsimp only
    rw [eq]
    exact recover _ x unique
  refine ⟨x, ?_, fun z hz => hmin z ((encode g k c z).mp hz)⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (encode g k c x).mpr hx⟩
  intro e
  exact Finset.mem_image.mpr ⟨(p, s, e), Finset.mem_univ _, congrFun hit e⟩

end
end FractionalCuts

theorem OMA.solution : type_of% @OMA.S_mo_458119_c2.main := by
  intro V E _ _ _ _ g k c _ hk
  classical
  have sound (x : E → ℝ) (hx : x ∈ candidates g k c) : feasible g k c x :=
    (Finset.mem_filter.mp hx).2
  constructor
  · constructor
    · rintro ⟨x, hx⟩ q hq
      have fx := sound x (Finset.mem_filter.mp hx).1
      apply (fx.2 q hq).trans
      apply Finset.sum_le_sum
      intro e _
      split
      · exact (fx.1 e).2
      · exact le_rfl
    · intro h
      obtain ⟨x, hx, _⟩ := FractionalCuts.complete g k c c ⟨fun e => ⟨hk e, le_rfl⟩, h⟩
      obtain ⟨z, hz, hm⟩ := Finset.exists_min_image (candidates g k c) cost ⟨x, hx⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, hm⟩⟩
  · intro x hx
    obtain ⟨h, hm⟩ := Finset.mem_filter.mp hx
    refine ⟨sound x h, ?_⟩
    intro y hy
    obtain ⟨z, hz, hmin⟩ := FractionalCuts.complete g k c y hy
    exact (hm z hz).trans (hmin y hy)
