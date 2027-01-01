import OMAStatements.S_mo_430231_c2

open Set OMA.S_mo_430231_c2
namespace WeightProof
variable {ι : Type} [Fintype ι]

private lemma represent (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ w : ι → ℝ, ∀ x, L x = w ⬝ᵥ x := by
  classical
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  refine ⟨fun i => L (e i), fun x => ?_⟩
  have he : ∑ i, x i • e i = x := by
    ext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  calc
    L x = L (∑ i, x i • e i) := congrArg L he.symm
    _ = _ := by simp [dotProduct, map_sum, mul_comm]

private lemma bound {a q : ι → ℝ} (ha : 0 ≤ a) (haq : a ≤ q) (x : ι → ℝ) :
    a ⬝ᵥ x ≤ q ⬝ᵥ (x ⊔ 0) := by
  exact (dotProduct_le_dotProduct_of_nonneg_left le_sup_left ha).trans
    (dotProduct_le_dotProduct_of_nonneg_right haq le_sup_right)

private lemma attain {p : ι → ℝ} (hp : 0 ≤ p) (x : ι → ℝ) :
    ∃ a, 0 ≤ a ∧ a ≤ p ∧ a ⬝ᵥ x = p ⬝ᵥ (x ⊔ 0) := by
  refine ⟨fun i => if 0 ≤ x i then p i else 0, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only [Pi.zero_apply]
    split <;> [exact hp i; exact le_rfl]
  · dsimp only [Pi.zero_apply]
    split <;> [exact le_rfl; exact hp i]
  · apply Finset.sum_congr rfl
    intro i _
    change (if 0 ≤ x i then p i else 0) * x i = p i * max (x i) 0
    split
    · rename_i h
      rw [max_eq_left h]
    · rename_i h
      rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero]

/- 分离严格上图和线性函数在凸锥上的图，找出同时适用于所有向量的子权重。 -/
private lemma extractPart (K : Set (ι → ℝ)) (hc : Convex ℝ K) (hz : 0 ∈ K)
    (a q : ι → ℝ) (hq : 0 ≤ q)
    (h : ∀ x ∈ K, a ⬝ᵥ x ≤ q ⬝ᵥ (x ⊔ 0)) :
    ∃ b, 0 ≤ b ∧ b ≤ q ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ b ⬝ᵥ x := by
  classical
  let U : Set ((ι → ℝ) × ℝ) := {z | q ⬝ᵥ (z.1 ⊔ 0) < z.2}
  let T : Set ((ι → ℝ) × ℝ) := {z | z.1 ∈ K ∧ z.2 = a ⬝ᵥ z.1}
  have ho : IsOpen U := by
    apply isOpen_lt _ continuous_snd
    unfold dotProduct
    simp only [Pi.sup_apply, Pi.zero_apply]
    fun_prop
  have hu : Convex ℝ U := by
    rintro ⟨x,r⟩ hx ⟨y,t⟩ hy c d hc' hd hcd
    change q ⬝ᵥ (x ⊔ 0) < r at hx
    change q ⬝ᵥ (y ⊔ 0) < t at hy
    change q ⬝ᵥ ((c • x + d • y) ⊔ 0) < c * r + d * t
    have hm : (c • x + d • y) ⊔ 0 ≤ c • (x ⊔ 0) + d • (y ⊔ 0) := by
      apply sup_le
      · exact add_le_add (smul_le_smul_of_nonneg_left le_sup_left hc')
          (smul_le_smul_of_nonneg_left le_sup_left hd)
      · exact add_nonneg (smul_nonneg hc' le_sup_right) (smul_nonneg hd le_sup_right)
    apply lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_left hm hq)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rcases hc'.eq_or_lt with hzero | hpos
    · subst c
      simp only [zero_add] at hcd
      subst d
      simpa using hy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hpos)
      (mul_le_mul_of_nonneg_left hy.le hd)
  have ht : Convex ℝ T := by
    rintro ⟨x,r⟩ ⟨hx,hr⟩ ⟨y,t⟩ ⟨hy,ht⟩ c d h1 h2 h3
    refine ⟨hc hx hy h1 h2 h3, ?_⟩
    change r = a ⬝ᵥ x at hr
    change t = a ⬝ᵥ y at ht
    change c • r + d • t = a ⬝ᵥ (c • x + d • y)
    rw [hr, ht, dotProduct_add, dotProduct_smul, dotProduct_smul]
  have hd : Disjoint U T := by
    apply Set.disjoint_left.mpr
    intro z hz he
    exact (not_lt_of_ge (he.2.le.trans (h z.1 he.1))) hz
  obtain ⟨L,u,hl,hr⟩ := geometric_hahn_banach_open hu ho ht hd
  have hu0 : u ≤ 0 := by
    simpa using hr 0 ⟨hz, by simp⟩
  let d := -L (0,1)
  have dp : 0 < d := neg_pos.mpr ((hl (0,1) (by simp [U])).trans_le hu0)
  let B : (ι → ℝ) →ₗ[ℝ] ℝ := d⁻¹ • (L.toLinearMap.comp (LinearMap.inl ℝ _ _))
  have formula (x : ι → ℝ) (r : ℝ) : L (x,r) = d * (B x - r) := by
    have he : (x,r) = (x,(0:ℝ)) + r • ((0 : ι → ℝ),(1:ℝ)) := by simp
    rw [he, map_add, map_smul, smul_eq_mul]
    change L (x,0) + r * L (0,1) = d * (d⁻¹ * L (x,0) - r)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ dp.ne', one_mul]
    dsimp [d]
    ring
  have hu1 : 0 ≤ u := by
    by_contra! hn
    have hl' := hl (0,-u / d) (by simpa [U] using div_pos (neg_pos.mpr hn) dp)
    rw [formula, map_zero, zero_sub, mul_neg, mul_div_cancel₀ _ dp.ne', neg_neg] at hl'
    exact lt_irrefl _ hl'
  obtain ⟨b,hb⟩ := represent B
  have dom (x : ι → ℝ) : b ⬝ᵥ x ≤ q ⬝ᵥ (x ⊔ 0) := by
    rw [← hb]
    by_contra! hn
    have hl' := (hl (x,B x) hn).trans_le hu0
    rw [formula, sub_self, mul_zero] at hl'
    exact lt_irrefl _ hl'
  have bounds (i : ι) : 0 ≤ b i ∧ b i ≤ q i := by
    let e : ι → ℝ := Pi.single i 1
    have ep : 0 ≤ e := by intro j; simp [e, Pi.single_apply]; split <;> norm_num
    have h1 := dom (-e)
    have h2 := dom e
    rw [sup_eq_right.mpr (neg_nonpos.mpr ep), dotProduct_neg, dotProduct_zero] at h1
    rw [sup_eq_left.mpr ep] at h2
    simp [e, dotProduct_single] at h1 h2
    exact ⟨h1,h2⟩
  refine ⟨b, fun i => (bounds i).1, fun i => (bounds i).2, fun x hx => ?_⟩
  have hh := hu1.trans (hr (x,a ⬝ᵥ x) ⟨hx,rfl⟩)
  rw [formula, hb] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh dp)

variable {n : ℕ}
private def evalOn (s : Finset (Point n)) (g : F n) : s → ℝ := fun i => g i.val

private lemma testsGood (s : Finset (Point n)) (R : (s → ℝ) → (s → ℝ) → Prop)
    (m : Matching s R) : Good n {g | ∀ p q, R p q → p ⬝ᵥ evalOn s g ≤ q ⬝ᵥ evalOn s g} where
  closed := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le ?_ ?_ <;> unfold dotProduct evalOn <;> fun_prop
  const c := by
    intro p q h
    simp only [evalOn, dotProduct, ← Finset.sum_mul, m.mass p q h, le_refl]
  coord j := fun p q h => m.moment p q h j
  add g hg k hk := by
    intro p q h
    change p ⬝ᵥ (evalOn s g + evalOn s k) ≤ q ⬝ᵥ (evalOn s g + evalOn s k)
    rw [dotProduct_add, dotProduct_add]
    exact add_le_add (hg p q h) (hk p q h)
  scale c hc g hg := by
    intro p q h
    change p ⬝ᵥ (c • evalOn s g) ≤ q ⬝ᵥ (c • evalOn s g)
    rw [dotProduct_smul, dotProduct_smul]
    exact mul_le_mul_of_nonneg_left (hg p q h) hc
  pos g hg := by
    intro p q h
    obtain ⟨a,ha,hap,he⟩ := attain (m.nonneg p q h).1 (evalOn s g)
    obtain ⟨b,hb,hab⟩ := m.part p q h a ha hap
    exact he.ge.trans ((hg a b hab).trans (bound (m.nonneg _ _ hab).2 hb _))

private def dominates (K : Set (ι → ℝ)) (p q : ι → ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ ∀ x ∈ K, p ⬝ᵥ x ≤ q ⬝ᵥ x

private lemma matchingImage (s : Finset (Point n)) {S : Set (F n)} (hs : Good n S)
    (hc : Convex ℝ (evalOn s '' S)) : Matching s (dominates (evalOn s '' S)) where
  nonneg _ _ h := ⟨h.1,h.2.1⟩
  mass p q h := by
    have aux (c : ℝ) := h.2.2 _ (mem_image_of_mem (evalOn s) (hs.const c))
    have h1 := aux 1
    have h2 := aux (-1)
    simp [dotProduct, evalOn] at h1 h2
    exact le_antisymm h1 h2
  moment p q h j := h.2.2 _ (mem_image_of_mem (evalOn s) (hs.coord j))
  part p q h a ha hap := by
    have hz : 0 ∈ evalOn s '' S := ⟨_, hs.const 0, rfl⟩
    obtain ⟨b,hb,hbq,hab⟩ := extractPart _ hc hz a q h.2.1 (by
      rintro _ ⟨g,hg,rfl⟩
      exact (bound ha hap _).trans (h.2.2 _ (mem_image_of_mem (evalOn s) (hs.pos g hg))))
    exact ⟨b,hbq,ha,hb,hab⟩

private lemma separate (K : Set (ι → ℝ)) (hc : Convex ℝ K) (hz : 0 ∈ K)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (y : ι → ℝ) (hy : y ∉ closure K) :
    ∃ p q, dominates K p q ∧ q ⬝ᵥ y < p ⬝ᵥ y := by
  obtain ⟨L,u,hl,hr⟩ := geometric_hahn_banach_point_closed hc.closure isClosed_closure hy
  have hu : u < 0 := by simpa using hr 0 (subset_closure hz)
  have hn (x) (hx : x ∈ K) : 0 ≤ L x := by
    by_contra! hneg
    have hh := hr _ (subset_closure (hs (u / L x) (div_pos_of_neg_of_neg hu hneg).le x hx))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at hh
    exact lt_irrefl _ hh
  obtain ⟨w, hw⟩ := represent L.toLinearMap
  let p := (-w) ⊔ 0
  let q := w ⊔ 0
  have eq (x) : L x = q ⬝ᵥ x - p ⬝ᵥ x := by
    have e : q - p = w := by
      ext i
      change max (w i) 0 - max (-w i) 0 = w i
      rcases le_total 0 (w i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [← sub_dotProduct, e]
    exact hw x
  refine ⟨p,q,⟨le_sup_right, le_sup_right, fun x hx => ?_⟩, ?_⟩
  · exact sub_nonneg.mp ((hn x hx).trans_eq (eq x))
  · exact sub_neg.mp ((eq y).symm.trans_lt (hl.trans hu))

end WeightProof
open WeightProof

theorem OMA.solution : type_of% @OMA.S_mo_430231_c2.main := by
  intro n f
  constructor
  · intro h s R m
    exact h _ (testsGood s R m)
  intro h S hs
  by_contra hf
  obtain ⟨s,U,hU,hsub⟩ := isOpen_pi_iff.mp hs.closed.isOpen_compl f hf
  let K := evalOn s '' S
  have hnot : evalOn s f ∉ closure K := by
    let V : Set (s → ℝ) := Set.univ.pi (fun i : s => U i.val)
    have ho : IsOpen V := isOpen_set_pi Set.finite_univ (fun i _ => (hU _ i.property).1)
    have hm : evalOn s f ∈ V := fun i _ => (hU _ i.property).2
    intro he
    obtain ⟨_,hv,g,hg,rfl⟩ := mem_closure_iff.mp he V ho hm
    exact hsub (show g ∈ (s : Set (Point n)).pi U from
      fun x hx => hv ⟨x,hx⟩ trivial) hg
  have hc : Convex ℝ K := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨k,hk,rfl⟩ a b ha hb _
    exact ⟨_, hs.add _ (hs.scale a ha g hg) _ (hs.scale b hb k hk), rfl⟩
  have hz : 0 ∈ K := ⟨_,hs.const 0,rfl⟩
  have scale : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K := by
    rintro c hc' _ ⟨g,hg,rfl⟩
    exact ⟨_,hs.scale c hc' g hg,rfl⟩
  obtain ⟨p,q,hpq,hl⟩ := separate K hc hz scale _ hnot
  exact (not_lt_of_ge (h s _ (matchingImage s hs hc) p q hpq)) hl
