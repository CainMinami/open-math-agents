import OMAStatements.S_mo_316415_c2

open MvPolynomial MeasureTheory Metric Filter Topology
open scoped Pointwise
open OMA.S_mo_316415_c2

noncomputable section
namespace RootCount

variable {d m : ℕ}
abbrev R (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev E (d : ℕ) := Fin d →₀ ℕ

-- 先固定商代数一组基的提升，记录所用的有限支撑。
lemma representatives (I : Ideal (R d)) [Module.Finite ℂ (R d ⧸ I)] :
    ∃ B : Finset (E d), ∀ f : R d, ∃ g : R d, g.support ⊆ B ∧ f - g ∈ I := by
  classical
  let b := Module.finBasis ℂ (R d ⧸ I)
  let π := Ideal.Quotient.mkₐ ℂ I
  have h (i) : ∃ g : R d, π g = b i := Ideal.Quotient.mk_surjective (b i)
  choose g hg using h
  refine ⟨Finset.univ.biUnion fun i => (g i).support, fun f =>
    ⟨∑ i, b.repr (π f) i • g i, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp (support_sum ha)
    exact Finset.mem_biUnion.mpr ⟨i, hi, support_smul hai⟩
  · apply Ideal.Quotient.eq.mp
    change π f = π _
    simp only [map_sum, map_smul, hg, b.sum_repr]

-- 逐次用原方程展开余项。模 I^(k+1) 时只需 k 次支撑集加法。
lemma representatives_pow (p : Fin m → R d) (A B : Finset (E d))
    (hA : ∀ i, (p i).support ⊆ A) (hz : 0 ∈ A)
    (hB : ∀ f : R d, ∃ g : R d, g.support ⊆ B ∧ f - g ∈ Ideal.span (Set.range p))
    (k : ℕ) (f : R d) :
    ∃ g : R d, g.support ⊆ B + k • A ∧ f - g ∈ Ideal.span (Set.range p) ^ (k+1) := by
  classical
  induction k generalizing f with
  | zero => simpa using hB f
  | succ k ih =>
    obtain ⟨g, hg, hfg⟩ := hB f
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hfg
    choose r hr he using fun i => ih (c i)
    refine ⟨g + ∑ i, r i * p i, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp (support_add ha) with h | h
      · have h0 : (0 : E d) ∈ (k+1) • A := by
          exact Finset.zero_mem_nsmul hz
        simpa using Finset.add_mem_add (hg h) h0
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (support_sum h)
        rw [succ_nsmul, ← add_assoc]
        exact Finset.add_subset_add (hr i) (hA i) (support_mul _ _ hi)
    · rw [← sub_sub, ← hc, ← Finset.sum_sub_distrib, pow_succ]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul]
      exact Ideal.mul_mem_mul (he i) (Ideal.subset_span (Set.mem_range_self i))

def shift (x : Fin d → ℂ) : R d →ₐ[ℂ] R d := aeval fun i => X i + C (x i)

lemma shift_inv (x : Fin d → ℂ) (f : R d) : shift x (shift (-x) f) = f := by
  have h : (shift x).comp (shift (-x)) = AlgHom.id ℂ (R d) := by
    ext i
    simp [shift, algebraMap_eq]
  exact DFunLike.congr_fun h f

def pointIdeal (x : Fin d → ℂ) : Ideal (R d) := RingHom.ker (eval x)

lemma shift_order (x : Fin d → ℂ) (k : ℕ) {f : R d} (hf : f ∈ pointIdeal x ^ k) :
    ∀ a ∈ (shift x f).support, k ≤ a.degree := by
  induction k generalizing f with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro g hg q hq a ha
      rw [map_mul] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h : (constantCoeff : R d →+* ℂ).comp (shift x).toRingHom = eval x := by
          apply MvPolynomial.ringHom_ext <;> intro i <;> simp [shift, algebraMap_eq]
        apply mem_support_iff.mp hc
        rw [← constantCoeff_eq]
        exact (DFunLike.congr_fun h q).trans (show eval x q = 0 from hq)
      rw [map_add]
      exact Nat.add_le_add (ih hg b hb) (Nat.one_le_iff_ne_zero.mpr
        (mt (Finsupp.degree_eq_zero_iff c).mp hc0))
    · intro f g hf hg a ha
      rw [map_add] at ha
      exact (Finset.mem_union.mp (support_add ha)).elim (hf a) (hg a)

lemma coprime (x y : Fin d → ℂ) (hne : x ≠ y) :
    IsCoprime (pointIdeal x) (pointIdeal y) := by
  have maxI (z : Fin d → ℂ) : (pointIdeal z).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (eval z) (fun r => ⟨C r, by simp⟩)
  have := maxI x
  have := maxI y
  apply Ideal.isCoprime_of_isMaximal
  intro h
  apply hne
  funext i
  have he : X i - C (x i) ∈ pointIdeal x := by
    change eval x _ = 0
    simp
  rw [h] at he
  change eval y _ = 0 at he
  simpa [sub_eq_zero, eq_comm] using he

-- 中国剩余定理使各根处的截断 Taylor 系数可以独立指定。
lemma count_jets (S : Finset (Fin d → ℂ)) (T : Finset (E d)) (k : ℕ)
    (hT : ∀ f : R d, ∃ g : R d, g.support ⊆ T ∧
      ∀ x ∈ S, f - g ∈ pointIdeal x ^ (k+1))
    {J : Type} [Fintype J] (a : J → E d) (ha : Function.Injective a)
    (hd : ∀ j, (a j).degree ≤ k) :
    S.card * Fintype.card J ≤ T.card := by
  classical
  let L : R d →ₗ[ℂ] (S × J → ℂ) := LinearMap.pi fun z =>
    (lcoeff ℂ (a z.2)).comp (shift z.1.val).toLinearMap
  let v : T → (S × J → ℂ) := fun t => L (monomial t.val 1)
  suffices h : Submodule.span ℂ (Set.range v) = ⊤ by
    simpa [Module.finrank_pi] using finrank_le_of_span_eq_top h
  refine top_unique fun w _ => ?_
  let q : S → R d := fun x =>
    shift (-x.val) (∑ j, monomial (a j) (w (x,j)))
  let I : S → Ideal (R d) := fun x => pointIdeal x.val ^ (k+1)
  have hI : Pairwise (Function.onFun IsCoprime I) :=
    fun x y h => (coprime x.val y.val (fun e => h (Subtype.ext e))).pow
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal hI q
  obtain ⟨g, hg, hfg⟩ := hT f
  have hgw : L g = w := by
    funext ⟨x,j⟩
    have hm : g - q x ∈ pointIdeal x.val ^ (k+1) := by
      simpa using (I x).sub_mem (hf x) (hfg x.val x.property)
    have he : coeff (a j) (shift x.val (g - q x)) = 0 := by
      apply notMem_support_iff.mp
      intro h
      exact Nat.not_succ_le_self k ((shift_order _ _ hm _ h).trans (hd j))
    change coeff (a j) (shift x.val g) = _
    rw [map_sub, coeff_sub, sub_eq_zero] at he
    rw [he]
    simp [q, shift_inv, coeff_sum, coeff_monomial, ha.eq_iff]
  rw [← hgw, g.as_sum, map_sum]
  apply Submodule.sum_mem
  intro b hb
  have hv : v ⟨b, hg hb⟩ ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span (Set.mem_range_self _)
  simpa [v, ← map_smul, smul_monomial] using
    (Submodule.span ℂ (Set.range v)).smul_mem (coeff b g) hv

lemma count_monomials (S : Finset (Fin d → ℂ)) (T : Finset (E d)) (k : ℕ)
    (hT : ∀ f : R d, ∃ g : R d, g.support ⊆ T ∧
      ∀ x ∈ S, f - g ∈ pointIdeal x ^ (k+1)) :
    S.card * k ^ d ≤ d.factorial * T.card := by
  let U := (Finset.univ : Finset (Option (Fin d))).finsuppAntidiag k
  let a : U → E d := fun t => t.val.some
  have e (t : U) : t.val none + (a t).degree = k := by
    have h := (Finset.mem_finsuppAntidiag.mp t.property).1
    rw [Fintype.sum_option] at h
    simpa [a, Finsupp.degree_eq_sum, Finsupp.some_apply] using h
  have ha : Function.Injective a := by
    intro t u h
    apply Subtype.ext
    ext i
    cases i with
    | some i => exact DFunLike.congr_fun h i
    | none =>
      have ht := e t
      rw [h, ← e u] at ht
      exact Nat.add_right_cancel ht
  have bound := count_jets S T k hT a ha (fun t => (Nat.le_add_left _ _).trans_eq (e t))
  have hu : Fintype.card U = (k+d).choose d := by
    rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    rw [show d+1+k-1 = k+d by omega, Nat.choose_symm_of_eq_add (by rfl : k + d = k + d)]
  have hk : k ^ d ≤ d.factorial * Fintype.card U := by
    rw [hu, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_succ_le_ascFactorial _ _)
  calc
    _ ≤ S.card * (d.factorial * Fintype.card U) := Nat.mul_le_mul_left _ hk
    _ = d.factorial * (S.card * Fintype.card U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

-- 每个格点对应一个边长 1/k 的半开立方体。
def cell (k : ℕ) (a : E d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ico ((a i : ℝ) / k) (((a i : ℝ) + 1) / k)

lemma cell_volume (k : ℕ) (hk : 0 < k) (T : Finset (E d)) :
    volume.real (⋃ a ∈ T, cell k a) = (T.card : ℝ) / (k : ℝ) ^ d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (T : Set (E d)).PairwiseDisjoint (cell k) := by
    rw [Set.pairwiseDisjoint_iff]
    rintro a _ b _ ⟨x, ha, hb⟩
    ext i
    have ha' := ha i (Set.mem_univ i)
    have hb' := hb i (Set.mem_univ i)
    have hab : a i < b i + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hk').mp (ha'.1.trans_lt hb'.2)
    have hba : b i < a i + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hk').mp (hb'.1.trans_lt ha'.2)
    omega
  have hm (a : E d) : MeasurableSet (cell k a) :=
    MeasurableSet.pi (Set.countable_univ) fun _ _ => measurableSet_Ico
  have hv (a : E d) : volume.real (cell k a) = (1 / (k : ℝ)) ^ d := by
    unfold cell Measure.real
    rw [Real.volume_pi_Ico_toReal (by
      intro i
      exact div_le_div_of_nonneg_right (by simp) hk'.le)]
    simp [← sub_div]
  have hfin (a : E d) : volume (cell k a) ≠ ⊤ := by
    unfold cell
    rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  rw [measureReal_biUnion_finset hd (fun a _ => hm a) (fun a _ => hfin a)]
  simp [hv, div_eq_mul_inv]

lemma avg_mem (A : Finset (E d)) {k : ℕ} (hk : 0 < k) {a : E d} (ha : a ∈ k • A) :
    (fun i => (a i : ℝ) / k) ∈ convexHull ℝ (exponent '' (A : Set (E d))) := by
  obtain ⟨f, rfl⟩ := Finset.mem_nsmul.mp ha
  rw [List.sum_ofFn]
  have he : (fun i => (((∑ j, (f j).val) i : ℕ) : ℝ) / k) =
      ∑ j, (1 / (k : ℝ)) • exponent (f j).val := by
    funext i
    simp [Finsupp.finsetSum_apply, Finset.sum_apply, exponent, div_eq_mul_inv,
      Finset.mul_sum, mul_comm]
  rw [he]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ ?_
  · simp [hk.ne']
  · exact fun j _ => subset_convexHull ℝ _ ⟨(f j).val, (f j).property, rfl⟩

lemma cell_subset (A B : Finset (E d)) {k : ℕ} (hk : 0 < k) :
    (⋃ a ∈ B + k • A, cell k a) ⊆
      cthickening (((B.sup Finsupp.degree : ℕ) + 1 : ℝ) / k)
        (convexHull ℝ (exponent '' (A : Set (E d)))) := by
  intro x hx
  obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
  obtain ⟨ht, hxt⟩ := Set.mem_iUnion.mp hxt
  obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_add.mp ht
  apply mem_cthickening_of_dist_le _ _ _ _ (avg_mem A hk ha)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hx' := hxt i (Set.mem_univ i)
  rw [Real.dist_eq, abs_le]
  have hb' : (b i : ℝ) ≤ B.sup Finsupp.degree := by
    exact_mod_cast (Finsupp.le_degree i b).trans (Finset.le_sup hb)
  have hlo := hx'.1
  have hhi := hx'.2
  simp only [Finsupp.add_apply, Nat.cast_add, add_div] at hlo hhi ⊢
  have h1 := div_le_div_of_nonneg_right hb' (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 : (0 : ℝ) ≤ b i / (k : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  constructor <;> linarith

lemma volume_bound (A B : Finset (E d)) (N : ℕ)
    (h : ∀ k : ℕ, N * k ^ d ≤ d.factorial * (B + k • A).card) :
    (N : ℝ) ≤ (d.factorial : ℝ) *
      volume.real (convexHull ℝ (exponent '' (A : Set (E d)))) := by
  let P := convexHull ℝ (exponent '' (A : Set (E d)))
  have hc : IsCompact P := ((A.finite_toSet.image exponent).isCompact_convexHull ℝ)
  let C : ℝ := (B.sup Finsupp.degree : ℕ) + 1
  have lim : Tendsto (fun k : ℕ => volume.real (cthickening (C / k) P))
      atTop (𝓝 (volume.real P)) :=
    (ENNReal.tendsto_toReal hc.measure_lt_top.ne).comp
      ((tendsto_measure_cthickening_of_isCompact hc).comp
        (tendsto_const_div_atTop_nhds_zero_nat C))
  apply ge_of_tendsto (lim.const_mul (d.factorial : ℝ))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hh := measureReal_mono (μ := volume) (cell_subset A B hk)
    (hc.cthickening.measure_lt_top.ne)
  rw [cell_volume k hk] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast h k

-- 对任意有限根集应用体积界，同时推出整个根集有限。
lemma finite_count {Z : Set (Fin d → ℂ)} {V : ℝ}
    (h : ∀ S : Finset (Fin d → ℂ), (S : Set (Fin d → ℂ)) ⊆ Z → (S.card : ℝ) ≤ V) :
    Z.Finite ∧ (Z.ncard : ℝ) ≤ V := by
  have h' (s : Set (Fin d → ℂ)) (hs : s ⊆ Z) (hf : s.Finite) : (s.ncard : ℝ) ≤ V := by
    rw [Set.ncard_eq_toFinset_card s hf]
    exact h _ (by simpa using hs)
  have hf : Z.Finite := by
    by_contra hZ
    obtain ⟨n, hn⟩ := exists_nat_gt V
    obtain ⟨s, hs, hf, he⟩ := Set.Infinite.exists_subset_ncard_eq hZ n
    exact hn.not_ge (he ▸ h' s hs hf)
  exact ⟨hf, h' Z (Set.Subset.refl Z) hf⟩

end RootCount

open RootCount

theorem OMA.solution : type_of% @OMA.S_mo_316415_c2.main := by
  classical
  intro d m _ p hfin A P Z
  obtain ⟨B, hB⟩ := representatives (Ideal.span (Set.range p))
  have hA (i : Fin m) : (p i).support ⊆ A := by
    intro a ha
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
  have hz : 0 ∈ A := Finset.mem_insert_self _ _
  apply finite_count
  intro S hS
  apply volume_bound A B
  intro k
  apply count_monomials
  intro f
  obtain ⟨g, hg, he⟩ := representatives_pow p A B hA hz hB k f
  refine ⟨g, hg, fun x hx => ?_⟩
  have hI : Ideal.span (Set.range p) ≤ pointIdeal x := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hS hx i
  exact Ideal.pow_right_mono hI _ he

end
