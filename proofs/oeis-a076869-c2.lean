import OMAStatements.S_oeis_a076869_c2
import Mathlib


namespace A76869
open OMA.S_oeis_a076869_c2 MeasureTheory
open scoped Pointwise RealInnerProductSpace

abbrev E4 := EuclideanSpace ℝ (Fin 4)
noncomputable abbrev mu : Measure S3 := (volume : Measure E4).toSphere

noncomputable def act (L : E4 ≃ₗᵢ[ℝ] E4) (y : S3) : S3 := ⟨L y.1, by
  have := y.2
  simp only [mem_sphere_iff_norm, sub_zero] at this ⊢
  rw [L.norm_map, this]⟩

lemma act_cont (L : E4 ≃ₗᵢ[ℝ] E4) : Continuous (act L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

lemma act_mp (L : E4 ≃ₗᵢ[ℝ] E4) : MeasurePreserving (act L) mu mu := by
  refine ⟨(act_cont L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (act_cont L).measurable hs,
    Measure.toSphere_apply' _ ((act_cont L).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h : Set.Ioo (0 : ℝ) 1 • ((↑) '' (act L ⁻¹' s) : Set E4) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E4)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act L y, hy, rfl⟩, by simp [act]⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨act L.symm y, ?_, rfl⟩, ?_⟩
      · have : act L (act L.symm y) = y := Subtype.ext (by simp [act])
        rw [this]; exact hy
      · apply L.injective
        rw [← h]; simp [act]
  rw [h]
  exact (LinearIsometryEquiv.measurePreserving L).measure_preimage_equiv
    (f := L.toHomeomorph.toMeasurableEquiv) _

noncomputable def I (f : S3 → ℝ) : ℝ := ⨍ y, f y ∂mu

lemma I_act (L : E4 ≃ₗᵢ[ℝ] E4) (f : S3 → ℝ) : I (fun y => f (act L y)) = I f := by
  unfold I
  rw [average_eq, average_eq]
  congr 1
  have hinj : Function.Injective (act L) := fun x y h =>
    Subtype.ext (L.injective (congrArg Subtype.val h))
  exact (act_mp L).integral_comp
    ((act_cont L).isClosedEmbedding hinj).measurableEmbedding f

lemma int (f : S3 → ℝ) (hf : Continuous f) : Integrable f mu :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma I_add (f g : S3 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    I (fun y => f y + g y) = I f + I g := by
  unfold I
  rw [average_eq, average_eq, average_eq, integral_add (int f hf) (int g hg), smul_add]

lemma I_mul (c : ℝ) (f : S3 → ℝ) : I (fun y => c * f y) = c * I f := by
  unfold I
  rw [average_eq, average_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring

lemma I_one : I (fun _ => 1) = 1 := by
  unfold I
  have : NeZero mu := ⟨Measure.toSphere_ne_zero _⟩
  exact average_const mu (1 : ℝ)

lemma I_sum {ι : Type} (s : Finset ι) (f : ι → S3 → ℝ) (hf : ∀ i, Continuous (f i)) :
    I (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; have := I_mul 0 (fun _ => 1); simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [I_add _ _ (hf i) (continuous_finsetSum _ fun j _ => hf j), ih]

lemma I_odd (f : S3 → ℝ) (h : ∀ y, f (act (LinearIsometryEquiv.neg ℝ) y) = - f y) : I f = 0 := by
  have h1 := I_act (LinearIsometryEquiv.neg ℝ) f
  simp only [h] at h1
  have h2 := I_mul (-1) f
  simp only [neg_one_mul] at h2
  linarith

lemma cinner (u : E4) : Continuous (fun y : S3 => ⟪u, y.1⟫) :=
  continuous_const.inner continuous_subtype_val

lemma I_rot (L : E4 ≃ₗᵢ[ℝ] E4) (v : E4) (k : ℕ) :
    I (fun y => ⟪L v, y.1⟫ ^ k) = I (fun y => ⟪v, y.1⟫ ^ k) := by
  rw [← I_act L (fun y => ⟪L v, y.1⟫ ^ k)]
  congr 1
  funext y
  simp only [act, L.inner_map_map]

lemma I_norm (u v : E4) (h : ‖u‖ = ‖v‖) (k : ℕ) :
    I (fun y => ⟪u, y.1⟫ ^ k) = I (fun y => ⟪v, y.1⟫ ^ k) := by
  have : u = (Submodule.reflection (Submodule.span ℝ {v - u})ᗮ) v :=
    (Submodule.reflection_sub h.symm).symm
  conv_lhs => rw [this]
  exact I_rot _ v k

def V (a b c d : ℝ) : E4 := !₂[a, b, c, d]

lemma V_inner (a b c d : ℝ) (y : E4) :
    ⟪V a b c d, y⟫ = a * y 0 + b * y 1 + c * y 2 + d * y 3 := by
  simp [V, PiLp.inner_apply, Fin.sum_univ_four]; ring

lemma V_norm (a b c d : ℝ) : ‖V a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, V_inner]; simp [V]; ring

lemma y_norm (y : S3) : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
  have h := y.2
  rw [mem_sphere_iff_norm, sub_zero] at h
  have h1 : ‖y.1‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
  simpa using h1

lemma ceval (i : Fin 4) : Continuous (fun y : S3 => y.1 i) :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val

/-- moments along `V a b c d` depend on the norm only -/
lemma M_norm (a b c d a' b' c' d' : ℝ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2) (k : ℕ) :
    I (fun y => (a * y.1 0 + b * y.1 1 + c * y.1 2 + d * y.1 3) ^ k) =
    I (fun y => (a' * y.1 0 + b' * y.1 1 + c' * y.1 2 + d' * y.1 3) ^ k) := by
  have := I_norm (V a b c d) (V a' b' c' d') (by
    rw [← V_norm, ← V_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h) k
  simpa only [V_inner] using this

noncomputable def M (k : ℕ) : ℝ := I (fun y => (1 * y.1 0 + 0 * y.1 1 + 0 * y.1 2 + 0 * y.1 3) ^ k)

lemma M_gen (a b c d r : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = r ^ 2) (k : ℕ) :
    I (fun y => (a * y.1 0 + b * y.1 1 + c * y.1 2 + d * y.1 3) ^ k) = r ^ k * M k := by
  rw [M, ← I_mul, M_norm a b c d r 0 0 0 (by rw [h]; ring)]
  congr 1; funext y; rw [← mul_pow]; congr 1; ring

lemma clin (a b c d : ℝ) (k : ℕ) :
    Continuous (fun y : S3 => (a * y.1 0 + b * y.1 1 + c * y.1 2 + d * y.1 3) ^ k) := by
  have h0 := ceval 0
  have h1 := ceval 1
  have h2 := ceval 2
  have h3 := ceval 3
  fun_prop

lemma M0 : M 0 = 1 := by simp only [M, pow_zero]; exact I_one

lemma M_odd (k : ℕ) (hk : Odd k) : M k = 0 := by
  refine I_odd _ fun y => ?_
  rw [← hk.neg_pow]
  congr 1
  simp [act]

lemma M2 : M 2 = 1 / 4 := by
  let v : Fin 4 → Fin 4 → ℝ := ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]
  have h := I_sum Finset.univ (fun (i : Fin 4) (y : S3) =>
    (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 2) (fun i => clin _ _ _ _ _)
  have e : ∀ i, I (fun y => (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 2)
      = M 2 := by
    intro i
    rw [M_gen _ _ _ _ 1 (by fin_cases i <;> simp [v])]; simp
  simp only [e] at h
  have e2 : ∀ y : S3, ∑ i, (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 2
      = 1 := by
    intro y; refine Eq.trans ?_ (y_norm y); rw [Fin.sum_univ_four]; simp [v]
  simp only [e2, I_one] at h
  simp at h
  linarith

lemma M4 : M 4 = 1 / 8 := by
  let v : Fin 12 → Fin 4 → ℝ := ![![1,1,0,0], ![1,-1,0,0], ![1,0,1,0], ![1,0,-1,0],
    ![1,0,0,1], ![1,0,0,-1], ![0,1,1,0], ![0,1,-1,0], ![0,1,0,1], ![0,1,0,-1], ![0,0,1,1], ![0,0,1,-1]]
  have h := I_sum Finset.univ (fun (i : Fin 12) (y : S3) =>
    (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 4) (fun i => clin _ _ _ _ _)
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : ∀ i, I (fun y => (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 4)
      = 4 * M 4 := by
    intro i
    rw [M_gen _ _ _ _ √2 (by rw [h2]; fin_cases i <;> simp [v] <;> norm_num)]
    congr 1
    calc √2 ^ 4 = (√2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2]; norm_num
  simp only [e] at h
  have e2 : ∀ y : S3, ∑ i, (v i 0 * y.1 0 + v i 1 * y.1 1 + v i 2 * y.1 2 + v i 3 * y.1 3) ^ 4
      = 6 * 1 := by
    intro y
    have hy := y_norm y
    have : (6 : ℝ) * 1 = 6 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2) ^ 2 := by rw [hy]; norm_num
    rw [this]
    simp [Fin.sum_univ_succ, v]
    ring
  simp only [e2] at h
  rw [I_mul, I_one] at h
  simp at h
  linarith

/-! necessary conditions -/
lemma mom (t : ℕ) (X : Finset S3) (hX : IsDesign t X) (x : S3) (hx : x ∈ X) (k : ℕ) (hk : k ≤ t) :
    ∑ y ∈ X, (x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 + x.1 3 * y.1 3) ^ k = X.card * M k := by
  let p : MvPolynomial (Fin 4) ℝ := ∑ i, MvPolynomial.C (x.1 i) * MvPolynomial.X i
  have hp : p.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have he : ∀ y : S3, MvPolynomial.eval (fun i => y.1 i) (p ^ k) =
      (x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 + x.1 3 * y.1 3) ^ k := by
    intro y; simp [p, Fin.sum_univ_four]
  have h := hX (p ^ k) ((MvPolynomial.totalDegree_pow _ _).trans (by nlinarith))
  simp only [he] at h
  have h2 : ⨍ y : S3, (x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 + x.1 3 * y.1 3) ^ k ∂mu
      = 1 ^ k * M k := M_gen _ _ _ _ 1 (by rw [y_norm]; norm_num) k
  have hc : (X.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  rw [h2, one_pow, one_mul, div_eq_iff hc] at h
  rw [h, mul_comm]

lemma M1 : M 1 = 0 := M_odd 1 (by decide)
lemma M3 : M 3 = 0 := M_odd 3 (by decide)
lemma M5 : M 5 = 0 := M_odd 5 (by decide)

/-- one-point bound with a nonnegative polynomial `∑ c_k s^k` of degree at most `t ≤ 5` -/
lemma lp (t : ℕ) (X : Finset S3) (hX : IsDesign t X) (hne : X.Nonempty) (c : ℕ → ℝ)
    (h0 : ∀ s : ℝ, -1 ≤ s → 0 ≤ ∑ k ∈ Finset.range (t + 1), c k * s ^ k) :
    ∑ k ∈ Finset.range (t + 1), c k ≤ X.card * ∑ k ∈ Finset.range (t + 1), c k * M k := by
  obtain ⟨x, hx⟩ := hne
  let s : S3 → ℝ := fun y => x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 + x.1 3 * y.1 3
  have hs : ∀ y, -1 ≤ s y := by
    intro y
    have h1 := y_norm x
    have h2 := y_norm y
    simp only [s]
    nlinarith [sq_nonneg (x.1 0 + y.1 0), sq_nonneg (x.1 1 + y.1 1), sq_nonneg (x.1 2 + y.1 2),
      sq_nonneg (x.1 3 + y.1 3)]
  have hxx : s x = 1 := by rw [← y_norm x]; simp only [s]; ring
  have h1 : ∑ k ∈ Finset.range (t + 1), c k * s x ^ k ≤
      ∑ y ∈ X, ∑ k ∈ Finset.range (t + 1), c k * s y ^ k :=
    Finset.single_le_sum (f := fun y => ∑ k ∈ Finset.range (t + 1), c k * s y ^ k)
      (fun y _ => h0 _ (hs y)) hx
  rw [Finset.sum_comm] at h1
  simp only [hxx, one_pow, mul_one] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum, mom t X hX x hx k (by have := Finset.mem_range.1 hk; omega)]; ring

lemma mono (s t : ℕ) (h : s ≤ t) (X : Finset S3) (hX : IsDesign t X) : IsDesign s X :=
  fun p hp => hX p (hp.trans h)

lemma b1 (X : Finset S3) (hX : IsDesign 1 X) (hne : X.Nonempty) : 2 ≤ X.card := by
  have := lp 1 X hX hne (fun k => if k = 0 then 1 else 1) (fun s hs => by
    simp [Finset.sum_range_succ]; linarith)
  simp [Finset.sum_range_succ, M0, M1] at this
  exact_mod_cast this

lemma b2 (X : Finset S3) (hX : IsDesign 2 X) (hne : X.Nonempty) : 5 ≤ X.card := by
  have := lp 2 X hX hne (fun k => if k = 0 then 1 / 16 else if k = 1 then 1 / 2 else 1) (fun s hs => by
    simp [Finset.sum_range_succ]; nlinarith [sq_nonneg (s + 1 / 4)])
  simp [Finset.sum_range_succ, M0, M1, M2] at this
  have h : (5 : ℝ) ≤ X.card := by linarith
  exact_mod_cast h

lemma b3 (X : Finset S3) (hX : IsDesign 3 X) (hne : X.Nonempty) : 8 ≤ X.card := by
  have := lp 3 X hX hne (fun k => if k = 0 then 0 else if k = 1 then 0 else 1) (fun s hs => by
    simp [Finset.sum_range_succ]; nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ s + 1)])
  simp [Finset.sum_range_succ, M0, M1, M2, M3] at this
  have h : (8 : ℝ) ≤ X.card := by linarith
  exact_mod_cast h

/- (6s²+2s-1)² = 36s⁴+24s³-8s²-4s+1 -/
lemma b4 (X : Finset S3) (hX : IsDesign 4 X) (hne : X.Nonempty) : 14 ≤ X.card := by
  have := lp 4 X hX hne (fun k => if k = 0 then 1 else if k = 1 then -4 else if k = 2 then -8
    else if k = 3 then 24 else 36) (fun s hs => by
    simp [Finset.sum_range_succ]; nlinarith [sq_nonneg (6 * s ^ 2 + 2 * s - 1)])
  simp [Finset.sum_range_succ, M0, M1, M2, M3, M4] at this
  have h : (14 : ℝ) ≤ X.card := by linarith
  exact_mod_cast h

/- (s+1)(6s²-1)² = 36s⁵+36s⁴-12s³-12s²+s+1 -/
lemma b5 (X : Finset S3) (hX : IsDesign 5 X) (hne : X.Nonempty) : 20 ≤ X.card := by
  have := lp 5 X hX hne (fun k => if k = 0 then 1 else if k = 1 then 1 else if k = 2 then -12
    else if k = 3 then -12 else 36) (fun s hs => by
    simp [Finset.sum_range_succ]
    nlinarith [mul_nonneg (sq_nonneg (6 * s ^ 2 - 1)) (by linarith : 0 ≤ s + 1)])
  simp [Finset.sum_range_succ, M0, M1, M2, M3, M4, M5] at this
  have h : (20 : ℝ) ≤ X.card := by linarith
  exact_mod_cast h

/-! sufficient conditions -/
lemma I_pair (i j : Fin 4) : I (fun y => y.1 i * y.1 j) = if i = j then 1 / 4 else 0 := by
  have hpol : ∀ y : S3, y.1 i * y.1 j = (1 / 4) * (((if (0 : Fin 4) = i then 1 else 0) + (if (0 : Fin 4) = j then 1 else 0)) * y.1 0
      + ((if (1 : Fin 4) = i then 1 else 0) + (if (1 : Fin 4) = j then 1 else 0)) * y.1 1
      + ((if (2 : Fin 4) = i then 1 else 0) + (if (2 : Fin 4) = j then 1 else 0)) * y.1 2
      + ((if (3 : Fin 4) = i then 1 else 0) + (if (3 : Fin 4) = j then 1 else 0)) * y.1 3) ^ 2
      + (-1 / 4) * (((if (0 : Fin 4) = i then 1 else 0) - (if (0 : Fin 4) = j then 1 else 0)) * y.1 0
      + ((if (1 : Fin 4) = i then 1 else 0) - (if (1 : Fin 4) = j then 1 else 0)) * y.1 1
      + ((if (2 : Fin 4) = i then 1 else 0) - (if (2 : Fin 4) = j then 1 else 0)) * y.1 2
      + ((if (3 : Fin 4) = i then 1 else 0) - (if (3 : Fin 4) = j then 1 else 0)) * y.1 3) ^ 2 := by
    intro y
    fin_cases i <;> fin_cases j <;> simp <;> ring
  simp only [hpol]
  rw [I_add _ _ ((clin _ _ _ _ _).const_mul _) ((clin _ _ _ _ _).const_mul _), I_mul, I_mul,
    M_gen _ _ _ _ (if i = j then 2 else √2) (by
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;> simp [h2] <;> norm_num),
    M_gen _ _ _ _ (if i = j then 0 else √2) (by
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;> simp [h2] <;> norm_num), M2]
  split_ifs <;> norm_num

lemma peel (m : Fin 4 →₀ ℕ) (d : ℕ) (h : m.degree = d + 1) :
    ∃ i : Fin 4, ∃ m' : Fin 4 →₀ ℕ, m'.degree = d ∧ ∀ y : Fin 4 → ℝ,
      m.prod (fun i e => y i ^ e) = y i * m'.prod (fun i e => y i ^ e) := by
  have hne : m ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 hi
  have hm : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := (add_tsub_cancel_of_le hle).symm
  refine ⟨i, m - Finsupp.single i 1, ?_, fun y => ?_⟩
  · rw [hm, map_add, Finsupp.degree_single] at h
    omega
  · conv_lhs => rw [hm]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), Finsupp.prod_single_index (by simp)]
    simp

lemma prod_zero (m : Fin 4 →₀ ℕ) (h : m.degree = 0) (y : Fin 4 → ℝ) :
    m.prod (fun i e => y i ^ e) = 1 := by
  rw [(Finsupp.degree_eq_zero_iff m).1 h]; simp

lemma cmon (m : Fin 4 →₀ ℕ) : Continuous (fun y : S3 => m.prod (fun i e => y.1 i ^ e)) := by
  unfold Finsupp.prod
  exact continuous_finsetProd _ fun i _ => (ceval i).pow _

lemma suff (t : ℕ) (ht : t ≤ 3) (X : Finset S3) (hc : (X.card : ℝ) ≠ 0)
    (h1 : 1 ≤ t → ∀ i, ∑ x ∈ X, x.1 i = 0)
    (h2 : 2 ≤ t → ∀ i j, ∑ x ∈ X, x.1 i * x.1 j = if i = j then (X.card : ℝ) / 4 else 0)
    (h3 : 3 ≤ t → ∀ i j k, ∑ x ∈ X, x.1 i * (x.1 j * x.1 k) = 0) : IsDesign t X := by
  have key : ∀ m : Fin 4 →₀ ℕ, m.degree ≤ t →
      ∑ x ∈ X, m.prod (fun i e => x.1 i ^ e) = X.card * I (fun y => m.prod (fun i e => y.1 i ^ e)) := by
    intro m hm
    obtain hd | hd | hd | hd : m.degree = 0 ∨ m.degree = 0 + 1 ∨ m.degree = 1 + 1 ∨ m.degree = 2 + 1 := by
      omega
    · simp only [prod_zero m hd, I_one]; simp
    · obtain ⟨i, m1, hd1, e1⟩ := peel m _ hd
      simp only [e1, prod_zero m1 hd1, mul_one]
      rw [h1 (by omega) i, I_odd _ (fun y => by simp [act]), mul_zero]
    · obtain ⟨i, m1, hd1, e1⟩ := peel m _ hd
      obtain ⟨j, m2, hd2, e2⟩ := peel m1 0 hd1
      simp only [e1, e2, prod_zero m2 hd2, mul_one]
      rw [h2 (by omega) i j, I_pair]
      split_ifs <;> ring
    · obtain ⟨i, m1, hd1, e1⟩ := peel m _ hd
      obtain ⟨j, m2, hd2, e2⟩ := peel m1 1 hd1
      obtain ⟨k, m3, hd3, e3⟩ := peel m2 0 hd2
      simp only [e1, e2, e3, prod_zero m3 hd3, mul_one]
      rw [h3 (by omega) i j k, I_odd _ (fun y => by simp [act]), mul_zero]
  intro p hp
  have he : ∀ y : S3, MvPolynomial.eval (fun i => y.1 i) p =
      ∑ m ∈ p.support, p.coeff m * m.prod (fun i e => y.1 i ^ e) := by
    intro y
    rw [MvPolynomial.eval_eq]
    rfl
  simp only [he]
  rw [div_eq_iff hc, Finset.sum_comm]
  have h4 : ⨍ y : S3, ∑ m ∈ p.support, p.coeff m * m.prod (fun i e => y.1 i ^ e) ∂mu =
      ∑ m ∈ p.support, p.coeff m * I (fun y => m.prod (fun i e => y.1 i ^ e)) := by
    have := I_sum p.support (fun m (y : S3) => p.coeff m * m.prod (fun i e => y.1 i ^ e))
      (fun m => (cmon m).const_mul _)
    simp only [I_mul] at this
    exact this
  rw [h4, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum, key m ((MvPolynomial.le_totalDegree hm).trans hp |> fun h => h)]
  ring

/-! cyclic designs -/
noncomputable def w (n : ℕ) (a : ℤ) (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) ^ (a * k)

lemma w_mul (n : ℕ) (a b : ℤ) (k : ℕ) : w n a k * w n b k = w n (a + b) k := by
  rw [w, w, w, ← zpow_add₀ (Complex.exp_ne_zero _), add_mul]

lemma w_sum (n : ℕ) (hn : n ≠ 0) (a : ℤ) (ha : ¬ (n : ℤ) ∣ a) :
    ∑ k ∈ Finset.range n, w n a k = 0 := by
  have hz := Complex.isPrimitiveRoot_exp n hn
  set z := Complex.exp (2 * Real.pi * Complex.I / n) with hzz
  have h1 : z ^ a ≠ 1 := fun h => ha ((hz.zpow_eq_one_iff_dvd a).1 h)
  have h2 : ∀ k : ℕ, w n a k = (z ^ a) ^ k := by
    intro k; rw [w, zpow_mul, zpow_natCast]
  simp only [h2]
  have h3 := mul_neg_geom_sum (z ^ a) n
  have h4 : (z ^ a) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, hz.zpow_eq_one_iff_dvd]; exact dvd_mul_left _ _
  rw [h4, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1.symm)

lemma w_zero (n k : ℕ) : w n 0 k = 1 := by simp [w]

noncomputable def al : Fin 4 → ℂ := ![1 / 2, -Complex.I / 2, 1 / 2, -Complex.I / 2]
noncomputable def be : Fin 4 → ℂ := ![1 / 2, Complex.I / 2, 1 / 2, Complex.I / 2]
def fr (m : ℤ) : Fin 4 → ℤ := ![1, 1, m, m]

noncomputable def co (n : ℕ) (m : ℤ) (k : ℕ) (i : Fin 4) : ℂ :=
  al i * w n (fr m i) k + be i * w n (-fr m i) k

lemma s1 (n : ℕ) (hn : n ≠ 0) (m : ℤ) (i : Fin 4) (h : ¬ (n : ℤ) ∣ fr m i) :
    ∑ k ∈ Finset.range n, co n m k i = 0 := by
  simp only [co]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w_sum n hn _ h,
    w_sum n hn _ (by rwa [dvd_neg])]
  simp

lemma s2 (n : ℕ) (hn : n ≠ 0) (m : ℤ) (i j : Fin 4) (h : ¬ (n : ℤ) ∣ fr m i + fr m j)
    (h' : ¬ (n : ℤ) ∣ fr m i - fr m j ∨ fr m i = fr m j) :
    ∑ k ∈ Finset.range n, co n m k i * co n m k j =
      if fr m i = fr m j then n * (al i * be j + be i * al j) else 0 := by
  have e : ∀ k, co n m k i * co n m k j = al i * al j * w n (fr m i + fr m j) k
      + be i * be j * w n (-(fr m i + fr m j)) k
      + al i * be j * w n (fr m i - fr m j) k + be i * al j * w n (-(fr m i - fr m j)) k := by
    intro k
    rw [show -(fr m i + fr m j) = -fr m i + -fr m j by ring, sub_eq_add_neg,
      show -(fr m i + -fr m j) = -fr m i + fr m j by ring, ← w_mul, ← w_mul, ← w_mul, ← w_mul]
    simp only [co]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [w_sum n hn _ h, w_sum n hn _ (by rwa [dvd_neg])]
  split_ifs with hij
  · rw [hij, sub_self, neg_zero]
    simp only [w_zero]; simp; ring
  · have h'' := h'.resolve_right hij
    rw [w_sum n hn _ h'', w_sum n hn _ (by rwa [dvd_neg])]; simp

lemma s3 (n : ℕ) (hn : n ≠ 0) (m : ℤ) (i j l : Fin 4) (h : ¬ (n : ℤ) ∣ fr m i + fr m j + fr m l)
    (h1 : ¬ (n : ℤ) ∣ fr m i + fr m j - fr m l) (h2 : ¬ (n : ℤ) ∣ fr m i - fr m j + fr m l)
    (h3 : ¬ (n : ℤ) ∣ fr m i - fr m j - fr m l) :
    ∑ k ∈ Finset.range n, co n m k i * (co n m k j * co n m k l) = 0 := by
  have e : ∀ k, co n m k i * (co n m k j * co n m k l) =
      al i * al j * al l * w n (fr m i + fr m j + fr m l) k
      + be i * be j * be l * w n (-(fr m i + fr m j + fr m l)) k
      + al i * al j * be l * w n (fr m i + fr m j - fr m l) k
      + be i * be j * al l * w n (-(fr m i + fr m j - fr m l)) k
      + al i * be j * al l * w n (fr m i - fr m j + fr m l) k
      + be i * al j * be l * w n (-(fr m i - fr m j + fr m l)) k
      + al i * be j * be l * w n (fr m i - fr m j - fr m l) k
      + be i * al j * al l * w n (-(fr m i - fr m j - fr m l)) k := by
    intro k
    rw [show -(fr m i + fr m j + fr m l) = -fr m i + -fr m j + -fr m l by ring,
      show -(fr m i + fr m j - fr m l) = -fr m i + -fr m j + fr m l by ring,
      show -(fr m i - fr m j + fr m l) = -fr m i + fr m j + -fr m l by ring,
      show -(fr m i - fr m j - fr m l) = -fr m i + fr m j + fr m l by ring]
    simp only [sub_eq_add_neg, ← w_mul]
    simp only [co]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [w_sum n hn _ h, w_sum n hn _ (by rwa [dvd_neg]), w_sum n hn _ h1,
    w_sum n hn _ (by rwa [dvd_neg]), w_sum n hn _ h2, w_sum n hn _ (by rwa [dvd_neg]),
    w_sum n hn _ h3, w_sum n hn _ (by rwa [dvd_neg])]
  simp

noncomputable def th (n k : ℕ) : ℝ := 2 * Real.pi * k / n

noncomputable def pt (n m k : ℕ) : S3 :=
  ⟨V (√2⁻¹ * Real.cos (th n k)) (√2⁻¹ * Real.sin (th n k)) (√2⁻¹ * Real.cos (m * th n k))
    (√2⁻¹ * Real.sin (m * th n k)), by
    rw [mem_sphere_iff_norm, sub_zero]
    have h := V_norm (√2⁻¹ * Real.cos (th n k)) (√2⁻¹ * Real.sin (th n k))
      (√2⁻¹ * Real.cos (m * th n k)) (√2⁻¹ * Real.sin (m * th n k))
    have h2 : √2⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have a1 := Real.sin_sq_add_cos_sq (th n k)
    have a2 := Real.sin_sq_add_cos_sq (m * th n k)
    have h3 : ‖V (√2⁻¹ * Real.cos (th n k)) (√2⁻¹ * Real.sin (th n k))
      (√2⁻¹ * Real.cos (m * th n k)) (√2⁻¹ * Real.sin (m * th n k))‖ ^ 2 = 1 := by
      rw [h]; simp only [mul_pow, h2]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h3⟩

lemma w_exp (n : ℕ) (a : ℤ) (k : ℕ) : w n a k = Complex.exp ((a : ℂ) * (th n k : ℝ) * Complex.I) := by
  rw [w, ← Complex.exp_int_mul]
  congr 1
  rw [th]; push_cast; ring

lemma pt_co (n m k : ℕ) (i : Fin 4) : (((pt n m k).1 i : ℝ) : ℂ) = (√2⁻¹ : ℝ) * co n m k i := by
  have hc : ∀ t : ℂ, Complex.cos t = 1 / 2 * Complex.exp (t * Complex.I) + 1 / 2 * Complex.exp (-t * Complex.I) := by
    intro t; rw [Complex.cos]; ring
  have hs : ∀ t : ℂ, Complex.sin t = -Complex.I / 2 * Complex.exp (t * Complex.I)
      + Complex.I / 2 * Complex.exp (-t * Complex.I) := by
    intro t; rw [Complex.sin]; ring
  simp only [co, w_exp]
  fin_cases i <;> simp [pt, V, al, be, fr, hc, hs] <;> ring_nf <;> simp

lemma pt_inj (n m : ℕ) : Set.InjOn (pt n m) (Finset.range n : Set ℕ) := by
  intro k hk l hl h
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  have hn : n ≠ 0 := by omega
  have h2 : ((√2⁻¹ : ℝ)) ≠ 0 := by positivity
  have h0 : Real.cos (th n k) = Real.cos (th n l) := by
    have := congrArg (fun y : S3 => y.1 0) h
    simpa [pt, V] using this
  have h1 : Real.sin (th n k) = Real.sin (th n l) := by
    have := congrArg (fun y : S3 => y.1 1) h
    simpa [pt, V] using this
  have h3 : Complex.exp (2 * Real.pi * Complex.I / n) ^ k = Complex.exp (2 * Real.pi * Complex.I / n) ^ l := by
    have : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ k =
        Real.cos (th n k) + Real.sin (th n k) * Complex.I := by
      intro k
      rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      congr 1; rw [th]; push_cast; ring
    rw [this, this, h0, h1]
  exact (Complex.isPrimitiveRoot_exp n hn).pow_inj hk hl h3

noncomputable def cyc (n m : ℕ) : Finset S3 := (Finset.range n).image (pt n m)

lemma cyc_card (n m : ℕ) : (cyc n m).card = n := by
  rw [cyc, Finset.card_image_of_injOn (pt_inj n m), Finset.card_range]

lemma cyc_sum (n m : ℕ) (f : S3 → ℝ) : ∑ x ∈ cyc n m, f x = ∑ k ∈ Finset.range n, f (pt n m k) :=
  Finset.sum_image (pt_inj n m)

lemma cyc_design (n m t : ℕ) (hn : n ≠ 0) (ht : t ≤ 3)
    (h1 : 1 ≤ t → ∀ i, ¬ (n : ℤ) ∣ fr m i)
    (h2 : 2 ≤ t → ∀ i j, ¬ (n : ℤ) ∣ fr m i + fr m j ∧
      (¬ (n : ℤ) ∣ fr m i - fr m j ∨ fr m i = fr m j))
    (hm : 2 ≤ t → m ≠ 1)
    (h3 : 3 ≤ t → ∀ i j l, ¬ (n : ℤ) ∣ fr m i + fr m j + fr m l ∧
      ¬ (n : ℤ) ∣ fr m i + fr m j - fr m l ∧ ¬ (n : ℤ) ∣ fr m i - fr m j + fr m l ∧
      ¬ (n : ℤ) ∣ fr m i - fr m j - fr m l) : t ∈ strengths n := by
  refine ⟨cyc n m, cyc_card n m, suff t ht _ ?_ ?_ ?_ ?_⟩
  · rw [cyc_card]; exact_mod_cast hn
  · intro h i
    rw [cyc_sum n m (fun x => x.1 i)]
    have : ((∑ k ∈ Finset.range n, (pt n m k).1 i : ℝ) : ℂ) = 0 := by
      push_cast
      simp only [pt_co, ← Finset.mul_sum]
      rw [s1 n hn m i (h1 h i), mul_zero]
    exact Complex.ofReal_eq_zero.1 this
  · intro h i j
    rw [cyc_sum n m (fun x => x.1 i * x.1 j), cyc_card]
    have h22 : ((√2⁻¹ : ℝ) : ℂ) * ((√2⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
    have : ((∑ k ∈ Finset.range n, (pt n m k).1 i * (pt n m k).1 j : ℝ) : ℂ) =
        ((if i = j then (n : ℝ) / 4 else 0 : ℝ) : ℂ) := by
      push_cast
      simp only [pt_co]
      have e : ∀ k, ((√2⁻¹ : ℝ) : ℂ) * co n m k i * (((√2⁻¹ : ℝ) : ℂ) * co n m k j)
          = 1 / 2 * (co n m k i * co n m k j) := by
        intro k; rw [← h22]; ring
      simp only [e, ← Finset.mul_sum]
      rw [s2 n hn m i j (h2 h i j).1 (h2 h i j).2]
      have hm1 : (m : ℤ) ≠ 1 := by exact_mod_cast hm h
      have hI := Complex.I_mul_I
      fin_cases i <;> fin_cases j <;> simp [fr, al, be, hm1, hm1.symm] <;>
        first
          | (ring; done)
          | (right; ring; done)
          | (linear_combination (-(n : ℂ) / 4) * hI)
    exact_mod_cast this
  · intro h i j l
    rw [cyc_sum n m (fun x => x.1 i * (x.1 j * x.1 l))]
    have : ((∑ k ∈ Finset.range n, (pt n m k).1 i * ((pt n m k).1 j * (pt n m k).1 l) : ℝ) : ℂ) = 0 := by
      push_cast
      simp only [pt_co]
      have e : ∀ k, ((√2⁻¹ : ℝ) : ℂ) * co n m k i * (((√2⁻¹ : ℝ) : ℂ) * co n m k j *
          (((√2⁻¹ : ℝ) : ℂ) * co n m k l))
          = ((√2⁻¹ : ℝ) : ℂ) ^ 3 * (co n m k i * (co n m k j * co n m k l)) := by
        intro k; ring
      simp only [e, ← Finset.mul_sum]
      obtain ⟨a, b, c, d⟩ := h3 h i j l
      rw [s3 n hn m i j l a b c d, mul_zero]
    exact Complex.ofReal_eq_zero.1 this

lemma nd (n : ℕ) (v : ℤ) (h0 : v ≠ 0) (h : |v| < n) : ¬ (n : ℤ) ∣ v := fun hd =>
  h0 (Int.eq_zero_of_abs_lt_dvd hd h)

lemma ex1 (n : ℕ) (hn : 2 ≤ n) : 1 ∈ strengths n := by
  refine cyc_design n 1 1 (by omega) (by omega) (fun _ i => ?_) (by omega) (by omega) (by omega)
  refine nd n _ ?_ ?_ <;> fin_cases i <;> simp [fr] <;> omega

lemma ex2 (n : ℕ) (hn : 5 ≤ n) : 2 ∈ strengths n := by
  refine cyc_design n 2 2 (by omega) (by omega) (fun _ i => ?_) (fun _ i j => ⟨?_, ?_⟩) (by omega) (by omega)
  · refine nd n _ ?_ ?_ <;> fin_cases i <;> simp [fr] <;> omega
  · refine nd n _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp [fr] <;> omega
  · by_cases h : fr (2 : ℕ) i = fr (2 : ℕ) j
    · exact Or.inr h
    · refine Or.inl (nd n _ (sub_ne_zero.2 h) ?_)
      clear h
      fin_cases i <;> fin_cases j <;> simp [fr] <;> omega

lemma nd3 (n : ℕ) (hn : 8 ≤ n) (h9 : n ≠ 9) (v : ℤ) (h1 : v % 2 = 1) (h2 : |v| ≤ 9) :
    ¬ (n : ℤ) ∣ v := by
  intro hd
  have h3 := Int.le_of_dvd (abs_pos.2 (by omega : v ≠ 0)) ((dvd_abs _ _).2 hd)
  obtain rfl : n = 8 := by omega
  omega

lemma ex3 (n : ℕ) (hn : 8 ≤ n) (h9 : n ≠ 9) : 3 ∈ strengths n := by
  have hf : ∀ i, fr (3 : ℕ) i = 1 ∨ fr (3 : ℕ) i = 3 := by
    intro i; fin_cases i <;> simp [fr]
  refine cyc_design n 3 3 (by omega) (by omega) (fun _ i => ?_) (fun _ i j => ⟨?_, ?_⟩) (by omega)
    (fun _ i j l => ⟨?_, ?_, ?_, ?_⟩)
  · refine nd3 n hn h9 _ ?_ ?_ <;> rcases hf i with h | h <;> rw [h] <;> decide
  · refine nd n _ ?_ ?_ <;> rcases hf i with h | h <;> rcases hf j with h' | h' <;> rw [h, h'] <;>
      norm_num <;> omega
  · by_cases hh : fr (3 : ℕ) i = fr (3 : ℕ) j
    · exact Or.inr hh
    · refine Or.inl (nd n _ (sub_ne_zero.2 hh) ?_)
      rcases hf i with h | h <;> rcases hf j with h' | h' <;> rw [h, h'] <;> norm_num <;> omega
  all_goals
    refine nd3 n hn h9 _ ?_ ?_ <;> rcases hf i with h | h <;> rcases hf j with h' | h' <;>
      rcases hf l with h'' | h'' <;> rw [h, h', h''] <;> decide

lemma up (n t : ℕ) (hn : 1 ≤ n) (ht : t ∈ strengths n) :
    (1 ≤ t → 2 ≤ n) ∧ (2 ≤ t → 5 ≤ n) ∧ (3 ≤ t → 8 ≤ n) ∧ (4 ≤ t → 14 ≤ n) ∧ (5 ≤ t → 20 ≤ n) := by
  obtain ⟨X, rfl, hX⟩ := ht
  have hne : X.Nonempty := Finset.card_pos.1 hn
  exact ⟨fun h => b1 X (mono _ _ h X hX) hne, fun h => b2 X (mono _ _ h X hX) hne,
    fun h => b3 X (mono _ _ h X hX) hne, fun h => b4 X (mono _ _ h X hX) hne,
    fun h => b5 X (mono _ _ h X hX) hne⟩

lemma ex0 : 0 ∈ strengths 1 := by
  refine ⟨cyc 1 1, cyc_card 1 1, suff 0 (by omega) _ (by rw [cyc_card]; norm_num) ?_ ?_ ?_⟩ <;>
    intro h <;> omega
end A76869

theorem OMA.solution : type_of% @OMA.S_oeis_a076869_c2.main := by
  refine ⟨⟨A76869.ex0, fun t ht => ?_⟩, fun n h1 h2 => ⟨A76869.ex1 n h1, fun t ht => ?_⟩,
    fun n h1 h2 => ⟨A76869.ex2 n h1, fun t ht => ?_⟩,
    fun n h1 h2 h3 => ⟨A76869.ex3 n h1 h3, fun t ht => ?_⟩,
    A76869.ex2, A76869.ex3, fun n t hn ht => ?_⟩
  · have := A76869.up 1 t le_rfl ht
    omega
  · have := A76869.up n t (by omega) ht
    omega
  · have := A76869.up n t (by omega) ht
    omega
  · have := A76869.up n t (by omega) ht
    omega
  · exact (A76869.up n t hn ht).2
