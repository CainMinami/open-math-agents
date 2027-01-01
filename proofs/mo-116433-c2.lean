import OMAStatements.S_mo_116433_c2

/-!
首先在分式域内清分母，得到两种生成判据。随后由通用矩阵行列式非零
解出前三个 w 和前三个平移参数。加入 t 后，各 v 都可逆，故可直接用
环等式推出域等式。最后把平移参数当作不定元，再令后十三个 x 变成零，
就得到固定环的描述。
-/

open MvPolynomial Set OMA.S_mo_116433_c2

namespace NagataCoordinates

noncomputable section

variable {k σ ι ρ : Type} [Field k]

lemma embed_inj : Function.Injective (embed k σ) :=
  IsFractionRing.injective (MvPolynomial σ k) _

lemma embed_ne {p : MvPolynomial σ k} (hp : p ≠ 0) : embed k σ p ≠ 0 :=
  fun h => hp (embed_inj (h.trans (map_zero _).symm))

lemma gen_le {S : Set (MvPolynomial σ k)}
    {L : IntermediateField k (FractionRing (MvPolynomial σ k))} :
    genField S ≤ L ↔ ∀ p ∈ S, embed k σ p ∈ L := by
  rw [genField, IntermediateField.adjoin_le_iff]
  exact ⟨fun h p hp => h ⟨p, hp, rfl⟩, by rintro h _ ⟨p, hp, rfl⟩; exact h p hp⟩

lemma gen_mem {S : Set (MvPolynomial σ k)} {p : MvPolynomial σ k} (hp : p ∈ S) :
    embed k σ p ∈ genField S := gen_le.mp le_rfl p hp

/-- 在原多项式环内清分母。Lean 中除以零得到零，这种表示换用分母 1。 -/
lemma clear_den (S : Set (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    embed k σ p ∈ genField S ↔
      ∃ q ∈ Algebra.adjoin k S, q ≠ 0 ∧ p * q ∈ Algebra.adjoin k S := by
  rw [genField, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_image]
  constructor
  · rintro ⟨r, hr, s, hs, he⟩
    obtain ⟨u, hu, rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases h : v = 0
    · rw [h, map_zero, div_zero] at he
      have hp : p = 0 := embed_inj (he.trans (map_zero _).symm)
      exact ⟨1, one_mem _, one_ne_zero, by rw [hp, zero_mul]; exact zero_mem _⟩
    · have hpu : p * v = u := embed_inj (by
        rw [map_mul]; exact (eq_div_iff (embed_ne h)).mp he)
      exact ⟨v, hv, h, hpu.symm ▸ hu⟩
  · rintro ⟨q, hq, hne, hpq⟩
    exact ⟨_, Subalgebra.mem_map.mpr ⟨_, hpq, rfl⟩, _, Subalgebra.mem_map.mpr ⟨_, hq, rfl⟩,
      (eq_div_iff (embed_ne hne)).mpr (map_mul _ _ _).symm⟩

lemma poly_le (f : ι → MvPolynomial σ k) (g : ρ → MvPolynomial σ k) :
    Algebra.adjoin k (range f) ≤ Algebra.adjoin k (range g) ↔ polyIn f g := by
  rw [Algebra.adjoin_le_iff, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨fun h i => h (mem_range_self i), by rintro h _ ⟨i, rfl⟩; exact h i⟩

lemma rat_le (f : ι → MvPolynomial σ k) (g : ρ → MvPolynomial σ k) :
    genField (range f) ≤ genField (range g) ↔ ratIn f g := by
  rw [gen_le]
  constructor
  · intro h i
    have hi := (clear_den _ _).mp (h (f i) (mem_range_self i))
    rw [Algebra.adjoin_range_eq_range_aeval] at hi
    obtain ⟨q, ⟨Q, rfl⟩, hq, P, hP⟩ := hi
    exact ⟨P, Q, hq, hP.symm⟩
  · rintro h _ ⟨i, rfl⟩
    obtain ⟨P, Q, hq, he⟩ := h i
    rw [clear_den, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, ⟨Q, rfl⟩, hq, P, he.symm⟩

/-- 在两个点 (0,0) 和 (0,1) 上，X 和 XY 取值相同，但 Y 不同。 -/
lemma separate (k : Type) [Field k] :
    let X₀ : MvPolynomial (Fin 2) k := X 0
    let X₁ : MvPolynomial (Fin 2) k := X 1
    genField {X₀, X₀ * X₁} = genField {X₀, X₁} ∧
      Algebra.adjoin k ({X₀, X₀ * X₁} : Set _) ≠ Algebra.adjoin k ({X₀, X₁} : Set _) := by
  intro X₀ X₁
  constructor
  · apply le_antisymm
    · rw [gen_le]
      rintro p (rfl | hp)
      · exact gen_mem (by simp)
      · rw [Set.mem_singleton_iff.mp hp, map_mul]
        exact mul_mem (gen_mem (by simp)) (gen_mem (by simp))
    · rw [gen_le]
      rintro p (rfl | hp)
      · exact gen_mem (by simp)
      · rw [Set.mem_singleton_iff.mp hp, ← mul_div_cancel_left₀ (embed k (Fin 2) X₁)
          (embed_ne (show X₀ ≠ 0 from X_ne_zero _)), ← map_mul]
        exact IntermediateField.div_mem _ (gen_mem (by simp)) (gen_mem (by simp))
  · intro h
    let e₀ : MvPolynomial (Fin 2) k →ₐ[k] k := aeval ![0, 0]
    let e₁ : MvPolynomial (Fin 2) k →ₐ[k] k := aeval ![0, 1]
    have he : Algebra.adjoin k ({X₀, X₀ * X₁} : Set _) ≤ e₀.equalizer e₁ := by
      apply AlgHom.adjoin_le_equalizer
      simp [Set.EqOn, X₀, X₁, e₀, e₁]
    rw [h] at he
    have h' : e₀ X₁ = e₁ X₁ := he (Algebra.subset_adjoin (by simp : X₁ ∈ ({X₀, X₁} : Set _)))
    simp [e₀, e₁, X₁] at h'

lemma v_ne (k : Type) [Field k] (j : J) : v k j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)

/-- 加入所有 t 之后，可同时替换任意一组 x。 -/
lemma swap (s : Set (NagataPoly k)) (f : ι → J) :
    genField ((s ∪ range (x k ∘ f)) ∪ range (t k)) =
      genField ((s ∪ range (w k ∘ f)) ∪ range (t k)) := by
  have hv (S : Set (NagataPoly k)) (j : J) :
      embed k Indet (v k j) ∈ genField (S ∪ range (t k)) := by
    rw [v, map_prod]
    exact prod_mem fun l _ => gen_mem (.inr (mem_range_self l))
  apply le_antisymm
  · rw [gen_le]
    rintro p ((hp | ⟨i, rfl⟩) | hp)
    · exact gen_mem (.inl (.inl hp))
    · have hm : embed k Indet (w k (f i)) ∈
          genField ((s ∪ range (w k ∘ f)) ∪ range (t k)) :=
        gen_mem (.inl (.inr ⟨i, rfl⟩))
      have hd := IntermediateField.div_mem _ hm (hv _ (f i))
      rwa [w, map_mul, mul_div_cancel_left₀ _ (embed_ne (v_ne k _))] at hd
    · exact gen_mem (.inr hp)
  · rw [gen_le]
    rintro p ((hp | ⟨i, rfl⟩) | hp)
    · exact gen_mem (.inl (.inl hp))
    · rw [Function.comp_apply, w, map_mul]
      exact mul_mem (hv _ _) (gen_mem (.inl (.inr ⟨i, rfl⟩)))
    · exact gen_mem (.inr hp)

/-- 只需已知的环等式。加上 t 后取分式域，前后各换元一次。 -/
lemma field_of_ring (a : Fin 3 → J → k)
    (h : Algebra.adjoin k (range (w k)) =
      Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr))) :
    genField (range (x k) ∪ range (t k)) =
      genField ((range (y a) ∪ range (x k ∘ Sum.inr)) ∪ range (t k)) := by
  have hs : genField (range (x k) ∪ range (t k)) =
      genField (range (w k) ∪ range (t k)) := by
    simpa using swap (k := k) ∅ (id : J → J)
  rw [hs, swap (range (y a)) (Sum.inr : Fin 13 → J)]
  have hr : Algebra.adjoin k (range (w k) ∪ range (t k)) =
      Algebra.adjoin k ((range (y a) ∪ range (w k ∘ Sum.inr)) ∪ range (t k)) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_union (_ ∪ _), h]
  ext z
  simp only [genField, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_image, hr]

def block (a : Fin 3 → J → k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j => a i (.inl j)

lemma block_unit {F : Type} [Field F] [Algebra F k] (a : Fin 3 → J → k)
    (ha : AlgebraicIndependent F (fun ij : Fin 3 × J => a ij.1 ij.2)) :
    IsUnit (block a).det := by
  have h : AlgebraicIndependent F (fun ij : Fin 3 × Fin 3 => block a ij.1 ij.2) :=
    ha.comp (fun ij : Fin 3 × Fin 3 => (ij.1, Sum.inl ij.2)) (by
      rintro ⟨i,j⟩ ⟨i',j'⟩ he; simpa using he)
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply Matrix.det_mvPolynomialX_ne_zero (Fin 3) F
  apply h.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval, hz]

lemma ring_change (a : Fin 3 → J → k) (ha : IsUnit (block a).det) :
    Algebra.adjoin k (range (w k)) =
      Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr)) := by
  let R := Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr))
  have ht (l : Fin 13) : w k (.inr l) ∈ R := Algebra.subset_adjoin (.inr ⟨l, rfl⟩)
  let c : k →+* NagataPoly k := C
  let W : Fin 3 → NagataPoly k := fun i => w k (.inl i)
  have hMW (i : Fin 3) : (c.mapMatrix (block a)).mulVec W i ∈ R := by
    have hy : y a i ∈ R := Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
    rw [y, Fintype.sum_sum_type] at hy
    have ht' : ∑ l : Fin 13, C (a i (.inr l)) * w k (.inr l) ∈ R :=
      R.sum_mem fun l _ => R.mul_mem (R.algebraMap_mem _) (ht l)
    have h := R.sub_mem hy ht'
    rw [add_sub_cancel_right] at h
    exact h
  have hW (i : Fin 3) : W i ∈ R := by
    have h : (c.mapMatrix (block a)⁻¹).mulVec ((c.mapMatrix (block a)).mulVec W) i ∈ R := by
      exact R.sum_mem (t := Finset.univ) fun j _ => R.mul_mem (R.algebraMap_mem ((block a)⁻¹ i j)) (hMW j)
    rwa [Matrix.mulVec_mulVec, ← map_mul, Matrix.nonsing_inv_mul _ ha,
      map_one, Matrix.one_mulVec] at h
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl j => exact hW j
    | inr j => exact ht j
  · apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact Subalgebra.sum_mem _ fun j _ =>
        mul_mem (Subalgebra.algebraMap_mem _ (a i j)) (Algebra.subset_adjoin ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin ⟨.inr l, rfl⟩

lemma free_tail (a : Fin 3 → J → k) (ha : IsUnit (block a).det)
    (c : Fin 13 → k) : ∃! b : J → k, b ∈ U a ∧ ∀ l, b (.inr l) = c l := by
  let d : Fin 3 → k := fun i => -(∑ l : Fin 13, a i (.inr l) * c l)
  have hunit := (Matrix.isUnit_iff_isUnit_det (block a)).mpr ha
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit d
  refine ⟨Sum.elim z c, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro i
    rw [Fintype.sum_sum_type]
    exact add_eq_zero_iff_eq_neg.mpr (congrFun hz i)
  · rintro b ⟨hb, hc⟩
    have hz' : (block a).mulVec (fun j => b (.inl j)) = d := by
      funext i
      have h := hb i
      simp only [Fintype.sum_sum_type, hc] at h
      exact add_eq_zero_iff_eq_neg.mp h
    have hhead := Matrix.mulVec_injective_of_isUnit hunit (hz'.trans hz.symm)
    funext j
    cases j with
    | inl i => exact congrFun hhead i
    | inr l => exact hc l

lemma act_x (b : J → k) (j : J) :
    act b (x k j) = x k j + C (b j) * t k j := aeval_X _ _

lemma act_t (b : J → k) (j : J) : act b (t k j) = t k j := aeval_X _ _

lemma act_y {a : Fin 3 → J → k} {b : J → k} (hb : b ∈ U a) (i : Fin 3) :
    act b (y a i) = y a i := by
  let u := ∏ j, t k j
  have hw (j : J) : act b (w k j) = w k j + C (b j) * u := by
    have hv : act b (v k j) = v k j := by simp only [v, map_prod, act_t]
    have hu : t k j * v k j = u := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
    rw [w, map_mul, hv, act_x, ← hu]
    ring
  have hc (z : k) : act b (C z) = C z := (act b).commutes z
  simp only [y, map_sum, map_mul, hc, hw, mul_add, Finset.sum_add_distrib]
  have hz : (∑ j, C (a i j) * (C (b j) * u)) = 0 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, hb i, map_zero, zero_mul]
  rw [hz, add_zero]

lemma mem_fixed (a : Fin 3 → J → k) (p : NagataPoly k) :
    p ∈ invariantRing a ↔ invariant a p := by
  simp [invariantRing, AlgHom.mem_equalizer, invariant]

lemma fg_iff (a : Fin 3 → J → k) :
    (invariantRing a).FG ↔ ∃ s : Finset (NagataPoly k),
      (∀ p ∈ s, invariant a p) ∧ ∀ p, invariant a p → p ∈ Algebra.adjoin k (s : Set (NagataPoly k)) := by
  simp only [← mem_fixed, Subalgebra.FG]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_, ?_⟩
    · intro p hp
      rw [← hs]
      exact Algebra.subset_adjoin hp
    · rw [hs]
      exact fun _ hp => hp
  · rintro ⟨s, hs, h⟩
    exact ⟨s, le_antisymm (Algebra.adjoin_le (fun p hp => hs p hp)) (fun p hp => h p hp)⟩


/-- 由后 13 个坐标的标准基得到 U 中的 13 个平移方向。 -/
lemma directions (a : Fin 3 → J → k) (ha : IsUnit (block a).det) :
    ∃ d : Fin 13 → J → k, (∀ l, d l ∈ U a) ∧
      ∀ l m, d l (.inr m) = if l = m then 1 else 0 := by
  have h (l : Fin 13) := (free_tail a ha (fun m => if l = m then 1 else 0)).exists
  choose d hd using h
  exact ⟨d, fun l => (hd l).1, fun l => (hd l).2⟩

def linComb (d : Fin 13 → J → k) (c : Fin 13 → k) (j : J) : k :=
  ∑ l, d l j * c l

lemma linComb_mem {a : Fin 3 → J → k} {d : Fin 13 → J → k}
    (hd : ∀ l, d l ∈ U a) (c : Fin 13 → k) : linComb d c ∈ U a := by
  intro i
  simp only [linComb, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, show ∀ l, (∑ j, a i j * d l j) = 0 from fun l => hd l i,
    zero_mul, Finset.sum_const_zero]

/-- 用 13 个新不定元记录平移量，系数仍在原来的多项式环里。 -/
def shift (d : Fin 13 → J → k) :
    NagataPoly k →ₐ[k] MvPolynomial (Fin 13) (NagataPoly k) :=
  aeval (Sum.elim
    (fun j => C (x k j) + (∑ l, C (C (d l j)) * X l) * C (t k j))
    (fun j => C (t k j)))

lemma shift_x (d : Fin 13 → J → k) (j : J) :
    shift d (x k j) = C (x k j) + (∑ l, C (C (d l j)) * X l) * C (t k j) :=
  aeval_X _ _

lemma shift_t (d : Fin 13 → J → k) (j : J) :
    shift d (t k j) = C (t k j) := aeval_X _ _

lemma eval_shift (d : Fin 13 → J → k) (c : Fin 13 → k) (p : NagataPoly k) :
    eval (fun l => C (c l)) (shift d p) = act (linComb d c) p := by
  let E := aevalTower (AlgHom.id k (NagataPoly k)) (fun l => C (c l))
  have he : E.comp (shift d) = act (linComb d c) := by
    apply MvPolynomial.algHom_ext
    rintro (j | j)
    · change E (shift d (x k j)) = act _ (x k j)
      rw [shift_x, act_x]
      simp only [E, linComb, map_add, map_mul, map_sum, aevalTower_C, aevalTower_X, AlgHom.id_apply]
    · change E (shift d (t k j)) = act _ (t k j)
      rw [shift_t, act_t]
      exact aevalTower_C _ _ _
  exact DFunLike.congr_fun he p

lemma shift_fixed [Infinite k] {a : Fin 3 → J → k} {d : Fin 13 → J → k}
    (hd : ∀ l, d l ∈ U a) {p : NagataPoly k} (hp : invariant a p) :
    shift d p = C p := by
  apply MvPolynomial.funext_set (fun _ => range (C : k → NagataPoly k))
    (fun _ => Set.infinite_range_of_injective (MvPolynomial.C_injective Indet k))
  intro z hz
  choose c hc using fun l => hz l (Set.mem_univ l)
  have he : z = fun l => C (c l) := funext fun l => (hc l).symm
  rw [he, eval_shift, hp _ (linComb_mem hd c), eval_C]

/-- 令平移参数等于 -x_l/t_l，使后 13 个 x 的像全为零。 -/
def eliminate (d : Fin 13 → J → k) : NagataPoly k →ₐ[k] FractionRing (NagataPoly k) :=
  (aevalTower (embed k Indet) (fun l : Fin 13 =>
    -(embed k Indet (x k (.inr l)) / embed k Indet (t k (.inr l))))).comp (shift d)

lemma elim_fixed [Infinite k] {a : Fin 3 → J → k} {d : Fin 13 → J → k}
    (hd : ∀ l, d l ∈ U a) {p : NagataPoly k} (hp : invariant a p) :
    eliminate d p = embed k Indet p := by
  rw [eliminate, AlgHom.comp_apply, shift_fixed hd hp, aevalTower_C]

lemma elim_tail {d : Fin 13 → J → k}
    (ht : ∀ l m, d l (.inr m) = if l = m then 1 else 0) (m : Fin 13) :
    eliminate d (x k (.inr m)) = 0 := by
  have h : embed k Indet (t k (.inr m)) ≠ 0 := embed_ne (X_ne_zero _)
  rw [eliminate, AlgHom.comp_apply, shift_x]
  simp [ht, h]


lemma invariant_y (a : Fin 3 → J → k) (i : Fin 3) : invariant a (y a i) :=
  fun _ hb => act_y hb i

lemma invariant_t (a : Fin 3 → J → k) (j : J) : invariant a (t k j) :=
  fun b _ => act_t b j

/-- 消去后 13 个 x 后，由环等式可知所有 w 的像都在 k(y,t) 中。
每个 v 的像非零，因而所有 x 的像也在该域中。 -/
lemma elim_mem [Infinite k] {a : Fin 3 → J → k} {d : Fin 13 → J → k}
    (hd : ∀ l, d l ∈ U a) (ht : ∀ l m, d l (.inr m) = if l = m then 1 else 0)
    (hr : Algebra.adjoin k (range (w k)) =
      Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr))) (p : NagataPoly k) :
    eliminate d p ∈ genField (range (y a) ∪ range (t k)) := by
  let L := genField (range (y a) ∪ range (t k))
  let R := L.toSubalgebra.comap (eliminate d)
  have ht' (j : J) : t k j ∈ R := by
    change eliminate d (t k j) ∈ L
    rw [elim_fixed hd (invariant_t a j)]
    exact gen_mem (.inr ⟨j, rfl⟩)
  have hw : Algebra.adjoin k (range (w k)) ≤ R := by
    rw [hr]
    apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · change eliminate d (y a i) ∈ L
      rw [elim_fixed hd (invariant_y a i)]
      exact gen_mem (.inl ⟨i, rfl⟩)
    · change eliminate d (w k (.inr l)) ∈ L
      rw [w, map_mul, elim_tail ht, mul_zero]
      exact zero_mem _
  have hx (j : J) : x k j ∈ R := by
    have h : eliminate d (w k j) ∈ L := hw (Algebra.subset_adjoin (mem_range_self j))
    have hv : eliminate d (v k j) ∈ L := by
      change v k j ∈ R
      exact prod_mem fun l _ => ht' l
    have hv' : eliminate d (v k j) ≠ 0 := by
      have hinv : invariant a (v k j) := by
        intro b _
        simp only [v, map_prod, act_t]
      rw [elim_fixed hd hinv]
      exact embed_ne (v_ne k j)
    have he := L.div_mem h hv
    rw [w, map_mul, mul_div_cancel_left₀ _ hv'] at he
    exact he
  have hall : Algebra.adjoin k (range (X : Indet → NagataPoly k)) ≤ R := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl i => exact hx i
    | inr i => exact ht' i
  rw [MvPolynomial.adjoin_range_X] at hall
  exact hall (show p ∈ (⊤ : Subalgebra k (NagataPoly k)) from trivial)

lemma fixed_iff [Infinite k] (a : Fin 3 → J → k) (ha : IsUnit (block a).det)
    (hr : Algebra.adjoin k (range (w k)) =
      Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr))) (p : NagataPoly k) :
    invariant a p ↔ embed k Indet p ∈ genField (range (y a) ∪ range (t k)) := by
  constructor
  · intro hp
    obtain ⟨d, hd, ht⟩ := directions a ha
    rw [← elim_fixed hd hp]
    exact elim_mem hd ht hr p
  · intro hp
    have h : Algebra.adjoin k (range (y a) ∪ range (t k)) ≤ invariantRing a := by
      apply Algebra.adjoin_le
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact (mem_fixed a _).mpr (invariant_y a i)
      · exact (mem_fixed a _).mpr (invariant_t a j)
    obtain ⟨q, hq, hne, hpq⟩ := (clear_den _ _).mp hp
    intro b hb
    have he := (mem_fixed a _).mp (h hpq) b hb
    rw [map_mul, (mem_fixed a _).mp (h hq) b hb] at he
    exact mul_right_cancel₀ hne he

end

end NagataCoordinates

open NagataCoordinates

theorem OMA.solution : type_of% @OMA.S_mo_116433_c2.main := by
  refine ⟨?_, ?_, separate⟩
  · intro F k _ _ _ _ a ha
    let _ : Infinite k := (ha.transcendental (0, Sum.inl 0)).infinite
    have hu := block_unit a ha
    have hr := ring_change a hu
    exact ⟨hr, field_of_ring a hr, free_tail a hu,
      fun b hb => ⟨act_y hb, act_t b, act_x b⟩, fixed_iff a hu hr, fg_iff a⟩
  · intro k _ n r s f g
    constructor
    · rw [le_antisymm_iff, poly_le, poly_le]
    · rw [le_antisymm_iff, rat_le, rat_le]

