import OMAStatements.S_mo_344744_c2

open Matrix Filter Topology Finset
open OMA.S_mo_344744_c2
noncomputable section
namespace FlagProof

variable {E : Type}

/- 对所有代数线性泛函检验收敛，就能用分离泛函证明极限仍在原子空间内。
Good 要求乘上任意弱收敛列后仍有相应极限，便于处理行列式的乘积。 -/
def Weak (f : ℕ → E → ℚ) (b : E → ℚ) : Prop :=
  ∀ L : (E → ℚ) →ₗ[ℚ] ℚ, Tendsto (fun n => L (f n)) atTop (𝓝 (L b))

def Good (f : ℕ → E → ℚ) (b : E → ℚ) : Prop :=
  ∀ u v, Weak u v → Weak (fun n => f n * u n) (b * v)

lemma good_mul {f g : ℕ → E → ℚ} {b c} (h : Good f b) (k : Good g c) :
    Good (fun n => f n * g n) (b*c) := by
  intro u v huv
  simp only [mul_assoc]
  exact h _ _ (k _ _ huv)

lemma good_const (b : E → ℚ) : Good (fun _ => b) b := by
  intro u v huv L
  exact huv (L.comp (LinearMap.mul ℚ _ b))

lemma good_pow {f : ℕ → E → ℚ} {b} (h : Good f b) (m : ℕ) :
    Good (fun n => (f n)^m) (b^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact good_const _
  | succ m ih => simp only [pow_succ]; exact good_mul ih h

lemma good_prod {I : Type} (s : Finset I) (f : I → ℕ → E → ℚ) (b : I → E → ℚ)
    (h : ∀ i, Good (f i) (b i)) :
    Good (fun n => ∏ i ∈ s, f i n) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact good_const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact good_mul (h i) ih

lemma good_sum {I : Type} (s : Finset I) (f : I → ℕ → E → ℚ) (b : I → E → ℚ)
    (h : ∀ i, Good (f i) (b i)) :
    Good (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, b i) := by
  intro u v huv L
  simp only [Finset.sum_mul, map_sum]
  exact tendsto_finsetSum _ fun i _ => h i u v huv L

lemma Good.weak {f : ℕ → E → ℚ} {b} (h : Good f b) : Weak f b := by
  simpa only [mul_one] using h (fun _ => 1) 1 (fun _ => tendsto_const_nhds)

lemma Weak.mem {f : ℕ → E → ℚ} {b} (h : Weak f b)
    {W : Submodule ℚ (E → ℚ)} (hw : ∀ n, f n ∈ W) : b ∈ W := by
  by_contra hb
  obtain ⟨L, hL, hW⟩ := Submodule.exists_le_ker_of_notMem hb
  apply hL
  exact tendsto_nhds_unique (h L) (tendsto_const_nhds.congr
    (fun n => (show L (f n) = 0 from hW (hw n)).symm))

def t (n : ℕ) : ℚ := (1/2 : ℚ)^n
lemma tn (n : ℕ) : t n ≠ 0 := by unfold t; positivity

lemma good_small (m : ℤ) (hm : 0 < m) (a : E → ℚ) :
    Good (fun n => (t n ^ m) • a) 0 := by
  intro u v huv L
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp : Tendsto (fun n => t n ^ m) atTop (𝓝 0) := by
    lift m to ℕ using hm.le
    simp only [zpow_natCast]
    simpa [zero_pow (show m ≠ 0 by omega)] using ht.pow m
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, zero_mul, map_zero]
  simpa using hp.mul (good_const a u v huv L)

variable {g : ℕ}

def w : Ix g → ℤ
  | .inl i => (i.val : ℤ) - g
  | .inr i => g - (i.val : ℤ)

def e (r : Fin g) (i : Cut r) : Ix g := .inl i.val

lemma einj (r : Fin g) : Function.Injective (e r) :=
  fun _ _ h => Subtype.ext (Sum.inl.inj h)

def wt (r : Fin g) := ∑ i, w (e r i)

/- 对角元依次取 t^(i-g) 与 t^(g-i)。对每个阶数，最小的指数和
恰好由前缀列集取得。重复列在行列式展开中自动消失。 -/
lemma weight_min (r : Fin g) (p : Cut r → Ix g) (hp : Function.Injective p)
    (h : ¬ ∀ i, p i ∈ Set.range (e r)) : wt r < ∑ i, w (p i) := by
  classical
  let c : ℤ := (r.val : ℤ) - g
  let S := univ.image (e r)
  let T := univ.image p
  have hin : ∀ j ∈ S, w j ≤ c := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    have hi := i.property
    simp only [e, w, c]
    omega
  have hout : ∀ j ∉ S, c < w j := by
    rintro (i | i) hj
    · have hi : ¬ i ≤ r := fun hi => hj (mem_image.mpr ⟨⟨i,hi⟩, mem_univ _, rfl⟩)
      simp only [w, c]
      omega
    · simp only [w, c]
      omega
  have H : (∑ j ∈ S, (w j - c)) < ∑ j ∈ T, (w j - c) := by
    rw [← univ_inter S, ← univ_inter T, ← sum_ite_mem, ← sum_ite_mem]
    apply sum_lt_sum
    · intro j _
      split_ifs with hj hk hk
      · exact le_rfl
      · exact sub_nonpos.mpr (hin _ hj)
      · exact sub_nonneg.mpr (hout _ hj).le
      · exact le_rfl
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hs : p i ∉ S := by simpa [S] using hi
      have ht : p i ∈ T := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      exact ⟨p i, mem_univ _, by rw [if_neg hs, if_pos ht]; exact sub_pos.mpr (hout _ hs)⟩
  unfold S T at H
  rw [sum_image (einj r).injOn, sum_image hp.injOn, sum_sub_distrib, sum_sub_distrib (f := fun i => w (p i)) (g := fun _ => c)] at H
  unfold wt
  omega

lemma expand_det {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (A : Matrix I K ℚ) (B : Matrix K I ℚ) :
    (A * B).det = ∑ p : I → K, (A.submatrix id p).det * ∏ i, B (p i) i := by
  classical
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, Finset.sum_mul, submatrix_apply, id_eq, prod_mul_distrib, mul_assoc]
  rw [sum_comm]

open scoped Classical in
def mask (r : Fin g) (j : Ix g) : ℚ := if j ∈ Set.range (e r) then 1 else 0

def D (g n : ℕ) : Ix g → ℚ := fun j => t n ^ w j

def coeff (r : Fin g) (p : Cut r → Ix g) (Y : Big g) (x : GSp g) :=
  (x.val.submatrix (e r) p).det * ∏ i, Y (p i) (e r i)

lemma perMinor (r : Fin g) (a : Ix g → ℚ) (Y : Big g) (x : GSp g) :
    ((x.val * diagonal a * Y).submatrix (e r) (e r)).det =
    ∑ p : Cut r → Ix g, (∏ i, a (p i)) * coeff r p Y x := by
  rw [mul_assoc, submatrix_mul _ _ _ id _ Function.bijective_id, expand_det]
  apply sum_congr rfl
  intro p _
  simp only [submatrix_apply, id_eq, diagonal_mul, prod_mul_distrib, coeff,
    submatrix_submatrix, Function.comp_id, Function.id_comp]
  ring

lemma mask_det (r : Fin g) (Y : Big g) (x : GSp g) :
    ((x.val * diagonal (mask r) * Y).submatrix (e r) (e r)).det =
      (x.val.submatrix (e r) (e r)).det * (Y.submatrix (e r) (e r)).det := by
  classical
  rw [← det_mul]
  congr 1
  ext i j
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, submatrix_apply]
  symm
  apply Fintype.sum_of_injective (e r) (einj r)
  · intro j hj
    simp [mask, hj]
  · intro k
    simp [mask]

lemma prodD (r : Fin g) (p : Cut r → Ix g) (n : ℕ) :
    ∏ i, D g n (p i) = t n ^ (∑ i, w (p i)) := by
  suffices ∀ s : Finset (Cut r), ∏ i ∈ s, D g n (p i) = t n ^ (∑ i ∈ s, w (p i)) from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (tn n)]; rfl

lemma term_good (r : Fin g) (p : Cut r → Ix g) (Y : Big g) :
    Good (fun n => (t n ^ (-wt r) * ∏ i, D g n (p i)) • coeff r p Y)
      ((∏ i, mask r (p i)) • coeff r p Y) := by
  classical
  by_cases hp : Function.Injective p
  · simp_rw [prodD, ← zpow_add₀ (tn _)]
    by_cases h : ∀ i, p i ∈ Set.range (e r)
    · have hm : ∏ i, mask r (p i) = 1 :=
        prod_eq_one fun i _ => by simp [mask, h i]
      choose q hq using h
      have hq' : Function.Injective q := by
        intro i j hij
        apply hp
        rw [← hq i, ← hq j, hij]
      have hs : ∑ i, w (p i) = wt r := by
        simp_rw [← hq]
        exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hq'))
          (fun i => w (e r i))
      simp only [hm, hs, neg_add_cancel, zpow_zero, one_smul]
      exact good_const _
    · have hm : ∏ i, mask r (p i) = 0 := by
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact prod_eq_zero (mem_univ i) (by simp [mask, hi])
      rw [hm, zero_smul]
      exact good_small _ (by have := weight_min r p hp h; omega) _
  · have hz : coeff r p Y = 0 := by
      unfold Function.Injective at hp
      push Not at hp
      obtain ⟨i,j,hij,hne⟩ := hp
      funext x
      unfold coeff
      rw [det_zero_of_column_eq hne (by intro k; simp [hij]), zero_mul]
      rfl
    simp only [hz, smul_zero]
    exact good_const _

lemma minor_good (r : Fin g) (Y : Big g) :
    Good (fun n (z : GSp g) => (t n ^ (-wt r)) *
      ((z.val * diagonal (D g n) * Y).submatrix (e r) (e r)).det)
      (fun z => (z.val.submatrix (e r) (e r)).det * (Y.submatrix (e r) (e r)).det) := by
  have H := good_sum univ _ _ (fun p => term_good r p Y)
  convert H using 1
  · funext n z
    rw [perMinor]
    simp only [mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · funext z
    rw [← mask_det, perMinor]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def tor (g n : ℕ) : (Mat g)ˣ where
  val := diagonal fun i => D g n (.inl i)
  inv := diagonal fun i => (D g n (.inl i))⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp only [D, mul_inv_cancel₀ (zpow_ne_zero _ (tn n)), diagonal_one]
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp only [D, inv_mul_cancel₀ (zpow_ne_zero _ (tn n)), diagonal_one]

lemma tor_val (n : ℕ) : (levi (tor g n)).val = diagonal (D g n) := by
  change fromBlocks (diagonal (fun i : Fin g => D g n (.inl i))) 0 0 (diagonal (fun i => (D g n (.inl i))⁻¹))ᵀ = _
  rw [diagonal_transpose, fromBlocks_diagonal]
  congr 1
  funext i
  cases i with
  | inl => rfl
  | inr i =>
    change (t n ^ ((i.val : ℤ)-g))⁻¹ = t n ^ ((g : ℤ)-i.val)
    rw [← _root_.zpow_neg, neg_sub]

def normalize (d : Fin g → ℕ) (n : ℕ) := ∏ r, (t n ^ (-wt r)) ^ d r

lemma highest_eq (d : Fin g → ℕ) (z : GSp g) :
    highest d z = ∏ r, (z.val.submatrix (e r) (e r)).det ^ d r := rfl

lemma gen_limit (d : Fin g → ℕ) (y : GSp g) :
    Weak (fun n => normalize d n • shift (levi (tor g n)) (shift y (highest d)))
      (highest d y • highest d) := by
  have h := (good_prod univ _ _ (fun r => good_pow (minor_good r y.val) (d r))).weak
  convert h using 1
  · funext n z
    simp only [Pi.smul_apply, smul_eq_mul, shift, highest_eq, Submonoid.coe_mul,
      tor_val, normalize, Finset.prod_apply, Pi.pow_apply, mul_pow, prod_mul_distrib]
  · funext z
    simp only [Pi.smul_apply, smul_eq_mul, highest_eq, Finset.prod_apply, Pi.pow_apply,
      mul_pow, prod_mul_distrib]
    rw [mul_comm]

/- 对角平移经归一化后趋向秩一算子 f ↦ f(1) • highest d。
任意非零向量经适当平移后在 1 处非零，故可由其轨道生成最高权向量。 -/
lemma projection {d : Fin g → ℕ} {f} (hf : f ∈ V d) :
    Weak (fun n => normalize d n • shift (levi (tor g n)) f)
      (f 1 • highest d) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    simpa only [shift, one_mul] using gen_limit d y
  | zero =>
    have hz : ∀ a : GSp g, shift a 0 = 0 := fun _ => rfl
    simp only [hz, smul_zero, Pi.zero_apply, zero_smul]
    exact fun _ => tendsto_const_nhds
  | add x y _ _ hx hy =>
    intro L
    have ha : ∀ a : GSp g, shift a (x+y) = shift a x + shift a y := fun _ => rfl
    simp only [ha, smul_add, Pi.add_apply, add_smul, map_add]
    exact (hx L).add (hy L)
  | smul a x _ hx =>
    intro L
    have hs : ∀ b : GSp g, shift b (a • x) = a • shift b x := fun _ => rfl
    simp only [hs, smul_comm _ a, Pi.smul_apply, smul_eq_mul, mul_smul, map_smul]
    simpa only [map_smul, smul_eq_mul] using (hx L).const_mul a

lemma eigen (d : Fin g → ℕ) (n : ℕ) :
    normalize d n • shift (tor g n).val (flag d) = flag d := by
  funext x
  simp only [normalize, Pi.smul_apply, smul_eq_mul, shift, flag, ← prod_mul_distrib, ← mul_pow]
  refine prod_congr rfl fun r _ => ?_
  congr 1
  have hm : minor r (x * (tor g n).val) = (∏ i, D g n (e r i)) * minor r x := by
    unfold minor
    rw [← det_mul_row]
    congr 1
    ext i j
    rw [submatrix_apply, show (tor g n).val = diagonal (fun i => D g n (.inl i)) from rfl,
      mul_diagonal, of_apply, submatrix_apply, mul_comm]
    rfl
  rw [hm, prodD, ← mul_assoc, ← zpow_add₀ (tn n)]
  unfold wt
  rw [neg_add_cancel, zpow_zero, one_mul]

section Cyclic
variable {M H : Type} [Monoid M] [Monoid H]

def orbit (a : H → M) (v : M → ℚ) :=
  Submodule.span ℚ (Set.range fun b => shift (a b) v)

lemma shift_shift (a b : M) (f : M → ℚ) :
    shift a (shift b f) = shift (a*b) f := by
  funext x
  simp [shift, mul_assoc]

lemma cyclic_mem (a : H → M) (ha : a 1 = 1) (v : M → ℚ) : v ∈ orbit a v :=
  Submodule.subset_span ⟨1, by funext x; simp [shift, ha]⟩

lemma stable {a : H → M} (ha : ∀ b c, a (b*c) = a b * a c)
    {v f : M → ℚ} (hf : f ∈ orbit a v) (b : H) : shift (a b) f ∈ orbit a v := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    exact Submodule.subset_span ⟨b*c, by simp only [ha, shift_shift]⟩
  | zero => exact (orbit a v).zero_mem
  | add x y _ _ hx hy => exact (orbit a v).add_mem hx hy
  | smul r x _ hx => exact (orbit a v).smul_mem r hx

lemma orbit_le {a : H → M} (ha : ∀ b c, a (b*c) = a b * a c)
    {v f : M → ℚ} (hf : f ∈ orbit a v) : orbit a f ≤ orbit a v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact stable ha hf b

end Cyclic

lemma flag_one (d : Fin g → ℕ) : flag d 1 = 1 := by
  unfold flag minor
  apply prod_eq_one
  intro r _
  rw [submatrix_one _ Subtype.val_injective, det_one, one_pow]

lemma highest_one (d : Fin g → ℕ) : highest d 1 = 1 := by
  have h : topBlock (1 : GSp g) = 1 := submatrix_one _ Sum.inl_injective
  rw [highest, h, flag_one]

lemma gl_mem (d : Fin g → ℕ) : flag d ∈ rho d :=
  cyclic_mem (fun a : (Mat g)ˣ => a.val) rfl _

lemma v_mem (d : Fin g → ℕ) : highest d ∈ V d :=
  cyclic_mem id rfl _

lemma v_stable {d : Fin g → ℕ} {f} (hf : f ∈ V d) (a : GSp g) :
    shift a f ∈ V d := stable (a := id) (fun _ _ => rfl) hf a

lemma v_simple (d : Fin g → ℕ) : Simple id (V d) := by
  constructor
  · refine (Submodule.ne_bot_iff _).mpr ⟨_, v_mem d, fun h => ?_⟩
    simpa [highest_one] using congrFun h 1
  intro f hf hne
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := Function.ne_iff.mp hne
  refine le_antisymm (orbit_le (a := id) (fun _ _ => rfl) hf)
    (orbit_le (a := id) (fun _ _ => rfl) ?_)
  have h1 : shift y f 1 ≠ 0 := by simpa [shift] using hy
  apply ((orbit id f).smul_mem_iff h1).mp
  apply (projection (v_stable hf y)).mem
  intro n
  apply Submodule.smul_mem
  rw [shift_shift]
  exact Submodule.subset_span ⟨_, rfl⟩

def inc (g : ℕ) : (Mat g → ℚ) →ₗ[ℚ] (GSp g → ℚ) where
  toFun f z := f (topBlock z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inc_shift (f : Mat g → ℚ) (a : (Mat g)ˣ) :
    inc g (shift a.val f) = shift (levi a) (inc g f) := by
  funext z
  change f (z.val.toBlocks₁₁ * a.val) =
    f ((z.val * fromBlocks a.val 0 0 (contr a)).toBlocks₁₁)
  congr 1
  generalize z.val = X
  conv_rhs => arg 1; lhs; rw [← fromBlocks_toBlocks X]
  rw [fromBlocks_multiply, Matrix.mul_zero, add_zero]
  rfl

lemma inc_ok (d : Fin g → ℕ) : Intertwines d (fun a => a.val) (inc g) := by
  intro f hf
  refine ⟨?_, inc_shift f⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [inc_shift]
    exact v_stable (v_mem d) _
  | zero => rw [map_zero]; exact (V d).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (V d).add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact (V d).smul_mem r hx

lemma gl_cont {d : Fin g → ℕ} {f} (hf : f ∈ rho d) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    unfold shift flag minor
    apply continuous_finsetProd
    intro r _
    exact (((continuous_id.matrix_mul continuous_const).matrix_submatrix _ _).matrix_det).pow _
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact continuous_const.smul hx

/- 每条直线 X + tI 上只有有限个奇异点，故可逆矩阵上的取值决定这些多项式函数。 -/
lemma detect {d : Fin g → ℕ} {f} (hf : f ∈ rho d)
    (h : ∀ a : (Mat g)ˣ, f a.val = 0) : f = 0 := by
  funext X
  let P := fun r : ℚ => algebraMap ℚ (Mat g) r - (-X)
  have hc : Continuous P := by
    simp only [P, Algebra.algebraMap_eq_smul_one]
    fun_prop
  have ht : Tendsto (fun r => f (P r)) (𝓝[≠] (0 : ℚ)) (𝓝 (f X)) := by
    simpa only [ContinuousWithinAt, Function.comp_def, P, map_zero, zero_sub, neg_neg] using ((gl_cont hf).comp hc).continuousAt (x := (0 : ℚ)) |>.continuousWithinAt
      (s := {(0 : ℚ)}ᶜ)
  have he : ∀ᶠ r in 𝓝[≠] (0 : ℚ), r ∉ spectrum ℚ (-X) := by
    have hfin : (spectrum ℚ (-X) \ {0}).Finite := (Matrix.finite_spectrum _).sdiff
    have hh : (spectrum ℚ (-X) \ {0})ᶜ ∈ 𝓝 (0 : ℚ) :=
      hfin.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh, self_mem_nhdsWithin] with r hr hr'
    exact fun hmem => hr ⟨hmem,hr'⟩
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [he] with r hr
  have hu : IsUnit (P r) := not_not.mp (spectrum.mem_iff.not.mp hr)
  exact h hu.unit

lemma inc_inj (d : Fin g → ℕ) : Set.InjOn (inc g) (rho d) := by
  intro f hf k hk he
  apply sub_eq_zero.mp
  apply detect ((rho d).sub_mem hf hk)
  intro a
  exact sub_eq_zero.mpr (congrFun he (levi a))

lemma gl_simple (d : Fin g → ℕ) : Simple (fun a : (Mat g)ˣ => a.val) (rho d) := by
  constructor
  · refine (Submodule.ne_bot_iff _).mpr ⟨_, gl_mem d, fun h => ?_⟩
    simpa [flag_one] using congrFun h 1
  intro f hf hne
  let W := orbit (fun a : (Mat g)ˣ => a.val) f
  have hw : W ≤ rho d := orbit_le Units.val_mul hf
  refine le_antisymm hw (orbit_le Units.val_mul ?_)
  have hn : ∃ a : (Mat g)ˣ, f a.val ≠ 0 := by
    by_contra! h
    exact hne (detect hf h)
  obtain ⟨a,ha⟩ := hn
  let u := shift a.val f
  have hu : u ∈ W := Submodule.subset_span ⟨a,rfl⟩
  have h1 : inc g u 1 ≠ 0 := by
    have hh : topBlock (1 : GSp g) = 1 := submatrix_one _ Sum.inl_injective
    change f (topBlock (1 : GSp g) * a.val) ≠ 0
    rwa [hh, one_mul]
  have hmem : inc g (flag d) ∈ W.map (inc g) := by
    apply ((W.map (inc g)).smul_mem_iff h1).mp
    apply (projection ((inc_ok d u (hw hu)).1)).mem
    intro n
    apply Submodule.smul_mem
    exact Submodule.mem_map.mpr ⟨_, stable Units.val_mul hu (tor g n), inc_shift _ _⟩
  obtain ⟨k,hk,he⟩ := Submodule.mem_map.mp hmem
  exact (inc_inj d (hw hk) (gl_mem d) he) ▸ hk

/- 等变映射在循环向量上的取值必被上述投影固定，因而只差一个标量。 -/
lemma gl_once (d : Fin g → ℕ) : OccursOnce d (fun a => a.val) := by
  refine ⟨inc g, inc_ok d, inc_inj d, ?_⟩
  intro T hT
  let c := T (flag d) 1
  have top_eq : T (flag d) = c • highest d := by
    have h := projection (hT _ (gl_mem d)).1
    have he : ∀ n, normalize d n • shift (levi (tor g n)) (T (flag d)) = T (flag d) := by
      intro n
      rw [← (hT _ (gl_mem d)).2, ← map_smul, eigen]
    funext z
    have hz := h (LinearMap.proj z)
    simp_rw [he] at hz
    exact tendsto_nhds_unique tendsto_const_nhds hz
  refine ⟨c, ?_⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    change T (shift a.val (flag d)) = c • inc g (shift a.val (flag d))
    rw [(hT _ (gl_mem d)).2, inc_shift, top_eq]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/- 交换两块的矩阵具有乘子 -1。它正规化 GL 因子，共轭作用为逆转置。 -/
def flipG (g : ℕ) : GSp g :=
  ⟨fromBlocks 0 1 1 0, -1, by norm_num, by
    simp [OMA.S_mo_344744_c2.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]⟩

def dualGL (a : (Mat g)ˣ) : (Mat g)ˣ where
  val := contr a
  inv := a.valᵀ
  val_inv := by rw [contr, ← transpose_mul, Units.mul_inv, transpose_one]
  inv_val := by rw [contr, ← transpose_mul, Units.inv_mul, transpose_one]

lemma double (a : (Mat g)ˣ) : contr (dualGL a) = a.val := transpose_transpose _

lemma commute_flip (a : (Mat g)ˣ) :
    flipG g * levi a = levi (dualGL a) * flipG g := by
  apply Subtype.ext
  change fromBlocks 0 1 1 0 * fromBlocks a.val 0 0 (contr a) =
    fromBlocks (contr a) 0 0 (contr (dualGL a)) * fromBlocks 0 1 1 0
  simp [fromBlocks_multiply, double]

def flipL (g : ℕ) : (GSp g → ℚ) →ₗ[ℚ] (GSp g → ℚ) where
  toFun := shift (flipG g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flip_twice (f : GSp g → ℚ) : flipL g (flipL g f) = f := by
  have hh : flipG g * flipG g = 1 := by
    apply Subtype.ext
    change (fromBlocks 0 1 1 0 : Big g) * fromBlocks 0 1 1 0 = 1
    simp [fromBlocks_multiply, fromBlocks_one]
  change shift _ (shift _ _) = _
  rw [shift_shift, hh]
  funext z
  simp [shift]

lemma flip_eq (a : (Mat g)ˣ) (f : GSp g → ℚ) :
    flipL g (shift (levi a) f) = shift (levi (dualGL a)) (flipL g f) := by
  change shift _ (shift _ _) = shift _ (shift _ _)
  rw [shift_shift, shift_shift, commute_flip]

lemma dual_simple (d : Fin g → ℕ) : Simple contr (rho d) := by
  refine ⟨(gl_simple d).1, ?_⟩
  intro f hf hne
  have hr : Set.range (fun a : (Mat g)ˣ => shift (contr a) f) =
      Set.range (fun a : (Mat g)ˣ => shift a.val f) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨dualGL a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨dualGL a, by simp only [double]⟩
  rw [hr]
  exact (gl_simple d).2 f hf hne

lemma dual_once (d : Fin g → ℕ) : OccursOnce d contr := by
  obtain ⟨F,hF,hI,hU⟩ := gl_once d
  refine ⟨(flipL g).comp F, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨v_stable (hF f hf).1 _, ?_⟩
    intro a
    simp only [LinearMap.comp_apply]
    change flipL g (F (shift (dualGL a).val f)) = _
    rw [(hF f hf).2]
    have he : dualGL (dualGL a) = a := Units.ext (double a)
    rw [flip_eq, he]
  · intro f hf k hk he
    apply hI hf hk
    simpa only [LinearMap.comp_apply, flip_twice] using congrArg (flipL g) he
  · intro T hT
    have hT' : Intertwines d (fun a => a.val) ((flipL g).comp T) := by
      intro f hf
      refine ⟨v_stable (hT f hf).1 _, ?_⟩
      intro a
      simp only [LinearMap.comp_apply]
      have h := (hT f hf).2 (dualGL a)
      rw [double] at h
      have he : dualGL (dualGL a) = a := Units.ext (double a)
      rw [h, flip_eq, he]
    obtain ⟨c,hc⟩ := hU _ hT'
    exact ⟨c, fun f hf => by
      simpa only [LinearMap.comp_apply, flip_twice, map_smul] using congrArg (flipL g) (hc f hf)⟩

/- 用坐标多项式族的公共有限维子空间证明有限维性。 -/
section Families
variable {A I : Type}

def SmallFamily (f : A → E → ℚ) :=
  ∃ W : Submodule ℚ (E → ℚ), W.FG ∧ ∀ a, f a ∈ W

lemma small_line (b : E → ℚ) (c : A → ℚ) :
    SmallFamily (fun a x => b x * c a) := by
  refine ⟨_, Submodule.fg_span_singleton b, fun a => Submodule.mem_span_singleton.mpr
    ⟨c a, ?_⟩⟩
  funext x
  exact mul_comm _ _

lemma small_const (b : E → ℚ) : SmallFamily (fun _ : A => b) :=
  ⟨_, Submodule.fg_span_singleton b, fun _ => Submodule.mem_span_singleton_self _⟩

lemma small_sum (s : Finset I) (u : I → A → E → ℚ) (h : ∀ i, SmallFamily (u i)) :
    SmallFamily (fun a x => ∑ i ∈ s, u i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact small_const _
  | @insert i s hi ih =>
    obtain ⟨V,hv,hV⟩ := h i
    obtain ⟨W,hw,hW⟩ := ih
    simp only [sum_insert hi]
    exact ⟨_, hv.sup hw, fun a => Submodule.add_mem_sup (hV a) (hW a)⟩

lemma small_prod (s : Finset I) (u : I → A → E → ℚ) (h : ∀ i, SmallFamily (u i)) :
    SmallFamily (fun a x => ∏ i ∈ s, u i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact small_const _
  | @insert i s hi ih =>
    obtain ⟨V,hv,hV⟩ := h i
    obtain ⟨W,hw,hW⟩ := ih
    simp only [prod_insert hi]
    exact ⟨_, hv.mul hw, fun a => Submodule.mul_mem_mul (hV a) (hW a)⟩

lemma small_power {u : A → E → ℚ} (h : SmallFamily u) (n : ℕ) :
    SmallFamily (fun a x => u a x ^ n) := by
  obtain ⟨V,hv,hV⟩ := h
  exact ⟨_, hv.pow n, fun a => V.pow_mem_pow (hV a) n⟩

end Families

lemma v_finite (d : Fin g → ℕ) : FiniteDimensional ℚ (V d) := by
  have h : SmallFamily (fun a : GSp g => shift a (highest d)) := by
    refine small_prod univ (fun r (a x : GSp g) =>
      ((x.val * a.val).submatrix (e r) (e r)).det ^ d r) ?_
    intro r
    refine small_power (u := fun (a x : GSp g) =>
      ((x.val * a.val).submatrix (e r) (e r)).det) ?_ (d r)
    have h : SmallFamily (fun (a x : GSp g) =>
        ((x.val * diagonal (fun _ => 1) * a.val).submatrix (e r) (e r)).det) := by
      simp only [perMinor, prod_const_one, one_mul, coeff]
      exact small_sum univ _ (fun p : Cut r → Ix g =>
        small_line (fun x : GSp g => (x.val.submatrix (e r) p).det)
          (fun a : GSp g => ∏ i, a.val (p i) (e r i)))
    simpa only [diagonal_one, Matrix.mul_one] using h
  obtain ⟨W,hw,hW⟩ := h
  apply Module.Finite.iff_fg.mpr
  apply hw.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact hW a

lemma gl_finite (d : Fin g → ℕ) : FiniteDimensional ℚ (rho d) := by
  let _ := v_finite d
  let F : rho d →ₗ[ℚ] V d := (inc g).restrict (fun f hf => (inc_ok d f hf).1)
  apply Module.Finite.of_injective F
  intro x y he
  exact Subtype.ext (inc_inj d x.property y.property (congrArg Subtype.val he))

lemma minor_upper {a : Mat g} (ha : a.IsUpperTriangular) (r : Fin g) (X : Mat g) :
    minor r (X*a) = minor r X * ∏ i : Cut r, a i.val i.val := by
  let u : Cut r → Fin g := Subtype.val
  have hh : (X*a).submatrix u u = X.submatrix u u * a.submatrix u u := by
    ext i j
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective u Subtype.val_injective
    · intro k hk
      have h : j.val < k := lt_of_le_of_lt j.property (lt_of_not_ge fun h => hk ⟨⟨k,h⟩,rfl⟩)
      rw [show a k (u j) = 0 from ha h, mul_zero]
    · intro k
      rfl
  have ha' : (a.submatrix u u).IsUpperTriangular := by
    intro i j hij
    exact ha (show u j < u i from hij)
  unfold minor
  rw [hh, det_mul, det_of_isUpperTriangular ha']
  rfl

lemma flag_upper (d : Fin g → ℕ) {a : Mat g} (ha : a.IsUpperTriangular) (X : Mat g) :
    flag d (X*a) = character d a.diag * flag d X := by
  simp only [flag, minor_upper ha, mul_pow, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  unfold character weight
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm (f := fun i r => a.diag i ^ (if i ≤ r then d r else 0))]
  apply prod_congr rfl
  intro r _
  rw [← prod_pow]
  apply Fintype.prod_of_injective (Subtype.val : Cut r → _) Subtype.val_injective
  · intro i hi
    have h : ¬ i ≤ r := fun h => hi ⟨⟨i,h⟩,rfl⟩
    rw [if_neg h, pow_zero]
  · intro i
    rw [if_pos i.property]
    rfl

lemma top_upper (x b : GSp g) (hb : b.val.toBlocks₂₁ = 0) :
    topBlock (x*b) = topBlock x * topBlock b := by
  change (x.val * b.val).toBlocks₁₁ = x.val.toBlocks₁₁ * b.val.toBlocks₁₁
  conv_lhs =>
    arg 1
    rw [← fromBlocks_toBlocks x.val, ← fromBlocks_toBlocks b.val, hb, fromBlocks_multiply,
      Matrix.mul_zero, add_zero]
  rfl

lemma inv_upper {a : (Mat g)ˣ} (ha : a.val.IsUpperTriangular) :
    a⁻¹.val.IsUpperTriangular := by
  let _ := a.invertible
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular ha

lemma inv_diag {a : (Mat g)ˣ} (ha : a.val.IsUpperTriangular) (i : Fin g) :
    a⁻¹.val i i = (a.val i i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h : (a⁻¹.val * a.val) i i = 1 := by simp
  rw [Matrix.mul_apply, sum_eq_single i] at h
  · exact h
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hl|hl
    · rw [show a⁻¹.val i j = 0 from inv_upper ha hl, zero_mul]
    · rw [show a.val j i = 0 from ha hl, mul_zero]
  · simp

def revM (g : ℕ) : Mat g := Fin.revPerm.permMatrix ℚ

lemma rev_sq (g : ℕ) : revM g * revM g = 1 := by
  unfold revM
  rw [← permMatrix_mul]
  have he : (Fin.revPerm (n := g)) * Fin.revPerm = 1 := by
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  rw [he]
  simp

lemma rev_conj (A : Mat g) :
    revM g * A * revM g = A.submatrix Fin.rev Fin.rev := by
  unfold revM Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

lemma dual_high (d : Fin g → ℕ) (a : (Mat g)ˣ) (ha : a.val.IsUpperTriangular) :
    shift (contr a) (shift (revM g) (flag d)) =
      character d (fun i => (a.val i.rev i.rev)⁻¹) • shift (revM g) (flag d) := by
  let B := revM g * contr a * revM g
  have hb : B.IsUpperTriangular := by
    unfold B
    rw [rev_conj]
    intro i j hij
    exact inv_upper ha (show i.rev < j.rev from Fin.rev_lt_rev.mpr hij)
  have hd : B.diag = fun i => (a.val i.rev i.rev)⁻¹ := by
    unfold B
    rw [rev_conj]
    funext i
    exact inv_diag ha _
  funext X
  change flag d (X * contr a * revM g) =
    character d _ * flag d (X * revM g)
  have he : X * contr a * revM g = X * revM g * B := by
    unfold B
    simp only [← mul_assoc, mul_assoc X (revM g) (revM g), rev_sq, mul_one]
  rw [he, flag_upper d hb, hd]

lemma weights (d : Fin g → ℕ) : HighestWeights d := by
  refine ⟨⟨v_mem d, ?_, ?_⟩, ⟨gl_mem d, ?_, ?_⟩, shift (revM g) (flag d), ?_, ?_, dual_high d⟩
  · intro he
    simpa [highest_one] using congrFun he 1
  · intro b hb ha
    funext x
    simp only [shift, highest, top_upper x b hb, flag_upper d ha, Pi.smul_apply, smul_eq_mul]
  · intro he
    simpa [flag_one] using congrFun he 1
  · intro a ha
    funext x
    exact flag_upper d ha x
  · exact Submodule.subset_span ⟨⟨revM g, revM g, rev_sq g, rev_sq g⟩,rfl⟩
  · intro he
    simpa [shift, rev_sq, flag_one] using congrFun he (revM g)

lemma group_model (g : ℕ) : GroupModel g := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let A := x.val
    let K := OMA.S_mo_344744_c2.J g
    obtain ⟨c,hc,hA⟩ := x.property
    change Aᵀ * K * A = c • K at hA
    have hK : (-K) * K = 1 := by
      simp [K, OMA.S_mo_344744_c2.J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_one]
    let B := c⁻¹ • ((-K) * (Aᵀ * K))
    have hB : B * A = 1 := by
      unfold B
      rw [Matrix.smul_mul, mul_assoc, hA, Matrix.mul_smul, hK, inv_smul_smul₀ hc]
    have hab : A * B = 1 := mul_eq_one_comm.mp hB
    have hb : B ∈ GSp g := by
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      change Bᵀ * K * B = c⁻¹ • K
      have h : Bᵀ * (Aᵀ * K * A) * B = K := by
        rw [← mul_assoc, ← mul_assoc, ← transpose_mul, hab, transpose_one, one_mul,
          mul_assoc, hab, mul_one]
      rw [hA] at h
      conv_lhs at h => lhs; rw [Matrix.mul_smul]
      rw [Matrix.smul_mul] at h
      exact (inv_smul_smul₀ hc (Bᵀ * K * B)).symm.trans (congrArg (c⁻¹ • ·) h)
    exact ⟨⟨x, ⟨B,hb⟩, Subtype.ext hab, Subtype.ext hB⟩, rfl⟩
  · intro a b h
    exact Units.ext (congrArg topBlock h)
  · apply Subtype.ext
    simp [levi, contr, fromBlocks_one]
  · simp [contr]
  · intro a b
    have hc : contr (a*b) = contr a * contr b := by
      simp only [contr, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
    refine ⟨Subtype.ext ?_, hc⟩
    simp only [levi, hc, Submonoid.coe_mul, Units.val_mul, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

end FlagProof

open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_344744_c2.main := by
  intro g _
  refine ⟨group_model g, ?_⟩
  intro d
  exact ⟨v_finite d, gl_finite d, weights d, v_simple d, gl_simple d, dual_simple d,
    gl_once d, dual_once d⟩
