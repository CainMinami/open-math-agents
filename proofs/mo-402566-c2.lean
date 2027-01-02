import OMAStatements.S_mo_402566_c2

open OMA.S_mo_402566_c2 MeasureTheory
open Function

namespace OMA.S_mo_402566_c2.Space
noncomputable section

variable {M N : Space} {L r s : ℝ} {m n : ℕ}

private lemma intC {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma scaleL (M : Space) (c : ℝ) (f g : M.X → ℝ) :
    M.pair (fun x => c * f x) g = c * M.pair f g := by
  simp only [pair, mul_assoc, integral_const_mul]

private lemma scaleR (M : Space) (c : ℝ) (f g : M.X → ℝ) :
    M.pair f (fun x => c * g x) = c * M.pair f g := by
  simp only [pair, mul_left_comm (f _) c, integral_const_mul]

private lemma pairSub {f g t : M.X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (ht : Continuous t) :
    M.pair (fun x => f x - g x) t = M.pair f t - M.pair g t := by
  simp only [pair, sub_mul]
  exact integral_sub (intC (hf.mul ht)) (intC (hg.mul ht))

private lemma pairSum {f : Fin m → M.X → ℝ} {t : M.X → ℝ}
    (hf : ∀ i, Continuous (f i)) (ht : Continuous t) :
    M.pair (fun x => ∑ i, f i x) t = ∑ i, M.pair (f i) t := by
  simp only [pair, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => intC ((hf i).mul ht)

private lemma Graph.sub {f g a b : M.X → ℝ} (hf : M.Graph f a) (hg : M.Graph g b) :
    M.Graph (fun x => f x - g x) (fun x => a x - b x) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun t z ht => ?_⟩
  rw [pairSub hf.1 hg.1 ht.2.1, pairSub hf.2.1 hg.2.1 ht.1.continuous,
    hf.2.2 t z ht, hg.2.2 t z ht]

private lemma Graph.sum {f a : Fin m → M.X → ℝ} (h : ∀ i, M.Graph (f i) (a i)) :
    M.Graph (fun x => ∑ i, f i x) (fun x => ∑ i, a i x) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).1,
    continuous_finsetSum _ fun i _ => (h i).2.1, fun t z ht => ?_⟩
  rw [pairSum (fun i => (h i).1) ht.2.1, pairSum (fun i => (h i).2.1) ht.1.continuous]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2 t z ht

private lemma Eig.scaled {f : M.X → ℝ} (hf : M.Eig s f) (c : ℝ)
    (hc : s ≠ r → c = 0) : M.Eig r (fun x => c * f x) := by
  have h := continuous_const (y := c) |>.mul hf.1
  refine ⟨h, continuous_const.mul h, fun t z ht => ?_⟩
  rw [scaleL, hf.2.2 t z ht, scaleL, scaleL, scaleL]
  by_cases e : s = r
  · rw [e, mul_left_comm]
  · simp [hc e]

private lemma Eig.sum {f : Fin m → M.X → ℝ} (h : ∀ i, M.Eig r (f i)) :
    M.Eig r (fun x => ∑ i, f i x) := by
  unfold Eig
  simp only [Finset.mul_sum]
  exact Graph.sum (f := f) (a := fun i x => r * f i x) h

private lemma Low.ct (A : M.Low L m) (i : Fin m) : Continuous (A.vec i) := (A.eig i).1

private lemma Low.read (A : M.Low L m) (c : Fin m → ℝ) (i : Fin m) :
    M.pair (fun x => ∑ j, c j * A.vec j x) (A.vec i) = c i := by
  rw [pairSum (f := fun j x => c j * A.vec j x)
    (fun j => continuous_const.mul (A.ct j)) (A.ct i)]
  simp [scaleL, A.ortho]

private lemma Low.expand (A : M.Low L m) {f : M.X → ℝ} (hf : M.Eig r f) (hr : r ≤ L) :
    (∀ i, A.val i ≠ r → M.pair f (A.vec i) = 0) ∧
    ∀ x, f x = ∑ i, M.pair f (A.vec i) * A.vec i x := by
  have supp : ∀ i, A.val i ≠ r → M.pair f (A.vec i) = 0 := by
    intro i hi
    have e := hf.2.2 _ _ (A.test i)
    rw [scaleR, scaleL] at e
    exact (mul_eq_zero.mp (show (A.val i - r) * M.pair f (A.vec i) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hi)
  refine ⟨supp, ?_⟩
  let g := fun x => ∑ i, M.pair f (A.vec i) * A.vec i x
  have hg : M.Eig r g := Eig.sum (f := fun i x => M.pair f (A.vec i) * A.vec i x)
    fun i => (A.eig i).scaled _ (supp i)
  have hd : M.Eig r (fun x => f x - g x) := by
    unfold Eig
    simp only [mul_sub]
    exact Graph.sub hf hg
  have hz := A.gap _ _ hd (by
    intro i
    rw [pairSub hf.1 hg.1 (A.ct i), show M.pair g (A.vec i) = M.pair f (A.vec i) from
      A.read (fun j => M.pair f (A.vec j)) i, sub_self]) (by
    rw [scaleR]
    apply mul_le_mul_of_nonneg_right hr
    exact integral_nonneg fun _ => mul_self_nonneg _)
  exact fun x => sub_eq_zero.mp (congrFun hz x)

variable {u v : M.X → N.X → ℝ}

private lemma ProductEig.sub (hu : M.ProductEig N r u) (hv : M.ProductEig N r v) :
    M.ProductEig N r (fun x y => u x y - v x y) := by
  obtain ⟨cu, a, b, ca, cb, ha, hb, e⟩ := hu
  obtain ⟨cv, d, k, cd, ck, hd, hk, w⟩ := hv
  refine ⟨cu.sub cv, fun x y => a x y - d x y, fun x y => b x y - k x y,
    ca.sub cd, cb.sub ck, fun y => (ha y).sub (hd y), fun x => (hb x).sub (hk x), ?_⟩
  intro x y
  rw [mul_sub, ← e, ← w]
  ring

private lemma ProductEig.sum {f : Fin m → M.X → N.X → ℝ}
    (h : ∀ i, M.ProductEig N r (f i)) :
    M.ProductEig N r (fun x y => ∑ i, f i x y) := by
  choose a b hab using fun i => (h i).2
  refine ⟨continuous_finsetSum _ fun i _ => (h i).1,
    fun x y => ∑ i, a i x y, fun x y => ∑ i, b i x y,
    continuous_finsetSum _ fun i _ => (hab i).1,
    continuous_finsetSum _ fun i _ => (hab i).2.1, ?_, ?_, ?_⟩
  · intro y
    exact Graph.sum (f := fun i x => f i x y) (a := fun i x => a i x y)
      fun i => (hab i).2.2.1 y
  · intro x
    exact Graph.sum (f := fun i => f i x) (a := fun i => b i x)
      fun i => (hab i).2.2.2.1 x
  · intro x y
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hab i).2.2.2.2 x y

private lemma tensor {f : M.X → ℝ} {g : N.X → ℝ} {t : ℝ}
    (hf : M.Eig s f) (hg : N.Eig t g) (he : s + t = r) :
    M.ProductEig N r (fun x y => f x * g y) := by
  have h : Continuous (uncurry fun x y => f x * g y) :=
    (hf.1.comp continuous_fst).mul (hg.1.comp continuous_snd)
  refine ⟨h, fun x y => s * (f x * g y), fun x y => t * (f x * g y),
    continuous_const.mul h, continuous_const.mul h, ?_, ?_, ?_⟩
  · intro y
    simp only [mul_comm (f _) (g y)]
    exact hf.scaled (r := s) (g y) (fun e => (e rfl).elim)
  · exact fun x => hg.scaled (r := t) (f x) (fun e => (e rfl).elim)
  · intro x y
    rw [← add_mul, he]

private lemma param (M N : Space) {w : M.X → N.X → ℝ} (h : Continuous (uncurry w)) :
    Continuous (fun y => ∫ x, w x y ∂M.μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := M.μ)
      (f := fun y x => w x y) (h.comp continuous_swap) isCompact_univ)

private def proj (M N : Space) (u : M.X → N.X → ℝ) (f : M.X → ℝ) (y : N.X) :=
  M.pair (fun x => u x y) f

private lemma projCt {f : M.X → ℝ} (hu : Continuous (uncurry u)) (hf : Continuous f) :
    Continuous (proj M N u f) :=
  param M N (w := fun x y => u x y * f x) (hu.mul (hf.comp continuous_fst))

private lemma swapPair {f : M.X → ℝ} {g : N.X → ℝ}
    (hu : Continuous (uncurry u)) (hf : Continuous f) (hg : Continuous g) :
    N.pair (proj M N u f) g = ∫ x, N.pair (u x) g * f x ∂M.μ := by
  have h : Continuous (uncurry fun (x : M.X) (y : N.X) => u x y * f x * g y) :=
    (hu.mul (hf.comp continuous_fst)).mul (hg.comp continuous_snd)
  unfold proj pair
  simp only [← integral_mul_const]
  rw [← integral_integral_swap (intC (μ := M.μ.prod N.μ) h)]
  simp only [mul_right_comm (u _ _) (f _) (g _)]

/- 沿第一因子的一个低模态投影，利用弱方程把第二因子上的算子移到测试函数上。 -/
private lemma project (A : M.Low L m) (hu : M.ProductEig N r u) (i : Fin m) :
    N.Eig (r - A.val i) (proj M N u (A.vec i)) := by
  obtain ⟨cu, a, b, ca, cb, ha, hb, e⟩ := hu
  have eq : (fun y => (r - A.val i) * proj M N u (A.vec i) y) = proj M N b (A.vec i) := by
    funext y
    have hai := (ha y).2.2 _ _ (A.test i)
    rw [scaleR] at hai
    have by' : (fun x => b x y) = fun x => r * u x y - a x y := by
      funext x
      exact eq_sub_of_add_eq' (e x y)
    unfold proj
    rw [by', pairSub (f := fun x => r * u x y) (continuous_const.mul (ha y).1) (ha y).2.1 (A.ct i),
      scaleL, ← hai, sub_mul]
  unfold Eig
  rw [eq]
  refine ⟨projCt cu (A.ct i), projCt cb (A.ct i), fun t z ht => ?_⟩
  rw [swapPair cu (A.ct i) ht.2.1, swapPair cb (A.ct i) ht.1.continuous]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (fun d => d * A.vec i x) ((hb x).2.2 t z ht))


private lemma pairComm (M : Space) (f g : M.X → ℝ) : M.pair f g = M.pair g f := by
  simp only [pair, mul_comm (f _) (g _)]

/- 若余项在每条切片上正交于第一因子的低模态，则第二方向的切片能量
   在第一因子上积分后处处非正。交换积分可知总能量非负，故余项消失。 -/
private lemma noRest (A : M.Low L m) (B : N.Low L n) (hr : r ≤ L)
    (hu : M.ProductEig N r u) (ho : ∀ y i, proj M N u (A.vec i) y = 0) :
    u = 0 := by
  obtain ⟨cu, a, b, ca, cb, ha, hb, e⟩ := hu
  let q := fun y => M.pair (fun x => u x y) (fun x => b x y)
  have hc : Continuous (uncurry fun x y => u x y * b x y) := cu.mul cb
  have cq : Continuous q := param M N hc
  have total : 0 ≤ ∫ y, q y ∂N.μ := by
    unfold q pair
    rw [← integral_integral_swap (intC (μ := M.μ.prod N.μ) hc)]
    exact integral_nonneg fun x => B.energy _ _ (hb x)
  have kill (y : N.X) (hy : 0 ≤ q y) : (fun x => u x y) = 0 := by
    apply A.gap _ _ (ha y) (ho y)
    have ea : (fun x => a x y) = fun x => r * u x y - b x y := by
      funext x
      exact eq_sub_of_add_eq (e x y)
    have cy : Continuous (fun x => b x y) := cb.comp (continuous_id.prodMk continuous_const)
    rw [ea, pairComm, pairSub (f := fun x => r * u x y)
      (continuous_const.mul (ha y).1) cy (ha y).1, scaleL, pairComm M (fun x => b x y)]
    exact (sub_le_self _ hy).trans (mul_le_mul_of_nonneg_right hr
      (integral_nonneg fun _ => mul_self_nonneg _))
  have nonneg : 0 ≤ (fun y => -q y) := by
    intro y
    change 0 ≤ -q y
    apply neg_nonneg.mpr
    by_contra! h
    have h0 := kill y h.le
    have : q y = 0 := by
      unfold q
      rw [h0]
      simp [pair]
    exact h.ne' this
  have zero (y : N.X) : -q y = 0 := by
    by_contra ne
    have hp := integral_pos_of_integrable_nonneg_nonzero cq.neg
      (intC (μ := N.μ) cq.neg) nonneg (x := y) ne
    change 0 < ∫ y, -q y ∂N.μ at hp
    rw [integral_neg] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr total)) hp
  funext x y
  exact congrFun (kill y (by linarith [zero y])) x

private lemma readLeft (A : M.Low L m) {g : Fin m → N.X → ℝ}
    (he : ∀ x y, u x y = ∑ i, A.vec i x * g i y) (i : Fin m) (y : N.X) :
    proj M N u (A.vec i) y = g i y := by
  have e : (fun x => u x y) = fun x => ∑ j, g j y * A.vec j x := by
    funext x
    simp only [he, mul_comm (g _ y)]
  unfold proj
  rw [e]
  exact A.read (fun j => g j y) i

private lemma expandLeft (A : M.Low L m) (B : N.Low L n) (hr : r ≤ L)
    (hu : M.ProductEig N r u) :
    ∀ x y, u x y = ∑ i, A.vec i x * proj M N u (A.vec i) y := by
  let v := fun x y => ∑ i, A.vec i x * proj M N u (A.vec i) y
  have hv : M.ProductEig N r v := ProductEig.sum
    (f := fun i x y => A.vec i x * proj M N u (A.vec i) y)
    fun i => tensor (A.eig i) (project A hu i) (by ring)
  have hz := noRest A B hr (hu.sub hv) (by
    intro y i
    have eq := readLeft (u := v) (g := fun j => proj M N u (A.vec j)) A
      (fun _ _ => rfl) i y
    have cv : Continuous (fun x => v x y) := hv.1.comp (continuous_id.prodMk continuous_const)
    have cu : Continuous (fun x => u x y) := hu.1.comp (continuous_id.prodMk continuous_const)
    unfold proj at *
    rw [pairSub cu cv (A.ct i), eq, sub_self])
  exact fun x y => sub_eq_zero.mp (congrFun (congrFun hz x) y)


private lemma coordinates (A : M.Low L m) (B : N.Low L n) (hr : r ≤ L)
    (u : M.X → N.X → ℝ) :
    M.ProductEig N r u ↔
      ∃! c : Fin m → Fin n → ℝ,
        (∀ i j, A.val i + B.val j ≠ r → c i j = 0) ∧
        ∀ x y, u x y = ∑ i, A.vec i x * ∑ j, c i j * B.vec j y := by
  constructor
  · intro hu
    let g := fun i => proj M N u (A.vec i)
    have h (i : Fin m) := B.expand (project A hu i) (by linarith [(A.bounds i).1])
    refine ⟨fun i j => N.pair (g i) (B.vec j), ⟨?_, ?_⟩, ?_⟩
    · intro i j ne
      exact (h i).1 j (by intro e; apply ne; linarith)
    · intro x y
      rw [expandLeft A B hr hu x y]
      exact Finset.sum_congr rfl fun i _ => congrArg (A.vec i x * ·) ((h i).2 y)
    · intro c hc
      funext i j
      have e : g i = fun y => ∑ k, c i k * B.vec k y :=
        funext (readLeft A (g := fun l y => ∑ k, c l k * B.vec k y) hc.2 i)
      rw [e, B.read]
  · rintro ⟨c, ⟨supp, he⟩, _⟩
    have e : u = fun x y => ∑ i, A.vec i x * ∑ j, c i j * B.vec j y :=
      funext fun x => funext (he x)
    rw [e]
    apply ProductEig.sum (f := fun i x y => A.vec i x * ∑ j, c i j * B.vec j y)
    intro i
    apply tensor (t := r - A.val i) (A.eig i) _ (by ring)
    apply Eig.sum (f := fun j y => c i j * B.vec j y)
    intro j
    exact (B.eig j).scaled _ (fun ne => supp i j (by intro e; apply ne; linarith))

private lemma Low.some_ne (A : M.Low L m) (i : Fin m) : ∃ x, A.vec i x ≠ 0 := by
  by_contra! hz
  have e := A.ortho i i
  simp [pair, hz] at e

private lemma values (A : M.Low L m) (B : N.Low L n) (hr : r ≤ L) :
    (∃ u, M.ProductEig N r u ∧ u ≠ 0) ↔ ∃ i j, A.val i + B.val j = r := by
  constructor
  · rintro ⟨u, hu, ne⟩
    obtain ⟨c, ⟨supp, he⟩, _⟩ := (coordinates A B hr u).mp hu
    by_contra! h
    apply ne
    funext x y
    simp [he, fun i j => supp i j (h i j)]
  · rintro ⟨i, j, he⟩
    obtain ⟨x, hx⟩ := A.some_ne i
    obtain ⟨y, hy⟩ := B.some_ne j
    refine ⟨_, tensor (A.eig i) (B.eig j) he, fun h => ?_⟩
    exact mul_ne_zero hx hy (congrFun (congrFun h x) y)

end
end OMA.S_mo_402566_c2.Space

theorem OMA.solution : type_of% @OMA.S_mo_402566_c2.main := by
  intro M N _ _ L m n A B r hr
  exact ⟨Space.values A B hr, Space.coordinates A B hr⟩
