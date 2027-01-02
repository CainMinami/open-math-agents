import OMAStatements.S_mo_243472_c2

open OMA.S_mo_243472_c2 Filter Topology Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SVDCurve

variable {n m k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Jet (f : ℝ → E) (a b : E) : Prop :=
  ∃ g : ℝ → E, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ g 0 = a ∧ HasDerivAt g b 0

private lemma expand {f : ℝ → ℝ} {a b : ℝ} (h : ContDiffAt ℝ 2 f 0) (j : Jet f a b) :
    TaylorTwo f a b := by
  obtain ⟨g, hg, rfl, hgg⟩ := j
  have hdg := hgg.congr_of_eventuallyEq (show deriv f =ᶠ[𝓝 0] g from hg.mono fun _ e => e.deriv)
  refine ⟨h, hg.self_of_nhds, hdg, ?_⟩
  have h1 : deriv f 0 = g 0 := hg.self_of_nhds.deriv
  have h2' : iteratedDeriv 2 f 0 = b := by rw [iteratedDeriv_succ, iteratedDeriv_one, hdg.deriv]
  rw [← h1, ← h2']
  obtain ⟨s, hs, hd⟩ := h.contDiffOn (m := (2 : ℕ)) (by norm_num) (by simp)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have h0 := Metric.mem_ball_self (x := (0 : ℝ)) hr
  have he := taylor_isLittleO (convex_ball (0 : ℝ) r) h0 (hd.mono hrs)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at he
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (n := 2)
    (Metric.isOpen_ball.uniqueDiffOn) (f := f) (by simpa using h) h0
  have eq : ∀ t, taylorWithinEval f 2 (Metric.ball 0 r) 0 t =
      f 0 + deriv f 0 * t + iteratedDeriv 2 f 0 / 2 * t^2 := by
    intro t
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      h2, iteratedDerivWithin_one, derivWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)]
    norm_num
    ring
  simpa only [eq, sub_zero] using he

private lemma cd {f : E → Mat n m} {x : E} :
    ContDiffAt ℝ 2 f x ↔ ∀ i j, ContDiffAt ℝ 2 (fun z => f z i j) x := by
  suffices ∀ F : E → Fin n → Fin m → ℝ, ContDiffAt ℝ 2 F x ↔ ∀ i j, ContDiffAt ℝ 2 (fun z => F z i j) x from this f
  intro F
  simp only [contDiffAt_pi]

private lemma dd {f : ℝ → Mat n m} {a : Mat n m} {t : ℝ} :
    HasDerivAt f a t ↔ ∀ i j, HasDerivAt (fun z => f z i j) (a i j) t := by
  suffices ∀ (F : ℝ → Fin n → Fin m → ℝ) (A : Fin n → Fin m → ℝ), HasDerivAt F A t ↔ ∀ i j, HasDerivAt (fun z => F z i j) (A i j) t from this f a
  intro F A
  simp only [hasDerivAt_pi]

private lemma cmul {f : E → Mat n m} {g : E → Mat m k} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (fun z => f z * g z) x := by
  apply cd.mpr
  intro i j
  simp only [mul_apply]
  exact ContDiffAt.sum fun l _ => (cd.mp hf i l).mul (cd.mp hg l j)

private lemma dmul {f : ℝ → Mat n m} {g : ℝ → Mat m k} {a : Mat n m} {b : Mat m k} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun z => f z * g z) (a * g t + f t * b) t := by
  apply dd.mpr
  intro i j
  simp only [Matrix.add_apply, mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (dd.mp hf i l).mul (dd.mp hg l j)


private lemma liftCurve [FiniteDimensional ℝ E] {F : E → E} {x : E}
    (hc : ContDiffAt ℝ 2 F x)
    (hker : ∀ v : E, HasDerivAt (fun t : ℝ => F (x + t • v)) 0 0 → v = 0)
    (w : E) : ∃ g : ℝ → E, g 0 = x ∧ ContDiffAt ℝ 2 g 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), F (g t) = F x + t • w := by
  have hd := (hc.differentiableAt (by norm_num)).hasFDerivAt
  let L := (fderiv ℝ F x).toLinearMap
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply hker
    have hv' : fderiv ℝ F x v = 0 := hv
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    simpa only [hv', Function.comp_def] using hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  let e := (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : E →L[ℝ] E) x := hd
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let _ := FiniteDimensional.complete ℝ E
  let f := hc.localInverse he hn
  have hf : ContDiffAt ℝ 2 f (F x) := hc.to_localInverse he hn
  let y := fun t : ℝ => F x + t • w
  have hy : ContDiffAt ℝ 2 y 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hy0 : y 0 = F x := by simp [y]
  refine ⟨f ∘ y, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hy0]
    exact hc.localInverse_apply_image he hn
  · exact ContDiffAt.comp 0 (show ContDiffAt ℝ 2 f (y 0) by rw [hy0]; exact hf) hy
  · have ht : Tendsto y (𝓝 0) (𝓝 (F x)) := hy0 ▸ hy.continuousAt
    have hr : ∀ᶠ z in 𝓝 (F x), F (f z) = z :=
      HasStrictFDerivAt.eventually_right_inverse (f' := e) (hc.hasStrictFDerivAt' he hn)
    exact ht.eventually hr

/- The upper triangle records the Gram matrix. The lower triangle records
off-diagonal entries of the middle factor and, in the surplus square block,
fixes the freedom to rotate a basis of the null space. -/
private def pack (X : Mat n n) (Z : Mat n m) (G : Mat n n) : Mat n n :=
  Matrix.of fun i j => if i ≤ j then G i j else
    if h : j.val < m then Z i ⟨j.val, h⟩ else X i j

private lemma cpack {X G : E → Mat n n} {Z : E → Mat n m} {x : E}
    (hx : ContDiffAt ℝ 2 X x) (hz : ContDiffAt ℝ 2 Z x) (hg : ContDiffAt ℝ 2 G x) :
    ContDiffAt ℝ 2 (fun t => pack (X t) (Z t) (G t)) x := by
  apply cd.mpr
  intro i j
  by_cases hij : i ≤ j
  · simpa only [pack, of_apply, if_pos hij] using cd.mp hg i j
  by_cases hj : j.val < m
  · simpa only [pack, of_apply, if_neg hij, dif_pos hj] using cd.mp hz i ⟨_, hj⟩
  simpa only [pack, of_apply, if_neg hij, dif_neg hj] using cd.mp hx i j

private lemma dpack {t : ℝ} {X G : ℝ → Mat n n} {Z : ℝ → Mat n m} {x g : Mat n n} {z : Mat n m}
    (hx : HasDerivAt X x t) (hz : HasDerivAt Z z t) (hg : HasDerivAt G g t) :
    HasDerivAt (fun t => pack (X t) (Z t) (G t)) (pack x z g) t := by
  apply dd.mpr
  intro i j
  by_cases hij : i ≤ j
  · simpa only [pack, of_apply, if_pos hij] using dd.mp hg i j
  by_cases hj : j.val < m
  · simpa only [pack, of_apply, if_neg hij, dif_pos hj] using dd.mp hz i ⟨_, hj⟩
  simpa only [pack, of_apply, if_neg hij, dif_neg hj] using dd.mp hx i j


private def Diag (D : Mat n m) : Prop := ∀ i j, i.val ≠ j.val → D i j = 0

private lemma flipDiag {D : Mat n m} (hd : Diag D) : Diag Dᵀ :=
  fun i j h => hd j i (Ne.symm h)

private lemma flipSimple {D : Mat n m} (hp : SimplePositive D) : SimplePositive Dᵀ := by
  refine ⟨fun i j h => hp.1 j i h.symm, ?_⟩
  intro i j k l h h' hik
  exact hp.2 j i l k h.symm h'.symm (by intro e; apply hik; exact Fin.ext (by omega))

private lemma packOne {D : Mat n m} (hd : Diag D) : pack 1 D 1 = 1 := by
  ext i j
  by_cases hij : i ≤ j
  · simp [pack, hij]
  have ne : i ≠ j := by omega
  simp only [pack, of_apply, if_neg hij]
  split
  · rw [hd _ _ (by simp; omega), one_apply_ne ne]
  · rfl

private lemma upper {X G K : Mat n n} {Z : Mat n m}
    (hg : G.IsSymm) (hk : K.IsSymm) (h : pack X Z G = K) : G = K := by
  have hle : ∀ i j, i ≤ j → G i j = K i j := by
    intro i j hij
    simpa only [pack, of_apply, if_pos hij] using congrArg (fun M => M i j) h
  ext i j
  rcases le_total i j with hij | hij
  · exact hle i j hij
  · rw [hg.apply j i, hk.apply j i, hle j i hij]

private lemma lower {X G K : Mat n n} {Z : Mat n m}
    (h : pack X Z G = K) (hk : Diag K) (i : Fin n) (j : Fin m) (hji : j.val < i.val) :
    Z i j = 0 := by
  let l : Fin n := ⟨j.val, by omega⟩
  have hil : ¬i ≤ l := not_le.mpr (show l < i from hji)
  have hl : l.val < m := j.isLt
  have he := congrArg (fun M => M i l) h
  change pack X Z G i l = K i l at he
  rw [hk i l (ne_of_gt hji)] at he
  simpa only [pack, of_apply, if_neg hil, dif_pos hl] using he

private lemma middle {X G K : Mat n n} {Y H L : Mat m m} {Z : Mat n m}
    (hx : pack X Z G = K) (hy : pack Y Zᵀ H = L) (hk : Diag K) (hl : Diag L) :
    Diag Z := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact lower hy hl j i h
  · exact lower hx hk i j h

private lemma twoByTwo {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h : x * b + a * y = 0) (h' : -x * a + b * -y = 0) : x = 0 := by
  have hz : (b - a) * (b + a) * x = 0 := by linear_combination b * h + a * h'
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hne.symm) (add_pos hb ha).ne')

private lemma rightDiag {D : Mat n m} (hd : Diag D) (X : Mat n n)
    (i j : Fin n) (l : Fin m) (hjl : j.val = l.val) : (X * D) i l = X i j * D j l := by
  rw [mul_apply, Finset.sum_eq_single j]
  · intro b _ hb
    rw [hd b l (fun h => hb (Fin.ext (h.trans hjl.symm))), mul_zero]
  · simp

private lemma leftDiag {D : Mat n m} (hd : Diag D) (Y : Mat m m)
    (i : Fin n) (l k : Fin m) (hik : i.val = k.val) : (D * Yᵀ) i l = D i k * Y l k := by
  rw [mul_apply, Finset.sum_eq_single k]
  · rfl
  · intro b _ hb
    rw [hd i b (fun h => hb (Fin.ext (h.symm.trans hik))), zero_mul]
  · simp

/- Infinitesimal orthogonality gives skew matrices. For two matched
indices the determinant of the resulting system is a difference of
squares. A surplus index instead gives a single scalar equation. -/
private lemma vanish {D Z : Mat n m} {X : Mat n n} {Y : Mat m m}
    (hd : Diag D) (hp : SimplePositive D) (hz : Diag Z)
    (hx : Xᵀ + X = 0) (hy : Yᵀ + Y = 0)
    (hg : pack X Z (Xᵀ + X) = 0)
    (he : X * D + Z + D * Yᵀ = 0) : X = 0 := by
  have skew : ∀ i j, X j i = -X i j := by
    intro i j
    exact eq_neg_of_add_eq_zero_left (congrArg (fun M => M i j) hx)
  have skew' : ∀ i j, Y j i = -Y i j := by
    intro i j
    exact eq_neg_of_add_eq_zero_left (congrArg (fun M => M i j) hy)
  have eqn (i : Fin n) (j : Fin m) (hne : i.val ≠ j.val) :
      (X * D) i j + (D * Yᵀ) i j = 0 := by
    simpa only [Matrix.add_apply, hz i j hne, add_zero, Matrix.zero_apply] using
      congrArg (fun M => M i j) he
  have low (i j : Fin n) (hji : j < i) : X i j = 0 := by
    by_cases hj : j.val < m
    · let l : Fin m := ⟨j.val, hj⟩
      have eq1 := eqn i l (ne_of_gt (show l.val < i.val from hji))
      rw [rightDiag hd X i j l rfl] at eq1
      by_cases hi : i.val < m
      · let k : Fin m := ⟨i.val, hi⟩
        have eq2 := eqn j k (ne_of_lt (show j.val < k.val from hji))
        rw [leftDiag hd Y i l k rfl] at eq1
        rw [rightDiag hd X j i k rfl, leftDiag hd Y j k l rfl, skew i j, skew' l k] at eq2
        exact twoByTwo (hp.1 i k rfl) (hp.1 j l rfl) (hp.2 i k j l rfl rfl hji.ne') eq1 eq2
      · have hzero : (D * Yᵀ) i l = 0 := by
          rw [mul_apply]
          exact Finset.sum_eq_zero fun k _ => by rw [hd i k (by omega), zero_mul]
        rw [hzero, add_zero] at eq1
        exact (mul_eq_zero.mp eq1).resolve_right (hp.1 j l rfl).ne'
    · simpa only [pack, of_apply, if_neg (not_le.mpr hji), dif_neg hj, Matrix.zero_apply]
        using congrArg (fun M => M i j) hg
  ext i j
  rw [Matrix.zero_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [skew j i, low j i h, neg_zero]
  · linarith [skew i i]
  · exact low i j h

private lemma kernel {D Z : Mat n m} {X : Mat n n} {Y : Mat m m}
    (hd : Diag D) (hp : SimplePositive D)
    (ha : pack X Z (Xᵀ + X) = 0) (hb : pack Y Zᵀ (Yᵀ + Y) = 0)
    (he : X * D + Z + D * Yᵀ = 0) : (X, Y, Z) = (0, 0, 0) := by
  have hx := upper (isSymm_transpose_add_self X) isSymm_zero ha
  have hy := upper (isSymm_transpose_add_self Y) isSymm_zero hb
  have hz := middle ha hb (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have ex := vanish hd hp hz hx hy ha he
  have ht : Y * Dᵀ + Zᵀ + Dᵀ * Xᵀ = 0 := by
    have e := congrArg Matrix.transpose he
    simp only [transpose_add, transpose_mul, transpose_transpose, transpose_zero] at e
    rw [add_comm (Y * Dᵀ) Zᵀ, add_assoc, add_comm (Y * Dᵀ), ← add_assoc, add_comm Zᵀ, e]
  have ey := vanish (flipDiag hd) (flipSimple hp) (flipDiag hz) hy hx hb ht
  have ez : Z = 0 := by simpa [ex, ey] using he
  rw [ex, ey, ez]



private def chart (p : Triple n m) : Triple n m :=
  (pack p.1 p.2.2 (p.1ᵀ * p.1), pack p.2.1 p.2.2ᵀ (p.2.1ᵀ * p.2.1),
    p.1 * p.2.2 * p.2.1ᵀ)

private lemma chartBase {D : Mat n m} (hd : Diag D) :
    chart (1, 1, D) = (1, 1, D) := by
  simp only [chart, transpose_one, Matrix.one_mul, Matrix.mul_one, packOne hd, packOne (flipDiag hd)]

private lemma ctrans {f : E → Mat n m} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun z => (f z)ᵀ) x :=
  cd.mpr fun i j => cd.mp hf j i

private lemma dtrans {t : ℝ} {f : ℝ → Mat n m} {a : Mat n m} (hf : HasDerivAt f a t) :
    HasDerivAt (fun z => (f z)ᵀ) aᵀ t :=
  dd.mpr fun i j => dd.mp hf j i

private lemma smooth (p : Triple n m) : ContDiffAt ℝ 2 chart p := by
  have h : ContDiffAt ℝ 2 id p := contDiffAt_id
  have a := h.fst
  have b := h.snd.fst
  have c := h.snd.snd
  exact (cpack a c (cmul (ctrans a) a)).prodMk
    ((cpack b (ctrans c) (cmul (ctrans b) b)).prodMk (cmul (cmul a c) (ctrans b)))

private lemma dline (A X : E) :
    HasDerivAt (fun t : ℝ => A + t • X) X 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add A

private lemma nonsingular {D : Mat n m} (hd : Diag D) (hp : SimplePositive D)
    (v : Triple n m)
    (h : HasDerivAt (fun t : ℝ => chart ((1, 1, D) + t • v)) 0 0) : v = 0 := by
  obtain ⟨X,Y,Z⟩ := v
  have a := dline 1 X
  have b := dline 1 Y
  have c := dline D Z
  have h1 := dpack a c (dmul (dtrans a) a)
  have h2 := dpack b (dtrans c) (dmul (dtrans b) b)
  have h3 := dmul (dmul a c) (dtrans b)
  have eq := (h1.prodMk (h2.prodMk h3)).unique h
  simp only [zero_smul, add_zero, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Prod.mk_eq_zero] at eq
  exact kernel hd hp eq.1 eq.2.1 eq.2.2

private lemma localSVD {D : Mat n m} (hd : Diag D) (hp : SimplePositive D) (Q : Mat n m) :
    ∃ g : ℝ → Triple n m, g 0 = (1, 1, D) ∧ ContDiffAt ℝ 2 g 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), chart (g t) = (1, 1, D + t • Q)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), IsSVD (D + t • Q) (g t).1 (g t).2.2 (g t).2.1 := by
  obtain ⟨g, hg, hc, he⟩ := liftCurve (smooth (1, 1, D)) (nonsingular hd hp) (0, 0, Q)
  refine ⟨g, hg, hc, ?_, ?_⟩
  · filter_upwards [he] with t ht
    rw [ht, chartBase hd]
    simp
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i.val = j.val → 0 < (g t).2.2 i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i.val = j.val
    · have hi := (cd.mp hc.snd.snd i j).continuousAt
      have h0 : 0 < (g 0).2.2 i j := by rw [hg]; exact hp.1 i j h
      exact (hi.eventually (lt_mem_nhds h0)).mono fun t ht _ => ht
    · exact Eventually.of_forall fun _ hij => (h hij).elim
  filter_upwards [he, pos] with t ht htpos
  rw [chartBase hd] at ht
  have h1 : pack (g t).1 (g t).2.2 ((g t).1ᵀ * (g t).1) = 1 := by
    simpa [chart] using congrArg Prod.fst ht
  have h2 : pack (g t).2.1 (g t).2.2ᵀ ((g t).2.1ᵀ * (g t).2.1) = 1 := by
    simpa [chart] using congrArg (fun p => p.2.1) ht
  have oneDiag (l : ℕ) : Diag (1 : Mat l l) :=
    fun _ _ h => one_apply_ne (fun e => h (congrArg Fin.val e))
  have hD := middle h1 h2 (oneDiag n) (oneDiag m)
  refine ⟨upper (isSymm_transpose_mul_self _) isSymm_one h1,
    upper (isSymm_transpose_mul_self _) isSymm_one h2, hD, ?_, ?_⟩
  · intro i j
    by_cases hij : i.val = j.val
    · exact (htpos i j hij).le
    · exact (hD i j hij).ge
  · exact (congrArg (fun p => p.2.2) ht).symm

private lemma orth {U X : Mat n n} (hu : Uᵀ * U = 1) (hx : Xᵀ * X = 1) :
    (U * X)ᵀ * (U * X) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul, hx]

private lemma rotate {U : Mat n n} {V : Mat m m} (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    {B D : Mat n m} {X : Mat n n} {Y : Mat m m} (h : IsSVD B X D Y) :
    IsSVD (U * B * Vᵀ) (U * X) D (V * Y) := by
  refine ⟨orth hu h.1, orth hv h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2, transpose_mul]
  simp only [Matrix.mul_assoc]


private lemma makeJet {f : ℝ → E} (h : ContDiffAt ℝ 2 f 0) : ∃ a b, Jet f a b := by
  have h' : ContDiffAt ℝ 1 (deriv f) 0 := h.derivWithin (by norm_num)
  refine ⟨_, _, deriv f, ?_, rfl, (h'.differentiableAt (by norm_num)).hasDerivAt⟩
  exact (h.eventually (by simp)).mono fun _ ht => (ht.differentiableAt (by norm_num)).hasDerivAt

private lemma jetLine (A X : E) : Jet (fun t : ℝ => A + t • X) X 0 := by
  refine ⟨fun _ => X, Eventually.of_forall fun t => ?_, rfl, hasDerivAt_const _ _⟩
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const X).const_add A

private lemma jetConst (A : E) : Jet (fun _ => A) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

private lemma jetEq {f g : ℝ → E} {a b c d : E} (hf : Jet f a b) (hg : Jet g c d)
    (h : f =ᶠ[𝓝 0] g) : a = c ∧ b = d := by
  obtain ⟨u, hu, rfl, hu'⟩ := hf
  obtain ⟨v, hv, rfl, hv'⟩ := hg
  have huv : u =ᶠ[𝓝 0] v := by
    filter_upwards [hu, hv, h.deriv] with t ht hs he
    exact ht.deriv.symm.trans (he.trans hs.deriv)
  exact ⟨huv.self_of_nhds, hu'.unique (hv'.congr_of_eventuallyEq huv)⟩

private lemma jetMul {f : ℝ → Mat n m} {g : ℝ → Mat m k}
    {a b : Mat n m} {c d : Mat m k} (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t * g t) (a * g 0 + f 0 * c)
      (b * g 0 + f 0 * d + (2 : ℝ) • (a * c)) := by
  obtain ⟨u, hu, rfl, hu'⟩ := hf
  obtain ⟨v, hv, rfl, hv'⟩ := hg
  refine ⟨fun t => u t * g t + f t * v t, ?_, rfl, ?_⟩
  · filter_upwards [hu, hv] with t ht hs
    exact dmul ht hs
  · have h := (dmul hu' hv.self_of_nhds).add (dmul hu.self_of_nhds hv')
    rw [two_smul, add_add_add_comm, add_comm (f 0 * d)]
    exact h

private lemma jetTrans {f : ℝ → Mat n m} {a b : Mat n m} (hf : Jet f a b) :
    Jet (fun t => (f t)ᵀ) aᵀ bᵀ := by
  obtain ⟨u, hu, rfl, hu'⟩ := hf
  exact ⟨fun t => (u t)ᵀ, hu.mono fun _ h => dtrans h, rfl, dtrans hu'⟩

private lemma jetPack {X G : ℝ → Mat n n} {Z : ℝ → Mat n m}
    {x y g h : Mat n n} {z w : Mat n m}
    (hx : Jet X x y) (hz : Jet Z z w) (hg : Jet G g h) :
    Jet (fun t => pack (X t) (Z t) (G t)) (pack x z g) (pack y w h) := by
  obtain ⟨u, hu, rfl, hu'⟩ := hx
  obtain ⟨v, hv, rfl, hv'⟩ := hz
  obtain ⟨r, hr, rfl, hr'⟩ := hg
  refine ⟨fun t => pack (u t) (v t) (r t), ?_, rfl, dpack hu' hv' hr'⟩
  filter_upwards [hu, hv, hr] with t h1 h2 h3
  exact dpack h1 h2 h3

private lemma jetEntries {f : ℝ → Mat n m} {a b : Mat n m}
    (hc : ContDiffAt ℝ 2 f 0) (hf : Jet f a b) :
    ∀ i j, TaylorTwo (fun t => f t i j) (a i j) (b i j) := by
  obtain ⟨u, hu, rfl, hu'⟩ := hf
  intro i j
  exact expand (cd.mp hc i j)
    ⟨fun t => u t i j, hu.mono fun _ h => dd.mp h i j, rfl, dd.mp hu' i j⟩

private lemma gauge {X G : Mat n n} {Z : Mat n m}
    (h : pack X Z G = 0) (i j : Fin n) (hji : j < i) (hj : m ≤ j.val) : X i j = 0 := by
  simpa only [pack, of_apply, if_neg (not_le.mpr hji), dif_neg (not_lt.mpr hj), Matrix.zero_apply]
    using congrArg (fun M => M i j) h

private lemma packZero {X : Mat n n} {Z : Mat n m}
    (hg : Xᵀ + X = 0) (hd : Diag Z) (hx : ∀ i j : Fin n, j < i → m ≤ j.val → X i j = 0) :
    pack X Z (Xᵀ + X) = 0 := by
  rw [hg]
  ext i j
  simp only [pack, of_apply, Matrix.zero_apply]
  split
  · rfl
  · split
    · apply hd; simp; omega
    · apply hx <;> omega

private lemma stepUnique {D : Mat n m} (hd : Diag D) (hp : SimplePositive D)
    {r p : Triple n m} (h : Step D r p) : ∀ w, Step D r w ↔ w = p := by
  rintro ⟨X,Y,Z⟩
  refine ⟨fun hw => ?_, fun e => e.symm ▸ h⟩
  obtain ⟨A,B,C⟩ := p
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := hw
  have ha : (X-A)ᵀ + (X-A) = 0 := by rw [transpose_sub, sub_add_sub_comm, w1, h1, sub_self]
  have hb : (Y-B)ᵀ + (Y-B) = 0 := by rw [transpose_sub, sub_add_sub_comm, w2, h2, sub_self]
  have hz : Diag (Z-C) := by
    intro i j hij
    rw [Matrix.sub_apply, w4 i j hij, h4 i j hij, sub_self]
  have hx := packZero ha hz (by
    intro i j hij hj
    rw [Matrix.sub_apply, w5 i j hij hj, h5 i j hij hj, sub_self])
  have hy := packZero hb (flipDiag hz) (by
    intro i j hij hj
    rw [Matrix.sub_apply, w6 i j hij hj, h6 i j hij hj, sub_self])
  apply sub_eq_zero.mp
  apply kernel hd hp hx hy
  rw [Matrix.sub_mul, transpose_sub, Matrix.mul_sub, sub_add_sub_comm,
    sub_add_sub_comm, w3, h3, sub_self]


private lemma gramSecond {A X : Mat n n} {C : Mat n m}
    (ha : pack A C (Aᵀ + A + (2 : ℝ) • (Xᵀ * X)) = 0) :
    Aᵀ + A = -(2 : ℝ) • (Xᵀ * X) := by
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left (upper ((isSymm_transpose_add_self A).add
    ((isSymm_transpose_mul_self X).smul (2 : ℝ))) isSymm_zero ha)

private lemma coeffs {D Q : Mat n m} {g : ℝ → Triple n m}
    (hg : g 0 = (1, 1, D)) (hs : ∀ᶠ t in 𝓝 (0 : ℝ), chart (g t) = (1, 1, D + t • Q))
    {X A : Mat n n} {Y B : Mat m m} {Z C : Mat n m}
    (hx : Jet (fun t => (g t).1) X A) (hy : Jet (fun t => (g t).2.1) Y B)
    (hz : Jet (fun t => (g t).2.2) Z C) :
    Step D (0, 0, Q) (X, Y, Z) ∧ Step D (secondRhs D (X, Y, Z)) (A, B, C) := by
  have h1 := jetEq (jetPack hx hz (jetMul (jetTrans hx) hx)) (jetConst 1)
    (hs.mono fun _ h => congrArg Prod.fst h)
  have h2 := jetEq (jetPack hy (jetTrans hz) (jetMul (jetTrans hy) hy)) (jetConst 1)
    (hs.mono fun _ h => congrArg (fun p => p.2.1) h)
  have h3 := jetEq (jetMul (jetMul hx hz) (jetTrans hy)) (jetLine D Q)
    (hs.mono fun _ h => congrArg (fun p => p.2.2) h)
  simp only [hg, transpose_one, Matrix.one_mul, Matrix.mul_one] at h1 h2 h3
  refine ⟨⟨upper (isSymm_transpose_add_self X) isSymm_zero h1.1,
    upper (isSymm_transpose_add_self Y) isSymm_zero h2.1, h3.1,
    middle h1.1 h2.1 (fun _ _ _ => rfl) (fun _ _ _ => rfl), gauge h1.1, gauge h2.1⟩,
    ⟨gramSecond h1.2, gramSecond h2.2, ?_,
    middle h1.2 h2.2 (fun _ _ _ => rfl) (fun _ _ _ => rfl), gauge h1.2, gauge h2.2⟩⟩
  change A * D + C + D * Bᵀ = -(2 : ℝ) • (X * Z + (X * D + Z) * Yᵀ)
  rw [neg_smul, smul_add]
  apply eq_neg_of_add_eq_zero_left
  rw [add_add_add_comm, ← add_assoc]
  exact h3.2

private lemma jetLeft (U : Mat n n) {f : ℝ → Mat n n} {X A : Mat n n}
    (hx : Jet f X A) : Jet (fun t => U * f t) (U * X) (U * A) := by
  simpa only [Matrix.zero_mul, zero_add, smul_zero, add_zero] using jetMul (jetConst U) hx

end SVDCurve

open SVDCurve

theorem OMA.solution : type_of% @OMA.S_mo_243472_c2.main := by
  intro n m A P U D V h hp
  obtain ⟨hu, hv, hd, _, rfl⟩ := h
  obtain ⟨g, hg, hc, hs, he⟩ := localSVD hd hp (Uᵀ * P * V)
  obtain ⟨X, X₂, hx⟩ := makeJet hc.fst
  obtain ⟨Y, Y₂, hy⟩ := makeJet hc.snd.fst
  obtain ⟨Z, Z₂, hz⟩ := makeJet hc.snd.snd
  obtain ⟨h1, h2⟩ := coeffs hg hs hx hy hz
  refine ⟨(X, Y, Z), (X₂, Y₂, Z₂), fun t => U * (g t).1, fun t => (g t).2.2,
    fun t => V * (g t).2.1, stepUnique hd hp h1, stepUnique hd hp h2,
    by simp [hg], by simp [hg], by simp [hg], ?_, ?_, ?_, ?_⟩
  · filter_upwards [he] with t ht
    have eq : U * (D + t • (Uᵀ * P * V)) * Vᵀ = U * D * Vᵀ + t • P := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, mul_eq_one_comm.mp hu,
        Matrix.one_mul, Matrix.mul_assoc P, mul_eq_one_comm.mp hv, Matrix.mul_one]
    rw [← eq]
    exact rotate hu hv ht
  · exact jetEntries (cmul contDiffAt_const hc.fst) (jetLeft U hx)
  · exact jetEntries hc.snd.snd hz
  · exact jetEntries (cmul contDiffAt_const hc.snd.fst) (jetLeft V hy)

