import OMAStatements.S_mo_433548_c2

/-!
在实代数数的超积中构造非阿基米德欧氏子域，坐标平移的不动元恰为代数常数。
用任意多边形的周长界证明候选值存在，再用正多边形排除一切代数常数。
最后一节给出所需的 π 超越性证明。
-/

noncomputable section
namespace CircleShift

open Filter Function

/- 用整数给坐标编号。在每个有限区间上从左到右迭代同一个无主超滤子。
W 在不断扩大的对称区间上再取一次超极限。 -/
abbrev X := ℤ → ℕ
def U := Ultrafilter.of (atTop : Filter ℕ)
def box (a : ℤ) : ℕ → Ultrafilter X
  | 0 => pure 0
  | n+1 => U.bind fun t => (box (a+1) n).map fun s => update s a t

def W : Ultrafilter X := U.bind fun n => box (-(n : ℤ)) (n+n)

def Dep {α : Sort*} (a b : ℤ) (f : X → α) :=
  ∀ s t : X, (∀ i, a ≤ i → i < b → s i = t i) → f s = f t

lemma front (a : ℤ) (n : ℕ) (P : X → Prop) :
    (∀ᶠ s in box a (n+1), P s) ↔
    ∀ᶠ t in U, ∀ᶠ s in box (a+1) n, P (update s a t) := by
  rw [box]
  rfl

lemma back (a : ℤ) (n : ℕ) (P : X → Prop)
    (h : ∀ s t, P (update s (a+n) t) = P s) :
    (∀ᶠ s in box a (n+1), P s) ↔ ∀ᶠ s in box a n, P s := by
  induction n generalizing a P with
  | zero =>
    rw [front]
    simp only [Nat.cast_zero, add_zero] at h
    simp only [h, eventually_const, box]
  | succ n ih =>
    rw [front, front a n]
    apply eventually_congr
    apply Eventually.of_forall
    intro t
    apply ih (a+1) (fun s => P (update s a t))
    intro s u
    rw [update_comm (show a+1+(n : ℤ) ≠ a by omega), show a+1+(n : ℤ) = a+↑(n+1) by omega]
    exact h _ _

lemma trim (a b : ℤ) (n : ℕ) (P : X → Prop) (h : Dep a (a+n) P)
    (l r : ℕ) (hb : b+l = a) :
    (∀ᶠ s in box b (n+r+l), P s) ↔ ∀ᶠ s in box a n, P s := by
  induction l generalizing b with
  | succ l ih =>
    rw [← add_assoc, front]
    have he : ∀ s t, P (update s b t) = P s := by
      intro s t
      apply h
      intro i hi _
      exact update_of_ne (by omega : i ≠ b) _ _
    simp only [he, eventually_const]
    exact ih _ (by omega)
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hb
    subst b
    simp only [add_zero]
    induction r with
    | zero => rfl
    | succ r ih =>
      refine Iff.trans (back a (n+r) P ?_) ih
      intro s t
      apply h
      intro i _ hi
      exact update_of_ne (by omega : i ≠ a+↑(n+r)) _ _

/- 有限坐标上的命题只需在包含其全部坐标的区间上检验。 -/
lemma test {P : X → Prop} (a : ℤ) (n : ℕ) (h : Dep a (a+n) P) :
    (∀ᶠ (s : X) in W, P s) ↔ ∀ᶠ s in box a n, P s := by
  change (∀ᶠ (k : ℕ) in U, ∀ᶠ s in box (-(k : ℤ)) (k+k), P s) ↔ _
  have e : ∀ᶠ (k : ℕ) in U, (∀ᶠ s in box (-(k : ℤ)) (k+k), P s) ↔ ∀ᶠ s in box a n, P s := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (a.natAbs+n)] with k hk
    have t := trim a (-(k : ℤ)) n P h (a+k).toNat ((k : ℤ)-a-n).toNat (by omega)
    rwa [show n+((k : ℤ)-a-n).toNat+(a+k).toNat = k+k by omega] at t
  exact (eventually_congr e).trans eventually_const

def sh (d : ℤ) (s : X) : X := fun i => s (i+d)

lemma translate (a d : ℤ) (n : ℕ) (P : X → Prop) :
    (∀ᶠ s in box (a+d) n, P (sh d s)) ↔ ∀ᶠ s in box a n, P s := by
  induction n generalizing a P with
  | zero => rw [box, box]; rfl
  | succ n ih =>
    rw [front, front, show a+d+1 = a+1+d by omega]
    have e : ∀ s t, sh d (update s (a+d) t) = update (sh d s) a t := by
      intro s t
      funext i
      by_cases hi : i = a
      · subst i; simp [sh]
      · simp [sh, hi]
    simp only [e]
    exact eventually_congr (Eventually.of_forall fun t => ih (a+1) (fun s => P (update s a t)))

lemma coord (P : ℕ → Prop) (h : ∀ᶠ n in atTop, P n) : ∀ᶠ (s : X) in W, P (s 0) := by
  rw [test 0 1 (by
    intro s t he
    dsimp
    rw [he 0 (by omega) (by omega)]), front]
  simp only [update_self, eventually_const]
  exact h.filter_mono (Ultrafilter.of_le _)

abbrev H := Germ (W : Filter X) ℝ
def g (f : X → ℝ) : H := Germ.ofFun f
def c (r : ℝ) : H := g fun _ => r

lemma geq {f k : X → ℝ} : g f = g k ↔ (∀ᶠ (s : X) in W, f s = k s) := Germ.coe_eq
lemma glt {f k : X → ℝ} : g f < g k ↔ (∀ᶠ (s : X) in W, f s < k s) := Germ.coe_lt
lemma clt {r t : ℝ} : c r < c t ↔ r < t := Germ.const_lt_iff

def Small (f : X → ℝ) := ∃ a b : ℤ, Dep a b f
lemma Small.both {f k : X → ℝ} (h : Small f) (j : Small k) :
    ∃ (a : ℤ) (n : ℕ), Dep a (a+n) f ∧ Dep a (a+n) k := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨d,e,j⟩ := j
  refine ⟨min a d, (max b e - min a d).toNat, ?_, ?_⟩
  · intro s t he
    exact h s t fun i l r => he i (by omega) (by omega)
  · intro s t he
    exact j s t fun i l r => he i (by omega) (by omega)

lemma Small.bin {f k : X → ℝ} (h : Small f) (j : Small k) (op : ℝ → ℝ → ℝ) :
    Small fun s => op (f s) (k s) := by
  obtain ⟨a,n,hf,hk⟩ := h.both j
  refine ⟨a,a+n,fun s t he => ?_⟩
  dsimp
  rw [hf s t he, hk s t he]

lemma Small.un {f : X → ℝ} (h : Small f) (op : ℝ → ℝ) : Small fun s => op (f s) :=
  h.bin h fun x _ => op x

lemma Dep.shift {a b : ℤ} {f : X → ℝ} (h : Dep a b f) (d : ℤ) :
    Dep (a+d) (b+d) (f ∘ sh d) :=
  fun s t ht => h _ _ fun i l r => ht (i+d) (by omega) (by omega)

lemma Small.shift {f : X → ℝ} (h : Small f) (d : ℤ) : Small (f ∘ sh d) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨_,_,h.shift d⟩

/- 平移保持有限坐标命题的真值。这里并不要求 W 本身平移不变。 -/
lemma transport {f k : X → ℝ} (h : Small f) (j : Small k) (d : ℤ)
    (R : ℝ → ℝ → Prop) :
    (∀ᶠ (s : X) in W, R (f (sh d s)) (k (sh d s))) ↔ ∀ᶠ (s : X) in W, R (f s) (k s) := by
  obtain ⟨a,n,hf,hk⟩ := h.both j
  have e : Dep a (a+n) (fun s => R (f s) (k s)) := by
    intro s t he
    dsimp
    rw [hf s t he, hk s t he]
  rw [test _ _ e, ← translate a d]
  apply test
  intro s t he
  apply e
  intro i hi hj
  exact he (i+d) (by omega) (by omega)

/- 若平移后不变，等式右边可用不依赖最左坐标的函数表示。
固定一个使等式对其余坐标几乎处处成立的最左坐标值，归纳缩短区间。 -/
lemma fixed (a : ℤ) (n : ℕ) (f : X → ℝ) (h : Dep a (a+n) f)
    (hf : g (f ∘ sh 1) = g f) : ∃ r, g f = c r := by
  induction n generalizing a f with
  | zero =>
    exact ⟨f 0, geq.mpr (Eventually.of_forall fun s => h s 0 fun i l r => by omega)⟩
  | succ n ih =>
    have e : Dep a (a+↑(n+2)) (fun s => f (sh 1 s) = f s) := by
      intro s t he
      dsimp
      rw [h (sh 1 s) (sh 1 t) (fun i l r => he (i+1) (by omega) (by omega)),
          h s t (fun i l r => he i l (by omega))]
    obtain hh := (test a (n+2) e).mp (geq.mp hf)
    rw [front] at hh
    obtain ⟨u, hu⟩ := hh.exists
    let k := fun s => f (update s a u)
    have hk : Dep (a+1) (a+1+n) k := by
      intro s t he
      apply h
      intro i l r
      by_cases hi : i = a
      · simp [hi]
      · rw [update_of_ne hi, update_of_ne hi]
        exact he i (by omega) (by omega)
    have eq : g (f ∘ sh 1) = g k := by
      apply geq.mpr
      refine (test (a+1) (n+1) ?_).mpr ?_
      · intro s t he
        simp only [comp_apply]
        rw [h (sh 1 s) (sh 1 t) (fun i l r => he (i+1) (by omega) (by omega)),
          hk s t (fun i l r => he i l (by omega))]
      · filter_upwards [hu] with s hs
        have es := h (sh 1 (update s a u)) (sh 1 s)
          (fun i l _ => by simp [sh, show i+1 ≠ a by omega])
        exact es.symm.trans hs
    have ef := hf.symm.trans eq
    have sk : Small k := ⟨_,_,hk⟩
    have sf : Small f := ⟨_,_,h⟩
    rw [ef]
    apply ih (a+1) k hk
    exact (geq.mpr ((transport sk sf 1 Eq).mpr (geq.mp ef.symm))).trans eq

/- 只取依赖有限多个坐标、逐点取实代数值的函数所代表的元素。 -/
def Good (f : X → ℝ) := Small f ∧ ∀ s, IsAlgebraic ℚ (f s)

def K : Subfield H where
  carrier := {z | ∃ f, Good f ∧ g f = z}
  zero_mem' := ⟨fun _ => 0, ⟨⟨0,0, fun _ _ _ => rfl⟩, fun _ => isAlgebraic_zero⟩, rfl⟩
  one_mem' := ⟨fun _ => 1, ⟨⟨0,0, fun _ _ _ => rfl⟩, fun _ => isAlgebraic_one⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨k,j,rfl⟩
    exact ⟨_, ⟨h.1.bin j.1 (· + ·), fun s => (h.2 s).add (j.2 s)⟩, rfl⟩
  neg_mem' := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨_, ⟨h.1.un Neg.neg, fun s => (h.2 s).neg⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨k,j,rfl⟩
    exact ⟨_, ⟨h.1.bin j.1 (· * ·), fun s => (h.2 s).mul (j.2 s)⟩, rfl⟩
  inv_mem' := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨_, ⟨h.1.un Inv.inv, fun s => (h.2 s).inv⟩, rfl⟩

lemma rep (x : K) : ∃ f, Good f ∧ g f = x.val := x.property

lemma roots (x : K) (hx : 0 < x) : ∃ y : K, y^2 = x := by
  obtain ⟨f,hf,he⟩ := rep x
  have h : Good (Real.sqrt ∘ f) := by
    refine ⟨hf.1.un Real.sqrt, fun s => IsAlgebraic.of_pow (n := 2) (by decide) ?_⟩
    simp only [comp_apply]
    rcases le_total 0 (f s) with hp|hp
    · rw [Real.sq_sqrt hp]
      exact hf.2 s
    · rw [Real.sqrt_eq_zero_of_nonpos hp, zero_pow (by decide : 2 ≠ 0)]
      exact isAlgebraic_zero
  refine ⟨⟨_, ⟨_,h,rfl⟩⟩, Subtype.ext ?_⟩
  have ht : c 0 < g f := he.symm ▸ (show c 0 < x.val from hx)
  change g (fun s => (Real.sqrt (f s)) ^ 2) = x.val
  rw [← he, geq]
  filter_upwards [glt.mp ht] with s hs
  exact Real.sq_sqrt hs.le

def act (d : ℤ) (x : K) : K :=
  let f := (rep x).choose
  let h := (rep x).choose_spec.1
  ⟨g (f ∘ sh d), ⟨_, ⟨h.1.shift d,fun s => h.2 (sh d s)⟩,rfl⟩⟩

lemma action (d : ℤ) (x : K) {f : X → ℝ} (hf : Small f) (e : g f = x.val) :
    (act d x).val = g (f ∘ sh d) :=
  geq.mpr ((transport (rep x).choose_spec.1.1 hf d Eq).mpr
    (geq.mp ((rep x).choose_spec.2.trans e.symm)))

lemma undo (d e : ℤ) (h : d+e=0) (x : K) : act e (act d x) = x := by
  obtain ⟨f,hf,he⟩ := rep x
  apply Subtype.ext
  rw [action e _ (hf.1.shift d) (action d x hf.1 he).symm, ← he]
  have p : (f ∘ sh d) ∘ sh e = f := by
    funext s
    have hs : sh d (sh e s) = s := by
      funext i
      simp [sh, add_assoc, h]
    simp only [comp_apply, hs]
  rw [p]

def sigma : K ≃+*o K where
  toFun := act 1
  invFun := act (-1)
  left_inv := undo 1 (-1) (by decide)
  right_inv := undo (-1) 1 (by decide)
  map_add' x y := by
    obtain ⟨f,hf,ef⟩ := rep x
    obtain ⟨k,hk,ek⟩ := rep y
    apply Subtype.ext
    rw [action 1 (x+y) (hf.1.bin hk.1 (· + ·)) (show g f + g k = x.val + y.val by rw [ef, ek])]
    change _ = (act 1 x).val + (act 1 y).val
    rw [action 1 x hf.1 ef, action 1 y hk.1 ek]
    rfl
  map_mul' x y := by
    obtain ⟨f,hf,ef⟩ := rep x
    obtain ⟨k,hk,ek⟩ := rep y
    apply Subtype.ext
    rw [action 1 (x*y) (hf.1.bin hk.1 (· * ·)) (show g f * g k = x.val * y.val by rw [ef, ek])]
    change _ = (act 1 x).val * (act 1 y).val
    rw [action 1 x hf.1 ef, action 1 y hk.1 ek]
    rfl
  map_le_map_iff' := by
    intro x y
    obtain ⟨f,hf,ef⟩ := rep x
    obtain ⟨k,hk,ek⟩ := rep y
    change (act 1 x).val ≤ (act 1 y).val ↔ x.val ≤ y.val
    rw [action 1 x hf.1 ef, action 1 y hk.1 ek, ← ef, ← ek, ← not_lt, ← not_lt, glt, glt]
    exact not_congr (transport hk.1 hf.1 1 (· < ·))

lemma fixed_alg (x : K) (h : sigma x = x) : ∃ r, IsAlgebraic ℚ r ∧ c r = x.val := by
  obtain ⟨f,hf,he⟩ := rep x
  obtain ⟨a,n,hd,_⟩ := hf.1.both hf.1
  have hx : act 1 x = x := h
  obtain ⟨r,hr⟩ := fixed a n f hd (by rw [← action 1 x hf.1 he, hx, he])
  obtain ⟨s,hs⟩ := (geq.mp hr).exists
  exact ⟨r, hs ▸ hf.2 s, hr.symm.trans he⟩

lemma nonarch : ¬ Archimedean K := by
  intro h
  let f : X → ℝ := fun s => s 0
  have hf : Good f := by
    refine ⟨⟨0,1,fun s t he => ?_⟩, fun s => ?_⟩
    · simp [f, he 0 le_rfl (by decide)]
    · exact isAlgebraic_natCast _
  let x : K := ⟨g f, ⟨f,hf,rfl⟩⟩
  obtain ⟨n,hn⟩ := h.arch x (show (0 : K) < 1 from zero_lt_one)
  rw [nsmul_one] at hn
  apply (not_lt_of_ge hn)
  change c (n : ℝ) < g f
  exact glt.mpr (coord (fun k => (n : ℝ) < (k : ℝ))
    ((eventually_gt_atTop n).mono fun k hk => by exact_mod_cast hk))

open Real Topology OMA.S_mo_433548_c2

/- 在更大的实数超积中取标准部分。圆上的坐标有界，故其半角有实极限。 -/
def Near (z : H) (r : ℝ) := ∃ f, g f = z ∧ Tendsto f (W : Filter X) (𝓝 r)

lemma close (r : ℝ) : Near (c r) r := ⟨_,rfl,tendsto_const_nhds⟩

variable {z w : H} {r t : ℝ}
lemma Near.add (h : Near z r) (j : Near w t) : Near (z+w) (r+t) := by
  obtain ⟨f,rfl,h⟩ := h
  obtain ⟨k,rfl,j⟩ := j
  exact ⟨fun s => f s+k s, rfl,h.add j⟩
lemma Near.mul (h : Near z r) (j : Near w t) : Near (z*w) (r*t) := by
  obtain ⟨f,rfl,h⟩ := h
  obtain ⟨k,rfl,j⟩ := j
  exact ⟨fun s => f s*k s, rfl,h.mul j⟩
lemma Near.sub (h : Near z r) (j : Near w t) : Near (z-w) (r-t) := by
  obtain ⟨f,rfl,h⟩ := h
  obtain ⟨k,rfl,j⟩ := j
  exact ⟨fun s => f s-k s, rfl,h.sub j⟩
lemma Near.neg (h : Near z r) : Near (-z) (-r) := by
  obtain ⟨f,rfl,h⟩ := h
  exact ⟨fun s => -f s, rfl,h.neg⟩
lemma Near.lt (h : Near z r) (j : Near w t) (e : r < t) : z < w := by
  obtain ⟨f,rfl,h⟩ := h
  obtain ⟨k,rfl,j⟩ := j
  obtain ⟨a,ha,ha'⟩ := exists_between e
  exact glt.mpr (((tendsto_order.mp h).2 a ha).and ((tendsto_order.mp j).1 a ha') |>.mono fun _ he => he.1.trans he.2)
lemma Near.le (h : Near z r) (j : Near w t) (e : z ≤ w) : r ≤ t :=
  le_of_not_gt fun l => (j.lt h l).not_ge e

lemma angle (x y : K) (hu : x^2+y^2=1) (hy : 0 ≤ y) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ π ∧ Near x.val (cos a) ∧ Near y.val (sin a) := by
  obtain ⟨f,_,hf⟩ := rep x
  obtain ⟨k,_,hk⟩ := rep y
  let u := fun s => arccos (f s)
  have mem : Set.Icc 0 π ∈ W.map u :=
    Ultrafilter.mem_map.mpr (show ∀ᶠ (s : X) in W, u s ∈ Set.Icc 0 π from
      Eventually.of_forall fun _ => ⟨arccos_nonneg _, arccos_le_pi _⟩)
  obtain ⟨a,ha,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
  have ht' : Tendsto u (W : Filter X) (𝓝 a) := ht
  have e : g (fun s => f s ^ 2 + k s ^ 2) = c 1 := by
    change (g f)^2+(g k)^2=1
    rw [hf,hk]
    exact congrArg Subtype.val hu
  have pos : c 0 ≤ g k := hk.symm ▸ (show c 0 ≤ y.val from hy)
  have ep : ∀ᶠ (s : X) in W, 0 ≤ k s := Germ.coe_le.mp pos
  refine ⟨a,ha.1,ha.2,⟨cos ∘ u,?_,continuous_cos.continuousAt.tendsto.comp ht'⟩,
    ⟨sin ∘ u,?_,continuous_sin.continuousAt.tendsto.comp ht'⟩⟩
  · rw [← hf, geq]
    filter_upwards [geq.mp e] with s hs
    exact cos_arccos (by nlinarith [sq_nonneg (k s)]) (by nlinarith [sq_nonneg (k s)])
  · rw [← hk, geq]
    filter_upwards [geq.mp e,ep] with s hs hp
    change sin (arccos (f s)) = k s
    rw [sin_arccos, show 1 - f s ^ 2 = k s ^ 2 by linarith, Real.sqrt_sq hp]

/- 只记录单侧的实数界，以允许外切线段无限大。 -/
def Over (z : H) (r : ℝ) := ∀ t : ℝ, t < r → c t < z
lemma Near.over (h : Near z r) : Over z r := fun t ht => (close t).lt h ht
lemma Over.add (h : Over z r) (j : Over w t) : Over (z+w) (r+t) := by
  intro a ha
  obtain ⟨b,hb,hbr⟩ := exists_between (show a-t < r by linarith)
  have hl := add_lt_add (h b hbr) (j (a-b) (by linarith))
  change c (b+(a-b)) < _ at hl
  rwa [show b+(a-b) = a by ring] at hl

/- 统一处理内接和外切两种周长。每段与相应圆弧的差在取定符号后
有非负实下界，只要半角的实增量为正就有严格正的实下界。 -/
def Gain (o : Bool) (z : H) (a : ℝ) :=
  ∃ b : ℝ, Over (if o then z else -z) b ∧
    (if o then 2*a else -(2*a)) ≤ b ∧ (0 < a → (if o then 2*a else -(2*a)) < b)

lemma Gain.add {o : Bool} (h : Gain o z r) (j : Gain o w t) : Gain o (z+w) (r+t) := by
  obtain ⟨a,ha,ea,sa⟩ := h
  obtain ⟨b,hb,eb,sb⟩ := j
  refine ⟨a+b,?_,?_,?_⟩
  · have hj := ha.add hb
    cases o <;> simpa [add_comm] using hj
  · cases o <;> simp at ea eb ⊢ <;> linarith
  · intro hrt
    cases o <;> simp at ea eb sa sb ⊢ <;> rcases lt_or_ge 0 r with hr|hr
    all_goals first | linarith [sa hr] | linarith [sb (show 0 < t by linarith)]

lemma inner_gain {d : ℝ} (h : Near z (2 * sin d)) (hd : 0 ≤ d) : Gain false z d := by
  refine ⟨_,h.neg.over,?_,?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hd.eq_or_lt with e|e
    · simp [← e]
    · linarith [Real.sin_lt e]
  · intro e
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [Real.sin_lt e]

/- 直接与正的内积相乘再比较，这也涵盖内积为正无穷小的情形。 -/
lemma outer_gain {d : ℝ} (h : Near z (2 * sin d)) (j : Near w (cos d))
    (hd : 0 ≤ d) (hp : d ≤ π) (hw : 0 < w) : Gain true (z/w) d := by
  have hc : 0 ≤ cos d := (close 0).le j hw.le
  have hd' : d ≤ π/2 := by
    by_contra! h'
    have ht := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp h'
    rw [cos_pi_div_two] at ht
    exact ht.not_ge hc
  have ex : ∃ b : ℝ, (∀ t < b, t * cos d < 2 * sin d) ∧ 2*d ≤ b ∧ (0 < d → 2*d < b) := by
    rcases hd.eq_or_lt with he|he
    · subst d
      exact ⟨0, by simp⟩
    rcases hd'.eq_or_lt with e|e
    · subst d
      refine ⟨π+1, ?_, by linarith, fun _ => by linarith⟩
      simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
    · have hcos := cos_pos_of_mem_Ioo (show d ∈ Set.Ioo (-(π/2)) (π/2) from
        ⟨by linarith [pi_pos],e⟩)
      have lt := Real.lt_tan he e
      refine ⟨2*tan d, ?_, by linarith, fun _ => by linarith⟩
      intro t ht
      rw [tan_eq_sin_div_cos, ← mul_div_assoc] at ht
      exact (lt_div_iff₀ hcos).mp ht
  obtain ⟨b,hb,eb,sb⟩ := ex
  exact ⟨b, fun a ha => (lt_div_iff₀ hw).mpr (((close a).mul j).lt h (hb a ha)), eb,sb⟩

lemma gain_chain {o : Bool} {n : ℕ} {x y p : K} (path : Chain o n x y p) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ π ∧ Near x.val (cos a) ∧ Near y.val (sin a) ∧ Gain o p.val a := by
  induction path with
  | start =>
    refine ⟨0,le_rfl,pi_pos.le,?_,?_,?_⟩
    · rw [cos_zero]; exact close 1
    · rw [sin_zero]; exact close 0
    · change Gain o 0 0
      exact ⟨0,by simp only [neg_zero, ite_self]; exact (close 0).over,by simp,by simp⟩
  | @step n x y p u v prev unit upper next bounded ih =>
    obtain ⟨a,ha,ha',hx,hy,hp⟩ := ih
    obtain ⟨b,hb,hb',hu,hv⟩ := angle u v unit upper
    refine ⟨b,hb,hb',hu,hv,?_⟩
    have hab : a ≤ b := by
      by_contra! e
      exact (cos_lt_cos_of_nonneg_of_le_pi hb ha' e).not_ge (hu.le hx next.le)
    have hdet : Near (2*(x.val*v.val-y.val*u.val)) (2*sin (b-a)) := by
      rw [sin_sub, mul_comm (sin b), mul_comm (cos b)]
      exact (close 2).mul ((hx.mul hv).sub (hy.mul hu))
    have hdot : Near (x.val*u.val+y.val*v.val) (cos (b-a)) := by
      rw [cos_sub, mul_comm (cos b), mul_comm (sin b)]
      exact (hx.mul hu).add (hy.mul hv)
    have hz : 0 ≤ b-a := sub_nonneg.mpr hab
    cases o
    · have hi := hp.add (inner_gain hdet hz)
      rw [show a+(b-a)=b by ring] at hi
      exact hi
    · have ho := hp.add (outer_gain hdet hdot hz (by linarith) (bounded rfl))
      rw [show a+(b-a)=b by ring] at ho
      exact ho

lemma full_gain {o : Bool} {n : ℕ} {p : K} (path : Chain o n (-1) 0 p) : Gain o p.val π := by
  obtain ⟨a,ha,ha',hx,_,hp⟩ := gain_chain path
  have j : Near ((-1 : K).val) (cos π) := by rw [cos_pi]; exact close (-1)
  have e := Real.strictAntiOn_cos.injOn (show a ∈ Set.Icc 0 π from ⟨ha,ha'⟩)
    (show π ∈ Set.Icc 0 π from ⟨pi_pos.le,le_rfl⟩)
    (le_antisymm (hx.le j le_rfl) (j.le hx le_rfl))
  exact e ▸ hp

lemma in_gap (x : K) (hx : Near x.val (2*π)) : PiGap x := by
  intro n _ p
  constructor
  · intro path
    obtain ⟨b,hb,_,e⟩ := full_gain path
    obtain ⟨a,l,r⟩ := exists_between (show -(2*π) < b from e pi_pos)
    exact neg_lt_neg_iff.mp ((hx.neg.lt (close a) l).trans (hb a r))
  · intro path
    obtain ⟨b,hb,_,e⟩ := full_gain path
    obtain ⟨a,l,r⟩ := exists_between (show 2*π < b from e pi_pos)
    exact (hx.lt (close a) l).trans (hb a r)

/- 在一个坐标上用有理数逼近 2π，得到域内的实际候选值。 -/
lemma realized : ∃ x : K, PiGap x := by
  choose q hq hq' using fun n : ℕ => exists_rat_btwn
    (show 2*π < 2*π + 1/((n : ℝ)+1) by exact lt_add_of_pos_right _ (by positivity))
  let f : X → ℝ := fun s => q (s 0)
  have hf : Good f := by
    refine ⟨⟨0,1,fun s t he => ?_⟩, fun s => isAlgebraic_ratCast ℚ _⟩
    simp [f,he 0 le_rfl (by decide)]
  refine ⟨⟨_, ⟨_,hf,rfl⟩⟩,in_gap _ ⟨f,rfl,tendsto_order.mpr ⟨?_,?_⟩⟩⟩
  · intro a ha
    exact Eventually.of_forall fun s => ha.trans (hq (s 0))
  · intro a ha
    have ht : Tendsto (fun n : ℕ => 2*π + 1/((n : ℝ)+1)) atTop (𝓝 (2*π)) := by
      simpa using (tendsto_const_nhds (x := 2*π)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact coord (fun n => (q n : ℝ) < a)
      (((tendsto_order.mp ht).2 a ha).mono fun n hn => (hq' n).trans hn)

def edge (o : Bool) (d : ℝ) := if o then 2*sin d / cos d else 2*sin d

lemma alg_const {r : ℝ} (hr : IsAlgebraic ℤ r) : c r ∈ K :=
  ⟨fun _ => r, ⟨⟨0,0,fun _ _ _ => rfl⟩,
    fun _ => hr.extendScalars (algebraMap ℤ ℚ).injective_int⟩, rfl⟩

/- 有理倍 π 的正弦和余弦是代数数，所以每个正 n 边形都可在 K 中实现。 -/
lemma regular (o : Bool) (n : ℕ) (hn : 3 ≤ n) :
    ∃ p : K, Chain o n (-1) 0 p ∧ p.val = c (n * edge o (π/n)) := by
  let d : ℝ := π/n
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 0 < d := div_pos pi_pos hn0
  have hnd : n*d = π := mul_div_cancel₀ _ hn0.ne'
  have hcos : 0 < cos d := by
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [pi_pos]
    · nlinarith [mul_lt_mul_of_pos_right hn' hd]
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ x y p : K, Chain o m x y p ∧ x.val = c (cos (m*d)) ∧
        y.val = c (sin (m*d)) ∧ p.val = c (m * edge o d) := by
    induction m with
    | zero =>
      refine ⟨1,0,0,.start,?_,?_,?_⟩ <;>
        simp only [Nat.cast_zero, zero_mul, cos_zero, sin_zero] <;> rfl
    | succ m ih =>
      obtain ⟨x,y,p,path,hx,hy,hp⟩ := ih (by omega)
      let a : ℝ := m*d
      let b : ℝ := (↑(m+1 : ℕ) : ℝ)*d
      have ab : b-a = d := by dsimp [b,a]; push_cast; ring
      have ha : 0 ≤ a := by unfold a; positivity
      have hb : b ≤ π := by
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd.le).trans hnd.le
      have eq : b = (((m+1 : ℕ) : ℚ)/n : ℚ) * π := by
        dsimp [b,d]
        push_cast
        ring
      have cu : c (cos b) ∈ K := by rw [eq]; exact alg_const (isAlgebraic_cos_rat_mul_pi _)
      have cv : c (sin b) ∈ K := by rw [eq]; exact alg_const (isAlgebraic_sin_rat_mul_pi _)
      let u : K := ⟨_,cu⟩
      let v : K := ⟨_,cv⟩
      have unit : u^2+v^2=1 := by
        apply Subtype.ext
        change c (cos b ^ 2 + sin b ^ 2) = c 1
        rw [cos_sq_add_sin_sq]
      have pos : 0 ≤ v := by
        change c 0 ≤ c (sin b)
        rw [← not_lt,clt,not_lt]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) hb
      have nxt : u < x := by
        change c (cos b) < x.val
        rw [hx, clt]
        exact cos_lt_cos_of_nonneg_of_le_pi ha hb (show a < b by linarith)
      have dot : (x*u+y*v).val = c (cos d) := by
        change x.val*c (cos b)+y.val*c (sin b) = _
        rw [hx,hy]
        change c (cos a*cos b+sin a*sin b) = c (cos d)
        have e := cos_sub b a
        rw [ab, mul_comm (cos b), mul_comm (sin b)] at e
        rw [e]
      have det : (2*(x*v-y*u)).val = c (2*sin d) := by
        change 2*(x.val*c (sin b)-y.val*c (cos b)) = _
        rw [hx,hy]
        change c (2*(cos a*sin b-sin a*cos b)) = c (2*sin d)
        have e := sin_sub b a
        rw [ab, mul_comm (sin b), mul_comm (cos b)] at e
        rw [e]
      have bnd : o = true → 0 < x*u+y*v := by
        intro _
        change c 0 < (x*u+y*v).val
        rw [dot,clt]
        exact hcos
      refine ⟨u,v,_,path.step unit pos nxt bnd,rfl,rfl,?_⟩
      have he : (if o then 2*(x*v-y*u)/(x*u+y*v) else 2*(x*v-y*u) : K).val =
          c (edge o d) := by
        cases o
        · exact det
        · change (2*(x*v-y*u)).val / (x*u+y*v).val = c (2*sin d / cos d)
          rw [det,dot]
          rfl
      rw [Subfield.coe_add, hp, he]
      change c (m*edge o d + edge o d) = c _
      rw [Nat.cast_succ, add_mul, one_mul]
  obtain ⟨x,y,p,path,hx,hy,hp⟩ := aux n le_rfl
  rw [hnd,cos_pi] at hx
  rw [hnd,sin_pi] at hy
  have ex : x = -1 := Subtype.ext hx
  have ey : y = 0 := Subtype.ext hy
  exact ⟨p,ex ▸ ey ▸ path,hp⟩

lemma limit_edge (o : Bool) :
    Tendsto (fun n : ℕ => (n : ℝ)*edge o (π/n)) atTop (𝓝 (2*π)) := by
  have ht : Tendsto (fun n : ℕ => π/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (n : ℝ)*(2*sin (π/n))) atTop (𝓝 (2*π)) := by
    have hh : Tendsto (fun n : ℕ => 2*π*sinc (π/n)) atTop (𝓝 (2*π)) := by
      simpa using (tendsto_const_nhds (x := 2*π)).mul (continuous_sinc.continuousAt.tendsto.comp ht)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  cases o
  · exact h
  · have j : Tendsto (fun n : ℕ => cos (π/n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_cos.continuousAt.tendsto.comp ht
    simpa only [edge, ↓reduceIte, Pi.div_def, mul_div_assoc, div_one] using h.div j one_ne_zero

lemma unique_const (x : K) (hx : PiGap x) {r : ℝ} (he : c r = x.val) : 2*π = r := by
  apply le_antisymm
  · apply le_of_tendsto (limit_edge false)
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨p,hp,ep⟩ := regular false n hn
    have h : p.val < x.val := (hx n hn p).1 hp
    rw [ep,← he,clt] at h
    exact h.le
  · apply ge_of_tendsto (limit_edge true)
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨p,hp,ep⟩ := regular true n hn
    have h : x.val < p.val := (hx n hn p).2 hp
    rw [ep,← he,clt] at h
    exact h.le

lemma moves (hπ : Transcendental ℚ π) (x : K) (hx : PiGap x) : sigma x ≠ x := by
  intro he
  obtain ⟨r,hr,er⟩ := fixed_alg x he
  rw [← unique_const x hx er] at hr
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  apply hπ
  exact IsAlgebraic.of_mul (by simp) h2 hr

end CircleShift
end

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
π 超越性部分改编自 OMA 项目（Apache-2.0）中
proofs/Transcendental.transcendental_gamma_one_div_two.lean 的 Lindemann 证明。 -/
section
open Polynomial Complex Finset

namespace OMAGammaHalf

private lemma complex_splits (p : ℂ[X]) : p.Splits := IsAlgClosed.splits p

private lemma card_aroots_int (q : ℤ[X]) : (q.aroots ℂ).card = q.natDegree := by
  have h1 : (q.map (algebraMap ℤ ℂ)).Splits := complex_splits _
  have h2 := h1.natDegree_eq_card_roots
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at h2
  exact h2.symm

private lemma symmetric_eval_monic_roots_mem_int
    {Q : ℤ[X]} (hQ : Q.Monic)
    {n : ℕ} (r : Fin n → ℂ)
    (hr : (Finset.univ.val.map r) = Q.aroots ℂ)
    (φ : MvPolynomial (Fin n) ℤ) (hφ : φ.IsSymmetric) :
    ∃ z : ℤ, MvPolynomial.aeval r φ = (z : ℂ) := by
  have hn : Q.natDegree = n := by
    have hcard : (Q.aroots ℂ).card = Q.natDegree := card_aroots_int Q
    rw [← hr, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) ℤ (n := n) (by simp)
    ⟨φ, (MvPolynomial.mem_symmetricSubalgebra φ).mpr hφ⟩
  have hPval : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) P = φ := by
    have h := congr_arg Subtype.val hP
    rw [MvPolynomial.esymmAlgHom_apply] at h
    exact h
  let c : Fin n → ℤ := fun i => (-1 : ℤ) ^ ((i : ℕ) + 1) * Q.coeff (n - ((i : ℕ) + 1))
  have hesymm : ∀ i : Fin n,
      MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) = (c i : ℂ) := by
    intro i
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    set Qc : ℂ[X] := Q.map (algebraMap ℤ ℂ)
    have hQc_monic : Qc.Monic := hQ.map (algebraMap ℤ ℂ)
    have hQc_deg : Qc.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hn]
    have hQc_roots : Qc.roots.card = Qc.natDegree := (complex_splits Qc).natDegree_eq_card_roots.symm
    have hle : n - ((i : ℕ) + 1) ≤ Qc.natDegree := by omega
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hQc_roots hle
    rw [hQc_monic.leadingCoeff, one_mul, hQc_deg] at hvieta
    have hsub : n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
    rw [hsub] at hvieta
    have hcoeff : Qc.coeff (n - ((i : ℕ) + 1)) = ((Q.coeff (n - ((i : ℕ) + 1)) : ℤ) : ℂ) := by
      simp [Qc]
    rw [hcoeff] at hvieta
    have hsign : ((-1 : ℂ) ^ ((i : ℕ) + 1)) * ((-1 : ℂ) ^ ((i : ℕ) + 1)) = 1 := by
      rw [← mul_pow]
      simp
    have hres : Qc.roots.esymm ((i : ℕ) + 1) =
        (-1 : ℂ) ^ ((i : ℕ) + 1) * ((Q.coeff (n - ((i : ℕ) + 1)) : ℤ) : ℂ) := by
      calc Qc.roots.esymm ((i : ℕ) + 1)
          = 1 * Qc.roots.esymm ((i : ℕ) + 1) := (one_mul _).symm
        _ = ((-1 : ℂ) ^ ((i : ℕ) + 1) * (-1 : ℂ) ^ ((i : ℕ) + 1)) * Qc.roots.esymm ((i : ℕ) + 1) := by
            rw [hsign]
        _ = (-1 : ℂ) ^ ((i : ℕ) + 1) * ((-1 : ℂ) ^ ((i : ℕ) + 1) * Qc.roots.esymm ((i : ℕ) + 1)) := by
            ring
        _ = (-1 : ℂ) ^ ((i : ℕ) + 1) * ((Q.coeff (n - ((i : ℕ) + 1)) : ℤ) : ℂ) := by
            rw [← hvieta]
    simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact hres
  refine ⟨MvPolynomial.eval c P, ?_⟩
  rw [← hPval]
  have hcomp : (MvPolynomial.aeval r).comp
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) =
      MvPolynomial.aeval (fun i : Fin n => (c i : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hesymm i]
  have h1 := AlgHom.congr_fun hcomp P
  simp only [AlgHom.comp_apply] at h1
  rw [h1]
  have h2 : ∀ R : MvPolynomial (Fin n) ℤ,
      MvPolynomial.aeval (fun i : Fin n => (c i : ℂ)) R =
      ((MvPolynomial.eval c R : ℤ) : ℂ) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  exact h2 P

private noncomputable def monicScale (f : ℤ[X]) : ℤ[X] :=
  if f.natDegree = 0 then 1
  else
    X ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree,
        C (f.leadingCoeff ^ (f.natDegree - 1 - i) * f.coeff i) * X ^ i

private lemma monicScale_monic (f : ℤ[X]) : (monicScale f).Monic := by
  unfold monicScale
  split_ifs with h0
  · exact Polynomial.monic_one
  · refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp)]
    intro i hi
    rw [Finset.mem_range] at hi
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast hi

private lemma monicScale_aroots {f : ℤ[X]} (hf : f ≠ 0) :
    (monicScale f).aroots ℂ = (f.aroots ℂ).map (fun r => (f.leadingCoeff : ℂ) * r) := by
  set d := f.natDegree
  set L := f.leadingCoeff
  have hL : (L : ℂ) ≠ 0 := by
    have : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    exact_mod_cast this
  by_cases hd : d = 0
  · have hd' : f.natDegree = 0 := hd
    have hroots : f.aroots ℂ = 0 := by
      have hcard : (f.aroots ℂ).card = 0 := by rw [card_aroots_int, hd']
      exact Multiset.card_eq_zero.mp hcard
    simp [monicScale, hd', hroots]
  · set fc : ℂ[X] := f.map (algebraMap ℤ ℂ)
    set Qc : ℂ[X] := (monicScale f).map (algebraMap ℤ ℂ)
    have hcomp : Qc.comp (C (L : ℂ) * X) = C ((L : ℂ) ^ (d - 1)) * fc := by
      have hd' : f.natDegree ≠ 0 := hd
      have hQc_def : Qc = X ^ d +
          ∑ i ∈ Finset.range d, C ((L : ℂ) ^ (d - 1 - i) * (f.coeff i : ℂ)) * X ^ i := by
        unfold Qc monicScale
        rw [if_neg hd']
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
          Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow]
        rfl
      rw [hQc_def]
      simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hfc : fc = C (L : ℂ) * X ^ d + ∑ i ∈ Finset.range d, C (f.coeff i : ℂ) * X ^ i := by
        have hsum := Polynomial.as_sum_range' fc (d + 1) (by
          rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)]
          omega)
        simp only [← Polynomial.C_mul_X_pow_eq_monomial] at hsum
        rw [Finset.sum_range_succ, add_comm] at hsum
        have htop : fc.coeff d = (L : ℂ) := by
          rw [Polynomial.coeff_map]
          rfl
        rw [htop] at hsum
        have hlow : ∑ i ∈ Finset.range d, C (fc.coeff i) * X ^ i =
            ∑ i ∈ Finset.range d, C (f.coeff i : ℂ) * X ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.coeff_map]
          rfl
        rw [← hlow]
        exact hsum
      rw [hfc, mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_succ]
        have : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
        rw [this]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [mul_pow, ← C_pow]
        have hexp : d - 1 - i + i = d - 1 := Nat.sub_add_cancel (by omega)
        rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
        congr 2
        calc (L : ℂ) ^ (d - 1 - i) * (f.coeff i : ℂ) * (L : ℂ) ^ i
            = ((L : ℂ) ^ (d - 1 - i) * (L : ℂ) ^ i) * (f.coeff i : ℂ) := by ring
          _ = (L : ℂ) ^ (d - 1 - i + i) * (f.coeff i : ℂ) := by rw [← pow_add]
          _ = (L : ℂ) ^ (d - 1) * (f.coeff i : ℂ) := by rw [hexp]
    have hfc_prod : fc = C (L : ℂ) * ((f.aroots ℂ).map (fun r => X - C r)).prod := by
      have hcard : fc.roots.card = fc.natDegree := (complex_splits fc).natDegree_eq_card_roots.symm
      have hlead : fc.leadingCoeff = (L : ℂ) := by
        exact Polynomial.leadingCoeff_map_of_injective
          (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective) f
      have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
      rw [hlead] at h
      exact h.symm
    have hprod_eq : Qc.comp (C (L : ℂ) * X) =
        (((f.aroots ℂ).map (fun r => X - C ((L : ℂ) * r))).prod).comp (C (L : ℂ) * X) := by
      rw [hcomp, hfc_prod, ← mul_assoc, ← C_mul, ← pow_succ]
      have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
      rw [hd1]
      have hcard : (f.aroots ℂ).card = d := card_aroots_int f
      rw [Polynomial.multiset_prod_comp]
      simp only [Multiset.map_map, Function.comp_def, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hfact : ∀ r : ℂ, C (L : ℂ) * X - C ((L : ℂ) * r) = C (L : ℂ) * (X - C r) := by
        intro r; rw [map_mul, mul_sub]
      simp_rw [hfact]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, C_pow]
    have hQc_eq : Qc = ((f.aroots ℂ).map (fun r => X - C ((L : ℂ) * r))).prod := by
      have h := congr_arg (fun p => p.comp (C ((L : ℂ)⁻¹) * X)) hprod_eq
      simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp] at h
      have hinv : C (L : ℂ) * (C ((L : ℂ)⁻¹) * X) = X := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hL, map_one, one_mul]
      rw [hinv, Polynomial.comp_X, Polynomial.comp_X] at h
      exact h
    change Qc.roots = _
    rw [hQc_eq]
    have hmap : ((f.aroots ℂ).map (fun r => X - C ((L : ℂ) * r))) =
        (((f.aroots ℂ).map (fun r => (L : ℂ) * r)).map (fun a => X - C a)) := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

private lemma exists_fin_indexing (s : Multiset ℂ) :
    ∃ r : Fin s.card → ℂ, Finset.univ.val.map r = s := by
  let l := s.toList
  have hl : l.length = s.card := Multiset.length_toList s
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  have huniv : (Finset.univ : Finset (Fin s.card)).val = (List.finRange s.card : Multiset (Fin s.card)) := by
    rfl
  rw [huniv, Multiset.map_coe]
  have hlist : (List.finRange s.card).map (fun i : Fin s.card => l.get (i.cast hl.symm)) = l := by
    apply List.ext_get (by simp [hl])
    intro i hi1 hi2
    simp
  rw [hlist, Multiset.coe_toList]

private lemma sum_aeval_roots_mul_leadingCoeff_pow_mem_int
    {f : ℤ[X]} (hf : f ≠ 0) (g : ℤ[X]) {K : ℕ} (hK : g.natDegree ≤ K) :
    ∃ z : ℤ, ((f.leadingCoeff : ℂ) ^ K) * ((f.aroots ℂ).map (fun r => Polynomial.aeval r g)).sum =
      (z : ℂ) := by
  set L := f.leadingCoeff
  set n := (f.aroots ℂ).card
  obtain ⟨r, hr⟩ := exists_fin_indexing (f.aroots ℂ)
  have hQ_monic : (monicScale f).Monic := monicScale_monic f
  have hQ_roots : Finset.univ.val.map (fun i : Fin n => (L : ℂ) * r i) = (monicScale f).aroots ℂ := by
    rw [monicScale_aroots hf, ← hr, Multiset.map_map]
    rfl
  have hpow_int : ∀ k : ℕ, ∃ z : ℤ, (∑ i : Fin n, ((L : ℂ) * r i) ^ k) = (z : ℂ) := by
    intro k
    obtain ⟨z, hz⟩ := symmetric_eval_monic_roots_mem_int hQ_monic
      (fun i : Fin n => (L : ℂ) * r i) hQ_roots (MvPolynomial.psum (Fin n) ℤ k)
      (MvPolynomial.psum_isSymmetric (Fin n) ℤ k)
    refine ⟨z, ?_⟩
    rw [← hz]
    simp [MvPolynomial.psum, map_sum, map_pow]
  choose z_pow hz_pow using hpow_int
  refine ⟨∑ k ∈ Finset.range (K + 1), g.coeff k * L ^ (K - k) * z_pow k, ?_⟩
  have hsum_r : ((f.aroots ℂ).map (fun r => Polynomial.aeval r g)).sum =
      ∑ i : Fin n, Polynomial.aeval (r i) g := by
    rw [← hr, Multiset.map_map]
    rfl
  rw [hsum_r]
  have haeval_sum : ∀ x : ℂ, Polynomial.aeval x g =
      ∑ k ∈ Finset.range (K + 1), (g.coeff k : ℂ) * x ^ k := by
    intro x
    rw [Polynomial.aeval_eq_sum_range' (by omega : g.natDegree < K + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  simp_rw [haeval_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← hz_pow k, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow]
  have hexp : K - k + k = K := Nat.sub_add_cancel (by omega)
  calc (L : ℂ) ^ K * ((g.coeff k : ℂ) * r i ^ k)
      = (g.coeff k : ℂ) * ((L : ℂ) ^ (K - k + k) * r i ^ k) := by rw [hexp]; ring
    _ = (g.coeff k : ℂ) * (L : ℂ) ^ (K - k) * ((L : ℂ) ^ k * r i ^ k) := by rw [pow_add]; ring

private lemma exists_subset_sum_poly {q : ℤ[X]} (hq : q ≠ 0)
    (hroot : Polynomial.aeval (Real.pi * Complex.I) q = 0) :
    ∃ (f : ℤ[X]) (M : ℕ), 0 < M ∧ f.eval 0 ≠ 0 ∧ f ≠ 0 ∧
      (M : ℂ) + ((f.aroots ℂ).map Complex.exp).sum = 0 := by
  set a := q.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have ha_ne_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha_ne
  set n := (q.aroots ℂ).card
  obtain ⟨α, hα⟩ := exists_fin_indexing (q.aroots ℂ)
  have hQ_monic : (monicScale q).Monic := monicScale_monic q
  let γ : Fin n → ℂ := fun j => (a : ℂ) * α j
  have hQ_roots : Finset.univ.val.map γ = (monicScale q).aroots ℂ := by
    rw [monicScale_aroots hq, ← hα, Multiset.map_map]
    rfl
  -- Define Phi(T) = ∏_{S : Finset (Fin n)} (T - C (∑ j ∈ S, X j)) over MvPolynomial (Fin n) ℤ
  let Φ : (MvPolynomial (Fin n) ℤ)[X] :=
    ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, MvPolynomial.X j))
  have hΦ_symm : ∀ k : ℕ, (Φ.coeff k).IsSymmetric := by
    intro k σ
    have hmap : Φ.map (MvPolynomial.rename σ).toRingHom = Φ := by
      unfold Φ
      rw [Polynomial.map_prod]
      refine Finset.prod_equiv (Equiv.finsetCongr σ) (by simp) ?_
      intro S _
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      simp [Equiv.finsetCongr_apply, Finset.sum_map]
    have hcoeff := congr_arg (fun p => p.coeff k) hmap
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff
  have hΦ_deg : Φ.natDegree ≤ Fintype.card (Finset (Fin n)) := by
    have h1 := Polynomial.natDegree_prod_le (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S : Finset (Fin n) => (X - C (∑ j ∈ S, MvPolynomial.X j) : (MvPolynomial (Fin n) ℤ)[X]))
    calc Φ.natDegree
        ≤ ∑ S : Finset (Fin n), (X - C (∑ j ∈ S, MvPolynomial.X j) : (MvPolynomial (Fin n) ℤ)[X]).natDegree := h1
      _ = ∑ _S : Finset (Fin n), 1 := by
          refine Finset.sum_congr rfl fun S _ => Polynomial.natDegree_X_sub_C _
      _ = Fintype.card (Finset (Fin n)) := by simp
  have hcoeff_int : ∀ k : ℕ, ∃ c : ℤ, MvPolynomial.aeval γ (Φ.coeff k) = (c : ℂ) :=
    fun k => symmetric_eval_monic_roots_mem_int hQ_monic γ hQ_roots (Φ.coeff k) (hΦ_symm k)
  choose c hc using hcoeff_int
  let N := Fintype.card (Finset (Fin n))
  let F₀ : ℤ[X] := ∑ k ∈ Finset.range (N + 1), C (c k) * X ^ k
  have hF₀_map : F₀.map (algebraMap ℤ ℂ) = ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, γ j)) := by
    have h1 : Φ.map (MvPolynomial.aeval γ).toRingHom =
        ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, γ j)) := by
      unfold Φ
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp [map_sum]
    rw [← h1]
    ext k
    simp only [F₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k < N + 1
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro b _ hbk; simp [hbk.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · have hzero : Φ.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hzero]
      · intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
  let F : ℤ[X] := F₀.comp (C a * X)
  have hF_map : F.map (algebraMap ℤ ℂ) =
      C ((a : ℂ) ^ N) * ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, α j)) := by
    have hcomp : F.map (algebraMap ℤ ℂ) = (F₀.map (algebraMap ℤ ℂ)).comp (C (a : ℂ) * X) := by
      simp [F, Polynomial.map_comp]
    rw [hcomp, hF₀_map, Polynomial.prod_comp]
    have hterm : ∀ S : Finset (Fin n),
        (X - C (∑ j ∈ S, γ j)).comp (C (a : ℂ) * X) = C (a : ℂ) * (X - C (∑ j ∈ S, α j)) := by
      intro S
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp only [γ, ← Finset.mul_sum, map_mul, mul_sub]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, C_pow]
    rfl
  -- Split the product over S into S with sum = 0 and S with sum ≠ 0
  let S0 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ∑ j ∈ S, α j = 0)
  let S1 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ∑ j ∈ S, α j ≠ 0)
  let M : ℕ := S0.card
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨∅, by simp [S0]⟩
  have hsplit : (∏ S : Finset (Fin n), (X - C (∑ j ∈ S, α j))) =
      X ^ M * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j)) := by
    have hpart := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun S : Finset (Fin n) => ∑ j ∈ S, α j = 0)
      (f := fun S => (X - C (∑ j ∈ S, α j)))).symm
    rw [hpart]
    congr 1
    calc (∏ S ∈ S0, (X - C (∑ j ∈ S, α j)))
        = ∏ _S ∈ S0, (X : ℂ[X]) := by
            refine Finset.prod_congr rfl fun S hS => ?_
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hS
            simp [hS]
      _ = X ^ M := by rw [Finset.prod_const]
  have hF_map2 : F.map (algebraMap ℤ ℂ) =
      X ^ M * (C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) := by
    rw [hF_map, hsplit]; ring
  -- Since X ^ M divides F.map _, all coefficients of F below M are 0, so X ^ M ∣ F in ℤ[X]
  have hXM_dvd : X ^ M ∣ F := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h0 : (F.map (algebraMap ℤ ℂ)).coeff d = 0 := by
      rw [hF_map2, Polynomial.coeff_X_pow_mul']
      simp [hd]
    rw [Polynomial.coeff_map] at h0
    exact Int.cast_eq_zero.mp h0
  obtain ⟨f, hf_eq⟩ := hXM_dvd
  have hf_map : f.map (algebraMap ℤ ℂ) =
      C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j)) := by
    have h1 : (X : ℂ[X]) ^ M * f.map (algebraMap ℤ ℂ) =
        (X : ℂ[X]) ^ M * (C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) := by
      rw [← hF_map2, hf_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    exact mul_left_cancel₀ (pow_ne_zero M Polynomial.X_ne_zero) h1
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hc0 : (f.map (algebraMap ℤ ℂ)).eval 0 = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero]
      have : f.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0]
      simp [this]
    rw [hf_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hc0
    rcases mul_eq_zero.mp hc0 with ha0 | hprod0
    · exact pow_ne_zero N ha_ne_c ha0
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨S, hS, hS0⟩ := hprod0
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        neg_eq_zero] at hS0
      exact hS hS0
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hf_eval0
  have hf_aroots : f.aroots ℂ = S1.val.map (fun S => ∑ j ∈ S, α j) := by
    change (f.map (algebraMap ℤ ℂ)).roots = _
    rw [hf_map, Polynomial.roots_C_mul _ (pow_ne_zero N ha_ne_c)]
    have hprod : (∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) =
        ((S1.val.map (fun S => ∑ j ∈ S, α j)).map (fun z => X - C z)).prod := by
      rw [Multiset.map_map]; rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  -- Now prove (M : ℂ) + ∑_{r ∈ f.aroots ℂ} exp r = 0
  have hpi_root : Real.pi * Complex.I ∈ q.aroots ℂ := by
    rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff
      (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)).mpr hq)]
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot
  rw [← hα, Multiset.mem_map] at hpi_root
  obtain ⟨i0, _, hi0⟩ := hpi_root
  have hprod_zero : (∏ j : Fin n, (Complex.exp (α j) + 1)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [hi0, Complex.exp_pi_mul_I]
    ring
  have hexpand : (∏ j : Fin n, (Complex.exp (α j) + 1)) =
      ∑ S : Finset (Fin n), Complex.exp (∑ j ∈ S, α j) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const_one, mul_one, Complex.exp_sum]
  have hsum_zero : (∑ S : Finset (Fin n), Complex.exp (∑ j ∈ S, α j)) = 0 :=
    hexpand.symm.trans hprod_zero
  have hsum_split : (∑ S : Finset (Fin n), Complex.exp (∑ j ∈ S, α j)) =
      (M : ℂ) + ((f.aroots ℂ).map Complex.exp).sum := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun S : Finset (Fin n) => ∑ j ∈ S, α j = 0)
      (f := fun S => Complex.exp (∑ j ∈ S, α j))).symm
    rw [hpart]
    congr 1
    · calc (∑ S ∈ S0, Complex.exp (∑ j ∈ S, α j))
          = ∑ _S ∈ S0, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hS
              rw [hS, Complex.exp_zero]
        _ = (M : ℂ) := by simp [M]
    · rw [hf_aroots, Multiset.map_map]
      rfl
  exact ⟨f, M, hM_pos, hf_eval0, hf_ne, hsum_split.symm.trans hsum_zero⟩

private lemma not_isAlgebraic_int_pi_mul_I : ¬ ∃ q : ℤ[X], q ≠ 0 ∧
    Polynomial.aeval (Real.pi * Complex.I) q = 0 := by
  rintro ⟨q, hq, hroot⟩
  obtain ⟨f, M, hM_pos, hf0, hf_ne, hsum_exp⟩ := exists_subset_sum_poly hq hroot
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set L : ℤ := f.leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  set D : ℕ := f.natDegree
  set m : ℕ := (f.aroots ℂ).card
  set B : ℝ := max |c| 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_nonneg : 0 ≤ B := by positivity
  set C0 : ℝ := ((L.natAbs : ℝ) ^ D) * B
  have hC0_nonneg : 0 ≤ C0 := by positivity
  -- Choose a sufficiently large prime p
  have htend : Filter.Tendsto (fun k : ℕ => ((m : ℝ) * C0) * (C0 ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds (((m : ℝ) * C0) * 0)) :=
    (Real.summable_pow_div_factorial C0).tendsto_atTop_zero.const_mul _
  rw [mul_zero] at htend
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ((m : ℝ) * C0) * (C0 ^ k / (k.factorial : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  let bound : ℕ := max (K0 + 1) (max (f.eval 0).natAbs (max M L.natAbs) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
  have hp_gt_f0 : p > (f.eval 0).natAbs := by omega
  have hp_gt_M : p > M := by omega
  have hp_gt_L : p > L.natAbs := by omega
  have hp_ge_K0 : K0 ≤ p - 1 := by omega
  have hsmall : (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ) < 1 := by
    have h := hK0 (p - 1) hp_ge_K0
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
    calc (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ)
        = (m : ℝ) * C0 ^ (p - 1 + 1) / ((p - 1).factorial : ℝ) := by rw [hp1]
      _ = ((m : ℝ) * C0) * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)) := by rw [pow_succ]; ring
      _ < 1 := h
  obtain ⟨np, hnp_ndvd, gp, hgp_deg, happrox⟩ := hc p hp_gt_f0 hp_prime
  have hgp_le : gp.natDegree ≤ p * D := hgp_deg.trans (Nat.sub_le _ _)
  obtain ⟨Z, hZ⟩ := sum_aeval_roots_mul_leadingCoeff_pow_mem_int hf_ne gp hgp_le
  -- Define integer N = - L^(p*D) * np * M - p * Z
  let N : ℤ := -(L ^ (p * D) * np * (M : ℤ)) - (p : ℤ) * Z
  -- 1. Show p does not divide N, hence N ≠ 0
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hp_dvd_prod : (p : ℤ) ∣ L ^ (p * D) * np * (M : ℤ) := ⟨-Z, by linarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int.dvd_or_dvd hp_dvd_prod with h1 | hpM
    · rcases hp_int.dvd_or_dvd h1 with hpLpow | hpnp
      · have hpL : (p : ℤ) ∣ L := hp_int.dvd_of_dvd_pow hpLpow
        have hnat : p ∣ L.natAbs := Int.natCast_dvd.mp hpL
        have hpos : 0 < L.natAbs := Int.natAbs_pos.mpr hL_ne
        have hle := Nat.le_of_dvd hpos hnat
        omega
      · exact hnp_ndvd hpnp
    · have hnat : p ∣ M := Int.ofNat_dvd.mp hpM
      have hle := Nat.le_of_dvd hM_pos hnat
      omega
  obtain ⟨r_fin, hr_fin⟩ := exists_fin_indexing (f.aroots ℂ)
  -- 2. Show (N : ℂ) = L^(p*D) * ∑_{i : Fin m} (np * exp (r_fin i) - p * aeval (r_fin i) gp)
  have hN_eq : (N : ℂ) = ((L : ℂ) ^ (p * D)) *
      ∑ i : Fin m, ((np : ℂ) * Complex.exp (r_fin i) - (p : ℂ) * Polynomial.aeval (r_fin i) gp) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
    have hexp_sum : (∑ i : Fin m, Complex.exp (r_fin i)) = ((f.aroots ℂ).map Complex.exp).sum := by
      rw [← hr_fin, Multiset.map_map]; rfl
    have hgp_sum : (∑ i : Fin m, Polynomial.aeval (r_fin i) gp) =
        ((f.aroots ℂ).map (fun r => Polynomial.aeval r gp)).sum := by
      rw [← hr_fin, Multiset.map_map]; rfl
    rw [hexp_sum, hgp_sum]
    have hexp_eq : ((f.aroots ℂ).map Complex.exp).sum = -(M : ℂ) := by
      linear_combination hsum_exp
    rw [hexp_eq]
    have hZterm : (L : ℂ) ^ (p * D) * ((p : ℂ) * ((f.aroots ℂ).map (fun r => Polynomial.aeval r gp)).sum) =
        (p : ℂ) * (Z : ℂ) := by
      rw [← hZ]; ring
    rw [hZterm]
    simp only [N, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  -- 3. Bound ‖(N : ℂ)‖ < 1
  have hN_lt : ‖(N : ℂ)‖ < 1 := by
    rw [hN_eq, norm_mul, Complex.norm_pow]
    have hLnorm : ‖(L : ℂ)‖ = (L.natAbs : ℝ) := by
      rw [Complex.norm_intCast]
      have h1 : |(L : ℝ)| = ((|L| : ℤ) : ℝ) := by exact_mod_cast rfl
      rw [h1, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hLnorm]
    have hterm_bound : ∀ i : Fin m,
        ‖(np : ℂ) * Complex.exp (r_fin i) - (p : ℂ) * Polynomial.aeval (r_fin i) gp‖ ≤
          B ^ p / ((p - 1).factorial : ℝ) := by
      intro i
      have hi_mem : r_fin i ∈ f.aroots ℂ := by
        rw [← hr_fin]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      have h := happrox hi_mem
      simp only [zsmul_eq_mul, nsmul_eq_mul] at h
      refine h.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
        _ ≤ B ^ p := pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p
    have hsum_norm : ‖∑ i : Fin m, ((np : ℂ) * Complex.exp (r_fin i) -
          (p : ℂ) * Polynomial.aeval (r_fin i) gp)‖ ≤
        (m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ)) := by
      calc ‖∑ i : Fin m, ((np : ℂ) * Complex.exp (r_fin i) -
              (p : ℂ) * Polynomial.aeval (r_fin i) gp)‖
          ≤ ∑ i : Fin m, ‖(np : ℂ) * Complex.exp (r_fin i) -
              (p : ℂ) * Polynomial.aeval (r_fin i) gp‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, (B ^ p / ((p - 1).factorial : ℝ)) :=
            Finset.sum_le_sum fun i _ => hterm_bound i
        _ = (m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (L.natAbs : ℝ) ^ (p * D) * ‖∑ i : Fin m, ((np : ℂ) * Complex.exp (r_fin i) -
            (p : ℂ) * Polynomial.aeval (r_fin i) gp)‖
        ≤ (L.natAbs : ℝ) ^ (p * D) * ((m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ) := by
          simp only [C0, mul_pow, ← pow_mul, mul_comm D p]
          ring
      _ < 1 := hsmall
  have hN_ge1 : (1 : ℝ) ≤ ‖(N : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  linarith

private lemma rat_poly_to_int_poly {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ q : ℤ[X], q ≠ 0 ∧ Polynomial.aeval x q = 0 := by
  obtain ⟨p, hp_ne, hp_root⟩ := h
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let q : ℤ[X] := ∑ i ∈ p.support, C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (algebraMap ℤ ℚ) = C (d : ℚ) * p := by
    ext i
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
        have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
        have hmul : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat := Rat.num_div_den (p.coeff i)
        calc ((p.coeff i).num : ℚ) * ((d / (p.coeff i).den : ℕ) : ℚ)
            = (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) *
                (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ)) := by
                field_simp [hden_ne]
          _ = p.coeff i * (d : ℚ) := by rw [hrat, hmul]
          _ = (d : ℚ) * p.coeff i := mul_comm _ _
      · intro b _ hbi; simp [hbi.symm]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro b hb; simp [show i ≠ b by intro h; subst h; exact hi hb]
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    rw [hq0, Polynomial.map_zero] at hq_map
    have hmul0 : C (d : ℚ) * p = 0 := hq_map.symm
    rcases mul_eq_zero.mp hmul0 with hC0 | hp0
    · exact hd_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hp_ne hp0
  · have h1 : Polynomial.aeval x q = Polynomial.aeval x (q.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [h1, hq_map, map_mul, hp_root, mul_zero]

end OMAGammaHalf

private theorem circle_pi_transcendental : Transcendental ℚ Real.pi := by
  intro hpi_alg
  have hpi_c : IsAlgebraic ℚ (Real.pi : ℂ) := by
    obtain ⟨p, hp_ne, hp_root⟩ := hpi_alg
    refine ⟨p, hp_ne, ?_⟩
    have h := Polynomial.aeval_algebraMap_apply ℂ Real.pi p
    rw [hp_root, map_zero] at h
    exact h
  have hI_alg : IsAlgebraic ℚ Complex.I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have h2 := congr_arg (fun p => p.coeff 2) h0
      simp [Polynomial.coeff_one] at h2
    · simp
  have hpiI : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := hpi_c.mul hI_alg
  exact OMAGammaHalf.not_isAlgebraic_int_pi_mul_I (OMAGammaHalf.rat_poly_to_int_poly hpiI)

end

open CircleShift in
theorem OMA.solution : type_of% @OMA.S_mo_433548_c2.main := by
  exact ⟨K, inferInstance, inferInstance, inferInstance, roots, nonarch, realized,
    sigma, moves circle_pi_transcendental⟩
