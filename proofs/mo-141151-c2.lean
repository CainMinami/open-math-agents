import OMAStatements.S_mo_141151_c2

/-!
令 p 为圆周标号之和，i 为把单个粒子放在原点的映射，故 p ∘ i = id。
f 将原配置移入正半空间，再在原点放置标号为 p(x) 的粒子。
于是 p(f(x)) = 2p(x)，且 Ωf(a) 同伦于先走 Ωi(Ωp(a)) 再走 a。
用二重覆盖将 Ωp(Ωf(a)) 逐点除二，就能反向拼接以消去第一段。

取单个粒子的标号绕圆周一圈得到环路 γ。Ωf 把 γ 送到 γ 与自身的拼接所在的
路径分支。如果 f 有同伦左逆，或上述环路左逆同伦于 H-同态，投影后便会使
圆周的生成元成为某个环路的平方，和二重覆盖的提升终点矛盾。
-/

namespace OMA.S_mo_141151_c2

noncomputable section
open scoped unitInterval
open Topology

/- 无序配置上的标号和。 -/

def record (c : QCircle) : Multiset Particle :=
  Quot.lift visible (fun _ _ h => h) c

lemma record_inj : Function.Injective record := by
  intro x y
  induction x using Quot.inductionOn with
  | h c =>
    induction y using Quot.inductionOn with
    | h d => exact fun h => Quot.sound h

def onBag {M : Type} [AddCommMonoid M] (f : Particle → M) : Multiset Particle →+ M where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] lemma onBag_single {M : Type} [AddCommMonoid M] (f : Particle → M) (p : Particle) :
    onBag f {p} = f p := by
  change (Multiset.map f {p}).sum = f p
  simp

def mass (x : QCircle) : T := onBag Prod.snd (record x)

lemma mass_mk (c : Presentations) : mass (Quot.mk sameConfig c) = ∑ i, (c.2.val i).2 := by
  change onBag Prod.snd (visible c) = _
  rw [visible, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (c.2.val i).2 = 0 <;> simp [keep, h]

lemma mass_cont : Continuous mass := by
  apply (isQuotientMap_quot_mk (r := sameConfig)).continuous_iff.mpr
  apply continuous_sigma
  intro k
  simp only [Function.comp_apply, mass_mk]
  change Continuous fun c : Chart k => ∑ i, (c.val i).2
  apply continuous_finsetSum
  intro i _
  have hc : Continuous fun c : Chart k => (c.val : Fin k.1 → Particle) := continuous_subtype_val
  exact ((continuous_apply i).comp hc).snd

@[simp] lemma record_base : record base = 0 := by
  change visible _ = _
  simp [visible]

@[simp] lemma mass_base : mass base = 0 := by simp [mass]

/- 沿首坐标把配置压入正半空间，给新粒子留出原点。 -/

def squeeze (s : I) (x : ℝ) := (1 - (s : ℝ)) * Real.exp x + s * x

lemma squeeze_mono (s : I) : StrictMono (squeeze s) := by
  intro x y h
  unfold squeeze
  rcases lt_or_eq_of_le s.2.2 with hs | hs
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) (sub_pos.mpr hs))
      (mul_le_mul_of_nonneg_left h.le s.2.1)
  · simpa [hs] using h

def move (s : I) (p : Particle) : Particle := ((squeeze s p.1.1, p.1.2), p.2)

def moved (s : I) {k} (c : Chart k) : Chart k :=
  ⟨fun i => move s (c.val i), by
    intro i j e
    exact c.property.1 (Prod.ext ((squeeze_mono s).injective (congrArg Prod.fst e))
      (show (move s (c.val i)).1.2 = (move s (c.val j)).1.2 from congrArg Prod.snd e)), c.property.2⟩

def movedRaw (s : I) (c : Presentations) : Presentations := ⟨c.1, moved s c.2⟩

def shiftBag (s : I) := onBag (fun p => ({move s p} : Multiset Particle))

lemma visible_moved (s : I) (c : Presentations) :
    visible (movedRaw s c) = shiftBag s (visible c) := by
  rw [visible, visible, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change keep (move s (c.2.val i)) = shiftBag s (keep (c.2.val i))
  by_cases h : (c.2.val i).2 = 0 <;> simp [keep, shiftBag, move, h]

def slide (s : I) : QCircle → QCircle :=
  Quot.lift (fun c => Quot.mk sameConfig (movedRaw s c)) (by
    intro c d h
    apply Quot.sound
    exact (visible_moved s c).trans ((congrArg (shiftBag s) h).trans (visible_moved s d).symm))

@[simp] lemma slide_base (s : I) : slide s base = base := by
  apply record_inj
  change visible (movedRaw s _) = record base
  rw [visible_moved, record_base]
  simp [visible]

@[simp] lemma slide_one (c : QCircle) : slide 1 c = c := by
  induction c using Quot.inductionOn with
  | h c =>
    change Quot.mk sameConfig (movedRaw 1 c) = Quot.mk sameConfig c
    congr 1
    exact congrArg (Sigma.mk c.1) (Subtype.ext (funext fun i => by
      change move 1 (c.2.val i) = c.2.val i
      simp [move, squeeze]))

def fresh (a : T) : Particle := ((0, 0), a)

def prepend (a : T) {k} (c : Chart k) : Chart (k.1 + 1, k.2) :=
  ⟨Fin.cons (α := fun _ => Particle) (fresh a) (moved 0 c).val, by
    constructor
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · intro h
        have e := congrArg Prod.fst h
        simp [fresh, moved, move, squeeze, (Real.exp_pos _).ne] at e
      · intro h
        have e := congrArg Prod.fst h
        simp [fresh, moved, move, squeeze, (Real.exp_pos _).ne'] at e
      · simp only [Fin.cons_succ]
        exact fun h => congrArg Fin.succ ((moved 0 c).property.1 h)
    · intro i j h
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact c.property.2 i j h⟩

def added (a : T) (c : Presentations) : Presentations :=
  ⟨(c.1.1 + 1, c.1.2), prepend a c.2⟩

lemma visible_added (a : T) (c : Presentations) :
    visible (added a c) = keep (fresh a) + visible (movedRaw 0 c) := by
  change (∑ i : Fin (c.1.1 + 1), keep ((prepend a c.2).val i)) = _
  rw [Fin.sum_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ]
  rfl

def put (a : T) : QCircle → QCircle :=
  Quot.lift (fun c => Quot.mk sameConfig (added a c)) (by
    intro c d h
    apply Quot.sound
    unfold sameConfig
    rw [visible_added, visible_added, visible_moved, visible_moved, show visible c = visible d from h])

@[simp] lemma put_zero (c : QCircle) : put 0 c = slide 0 c := by
  induction c using Quot.inductionOn with
  | h c =>
    apply record_inj
    change visible (added 0 c) = visible (movedRaw 0 c)
    rw [visible_added]
    simp [keep, fresh]

@[simp] lemma mass_put (a : T) (c : QCircle) : mass (put a c) = a + mass c := by
  induction c using Quot.inductionOn with
  | h c =>
    change mass (Quot.mk sameConfig (added a c)) = _
    rw [mass_mk, mass_mk]
    change (∑ i : Fin (c.1.1 + 1), ((prepend a c.2).val i).2) = _
    rw [Fin.sum_univ_succ]
    simp only [prepend, Fin.cons_zero, Fin.cons_succ]
    rfl

/- 商拓扑上的联合连续性。 -/

lemma joint {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (f : Y → QCircle → QCircle)
    (h : ∀ k, Continuous fun z : Chart k × Y => f z.2 (Quot.mk sameConfig ⟨k, z.1⟩)) :
    Continuous fun z : Y × QCircle => f z.1 z.2 := by
  apply (isQuotientMap_quot_mk (r := sameConfig)).continuous_lift_prod_right
  let F : Presentations → C(Y, QCircle) := fun c =>
    ⟨fun y => f y (Quot.mk sameConfig c), (h c.1).comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous F := continuous_sigma fun k =>
    ContinuousMap.continuous_of_continuous_uncurry _ (h k)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hc⟩).comp continuous_swap

lemma move_cont {Z : Type} [TopologicalSpace Z] {u : Z → I} {p : Z → Particle}
    (hu : Continuous u) (hp : Continuous p) : Continuous fun z => move (u z) (p z) := by
  have hs := continuous_subtype_val.comp hu
  exact ((((continuous_const.sub hs).mul hp.fst.fst.rexp).add
    (hs.mul hp.fst.fst)).prodMk hp.fst.snd).prodMk hp.snd

lemma chart_cont {Y : Type} [TopologicalSpace Y] {k : ℕ × ℕ} (i : Fin k.1) :
    Continuous fun z : Chart k × Y => z.1.val i := by
  have hv : Continuous fun c : Chart k => (c.val : Fin k.1 → Particle) := continuous_subtype_val
  exact (continuous_apply i).comp (hv.comp continuous_fst)

lemma slide_cont : Continuous fun z : I × QCircle => slide z.1 z.2 := by
  apply joint slide
  intro k
  apply continuous_quot_mk.comp
  apply (continuous_sigmaMk («σ» := Chart) (i := k)).comp
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous fun z : Chart k × I => move z.2 (z.1.val i)
  exact move_cont continuous_snd (chart_cont i)

lemma put_cont : Continuous fun z : T × QCircle => put z.1 z.2 := by
  apply joint put
  intro k
  apply continuous_quot_mk.comp
  apply (continuous_sigmaMk («σ» := Chart) (i := (k.1 + 1, k.2))).comp
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous fun z : Chart k × T => (prepend z.2 z.1).val i
  cases i using Fin.cases with
  | zero =>
    change Continuous fun z : Chart k × T => fresh z.2
    unfold fresh
    fun_prop
  | succ i =>
    change Continuous fun z : Chart k × T => move 0 (z.1.val i)
    exact move_cont continuous_const (chart_cont i)

def f : C(QCircle, QCircle) :=
  ⟨fun x => put (mass x) x, put_cont.comp (mass_cont.prodMk continuous_id)⟩

@[simp] lemma f_base : f base = base := by change put (mass base) base = _; simp

/- 二重覆盖给出环路上的连续除二。提升不闭合的分支取常值环路。
这个分支是开闭的，因为覆盖的纤维是离散的。 -/

abbrev TL := Path (0 : T) 0

def twice (x : T) := x + x

lemma cover : IsCoveringMap twice := by
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  unfold twice
  simpa only [two_nsmul] using h

def evT : C(I × TL, T) := ⟨fun z => z.2 z.1, continuous_snd.eval continuous_fst⟩

lemma initial (a : TL) : evT (0, a) = twice ((ContinuousMap.const TL (0 : T)) a) := by
  change a 0 = 0 + 0
  simp

def lifted : C(I × TL, T) := cover.liftHomotopy evT (.const TL 0) initial

@[simp] lemma lifted_start (a : TL) : lifted (0, a) = 0 :=
  cover.liftHomotopy_zero evT (.const TL 0) initial a

@[simp] lemma lifted_twice (a : TL) (t : I) : twice (lifted (t, a)) = a t :=
  congrFun (cover.liftHomotopy_lifts evT (.const TL 0) initial) (t, a)

lemma lift_unique (a : TL) (u : I → T) (hu : Continuous u)
    (h0 : u 0 = 0) (h : ∀ t, twice (u t) = a t) :
    ∀ t, lifted (t, a) = u t := by
  have e : (fun t => lifted (t, a)) = u :=
    cover.eq_of_comp_eq (lifted.continuous.comp (continuous_id.prodMk continuous_const)) hu
      (funext fun t => (lifted_twice a t).trans (h t).symm) 0 ((lifted_start a).trans h0.symm)
  exact congrFun e

def finish (a : TL) := lifted (1, a)

lemma finish_cont : Continuous finish :=
  lifted.continuous.comp (continuous_const.prodMk continuous_id)

@[simp] lemma finish_twice (a : TL) : twice (finish a) = 0 :=
  (lifted_twice a 1).trans a.target

lemma finish_joined {a b : TL} (h : Joined a b) : finish a = finish b := by
  obtain ⟨p⟩ := h
  have e := cover.const_of_comp (finish_cont.comp p.continuous)
    (fun t s => (finish_twice (p t)).trans (finish_twice (p s)).symm) 0 1
  simpa using e

open Classical in
def half (a : TL) : TL where
  toFun t := if finish a = 0 then lifted (t, a) else 0
  continuous_toFun := by
    by_cases h : finish a = 0
    · simp only [if_pos h]
      exact lifted.continuous.comp (continuous_id.prodMk continuous_const)
    · simp only [if_neg h]
      exact continuous_const
  source' := by simp
  target' := by change (if finish a = 0 then finish a else 0) = 0; split <;> simp_all

lemma half_cont : Continuous half := by
  classical
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : TL × I => if finish z.1 = 0 then lifted (z.2, z.1) else 0
  let E := twice ⁻¹' ({0} : Set T)
  let : DiscreteTopology E := (cover 0).discreteTopology_fiber
  let e : TL × I → E := fun z => ⟨finish z.1, finish_twice _⟩
  have he : Continuous e := (finish_cont.comp continuous_fst).subtype_mk _
  have hc : IsClopen {z : TL × I | finish z.1 = 0} :=
    (isClopen_discrete {u : E | u.val = 0}).preimage he
  exact Continuous.if (by rw [hc.frontier_eq]; simp)
    (lifted.continuous.comp continuous_swap) continuous_const

lemma half_eq (a b : TL) (h : ∀ t, twice (b t) = a t) : half a = b := by
  have l := lift_unique a b b.continuous b.source h
  have e : finish a = 0 := (l 1).trans b.target
  ext t
  simp [half, e, l]

@[simp] lemma half_refl : half (Path.refl 0) = Path.refl 0 :=
  half_eq _ _ fun t => by simp [twice]

/- 环路拼接自身后提升必闭合，而标准生成元的提升终止于 1/2。 -/

lemma finish_square (a : TL) : finish (a.trans a) = 0 := by
  let u : Path (0 : T) (finish a) :=
    ⟨⟨fun t => lifted (t, a), lifted.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      lifted_start a, rfl⟩
  let v : Path (finish a) 0 :=
    ⟨⟨fun t => finish a + u t, continuous_const.add u.continuous⟩,
      by change finish a + u 0 = _; rw [u.source, add_zero],
      by change finish a + u 1 = _; rw [u.target]; exact finish_twice a⟩
  have hu (t : I) : twice (u t) = a t := lifted_twice a t
  have hv (t : I) : twice (v t) = a t := by
    change twice (finish a + u t) = _
    rw [show twice (finish a + u t) = twice (finish a) + twice (u t) by unfold twice; abel,
      finish_twice, zero_add, hu]
  have l := lift_unique (a.trans a) (u.trans v) (u.trans v).continuous (u.trans v).source
    (fun t => by rw [Path.trans_apply, Path.trans_apply]; split <;> simp [hu, hv])
  exact (l 1).trans (u.trans v).target

def turn : TL where
  toFun t := ((t : ℝ) : T)
  continuous_toFun := (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp continuous_subtype_val
  source' := AddCircle.coe_zero _
  target' := AddCircle.coe_period _

lemma finish_turn : finish turn ≠ 0 := by
  have l := lift_unique turn (fun t => (((t : ℝ) / 2 : ℝ) : T))
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp (continuous_subtype_val.div_const 2))
    (by simp) (fun t => by
      change (((t : ℝ) / 2 : ℝ) : T) + (((t : ℝ) / 2 : ℝ) : T) = ((t : ℝ) : T)
      rw [← AddCircle.coe_add, add_halves])
  intro h
  have e : ((1 / 2 : ℝ) : T) = 0 := (l 1).symm.trans h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp e
  rw [zsmul_eq_mul, mul_one] at hn
  have h₀ : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have h₁ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

lemma not_square (a : TL) : ¬ Joined turn (a.trans a) :=
  fun h => finish_turn ((finish_joined h).trans (finish_square a))

/- 把一个圆周环路与一个配置环路逐点合并。 -/

def proj (a : L) : TL := (a.map mass_cont).cast mass_base.symm mass_base.symm

lemma proj_cont : Continuous proj := by
  apply Path.continuous_uncurry_iff.mp
  exact mass_cont.comp (continuous_eval : Continuous fun z : L × I => z.1 z.2)

@[simp] lemma proj_apply (a : L) (t : I) : proj a t = mass (a t) := rfl

@[simp] lemma proj_refl : proj (Path.refl base) = Path.refl 0 := by
  ext t
  simp

lemma proj_trans (a b : L) : proj (a.trans b) = (proj a).trans (proj b) := by
  unfold proj
  rw [Path.map_trans, Path.cast_trans _ _ _ mass_base.symm]

def combine (u : TL) (a : L) : L where
  toFun t := put (u t) (a t)
  continuous_toFun := put_cont.comp (u.continuous.prodMk a.continuous)
  source' := by simp
  target' := by simp

@[simp] lemma combine_apply (u : TL) (a : L) (t : I) : combine u a t = put (u t) (a t) := rfl

lemma combine_cont : Continuous fun z : TL × L => combine z.1 z.2 := by
  apply Path.continuous_uncurry_iff.mp
  exact put_cont.comp (((continuous_fst.fst).eval continuous_snd).prodMk
    ((continuous_fst.snd).eval continuous_snd))

lemma combine_trans (u v : TL) (a b : L) :
    (combine u a).trans (combine v b) = combine (u.trans v) (a.trans b) := by
  ext t
  simp only [combine_apply, Path.trans_apply]
  split <;> rfl

@[simp] lemma combine_refl : combine (Path.refl 0) (Path.refl base) = Path.refl base := by
  ext t
  simp

def F := omega f f_base

lemma F_eq (a : L) : F a = combine (proj a) a := rfl

lemma half_proj_F (a : L) : half (proj (F a)) = proj a := by
  apply half_eq
  intro t
  simp only [F_eq, proj_apply, combine_apply, mass_put, twice]

def undo (a : L) : L :=
  (combine (half (proj a)).symm (Path.refl base)).trans a

def g : C(L, L) := ⟨undo, by
  exact (combine_cont.comp ((Path.continuous_symm.comp (half_cont.comp proj_cont)).prodMk
    continuous_const)).path_trans continuous_id⟩

@[simp] lemma g_refl : g (Path.refl base) = Path.refl base := by
  change undo (Path.refl base) = _
  simp [undo, Path.refl_trans_refl]

lemma gF_eq (a : L) :
    g (F a) = combine ((proj a).symm.trans (proj a)) ((Path.refl base).trans a) := by
  change undo (F a) = _
  rw [undo, half_proj_F, F_eq, combine_trans]

/- 让回走的环路收缩，并去掉停顿。最后撤销对位置的压缩。 -/

def cancel (s : I) (u : TL) : TL :=
  (Path.Homotopy.reflSymmTrans u).eval (unitInterval.symm s)

lemma cancel_cont : Continuous fun z : I × TL => cancel z.1 z.2 := by
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (I × TL) × I =>
    z.1.2.symm ⟨Path.Homotopy.reflTransSymmAux (unitInterval.symm z.1.1, z.2),
      Path.Homotopy.reflTransSymmAux_mem_I _⟩
  refine (Path.continuous_symm.comp continuous_fst.snd).eval ?_
  exact (Path.Homotopy.continuous_reflTransSymmAux.comp
    ((unitInterval.continuous_symm.comp continuous_fst.fst).prodMk continuous_snd)).subtype_mk _

@[simp] lemma cancel_zero (u : TL) : cancel 0 u = u.symm.trans u := by simp [cancel]

@[simp] lemma cancel_one (u : TL) : cancel 1 u = Path.refl 0 := by simp [cancel]

@[simp] lemma cancel_refl (s : I) : cancel s (Path.refl 0) = Path.refl 0 := by ext t; rfl

@[simp] lemma delayL_refl (s : I) :
    Path.delayReflLeft s (Path.refl base) = Path.refl base := by ext t; rfl

def shiftL (s : I) (a : L) : L where
  toFun t := slide s (a t)
  continuous_toFun := slide_cont.comp (continuous_const.prodMk a.continuous)
  source' := by simp
  target' := by simp

lemma shiftL_cont : Continuous fun z : I × L => shiftL z.1 z.2 := by
  apply Path.continuous_uncurry_iff.mp
  exact slide_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.eval continuous_snd))

lemma combine_zero (a : L) : combine (Path.refl 0) a = shiftL 0 a := by
  ext t
  exact put_zero _

@[simp] lemma shiftL_refl (s : I) : shiftL s (Path.refl base) = Path.refl base := by
  ext t
  exact slide_base s

@[simp] lemma shiftL_one (a : L) : shiftL 1 a = a := by
  ext t
  exact slide_one _

def shifted : C(L, L) :=
  ⟨shiftL 0, shiftL_cont.comp (continuous_const.prodMk continuous_id)⟩

def unshift : shifted.HomotopyRel (ContinuousMap.id L) {Path.refl base} where
  toFun z := shiftL z.1 z.2
  continuous_toFun := shiftL_cont
  map_zero_left _ := rfl
  map_one_left := shiftL_one
  prop' := by
    rintro s _ rfl
    exact (shiftL_refl s).trans (shiftL_refl 0).symm

def simplifyLoops : (g.comp F).HomotopyRel shifted {Path.refl base} where
  toFun z := combine (cancel z.1 (proj z.2)) (Path.delayReflLeft z.1 z.2)
  continuous_toFun := combine_cont.comp ((cancel_cont.comp
    (continuous_fst.prodMk (proj_cont.comp continuous_snd))).prodMk Path.continuous_delayReflLeft)
  map_zero_left a := by rw [cancel_zero, Path.delayReflLeft_zero]; exact (gF_eq a).symm
  map_one_left a := by rw [cancel_one, Path.delayReflLeft_one]; exact combine_zero a
  prop' := by
    rintro s _ rfl
    change combine (cancel s (proj (Path.refl base))) (Path.delayReflLeft s (Path.refl base)) =
      g (F (Path.refl base))
    simp [F_eq]

lemma inverse_loops : (g.comp F).HomotopicRel (ContinuousMap.id L) {Path.refl base} :=
  ⟨simplifyLoops.trans unshift⟩

/- 生成元在 F 下至同伦变成自身拼接两次。 -/

def generator : L := combine turn (Path.refl base)

@[simp] lemma proj_generator : proj generator = turn := by
  ext t
  simp [generator]

lemma F_generator : Joined (F generator) (generator.trans generator) := by
  have p : Joined (combine (turn.trans (Path.refl 0)) ((Path.refl base).trans generator))
      (combine turn generator) := by
    refine ⟨⟨⟨fun s => combine (Path.delayReflRight s turn) (Path.delayReflLeft s generator), ?_⟩,
      ?_, ?_⟩⟩
    · exact combine_cont.comp
        ((Path.continuous_delayReflRight.comp (continuous_id.prodMk continuous_const)).prodMk
          (Path.continuous_delayReflLeft.comp (continuous_id.prodMk continuous_const)))
    · simp [Path.delayReflRight_zero, Path.delayReflLeft_zero]
    · simp [Path.delayReflRight_one, Path.delayReflLeft_one]
  rw [← combine_trans, combine_zero] at p
  rw [F_eq, proj_generator]
  have q : Joined (shiftL 0 generator) generator :=
    ⟨unshift.toHomotopy.evalAt generator⟩
  exact p.symm.trans (q.map ((continuous_const (y := generator)).path_trans continuous_id))

/- 允许 r 不保基点。投影到圆周后减去起点，得到基于 0 的环路。 -/

def normalized (r : C(QCircle, QCircle)) (a : L) : TL where
  toFun t := mass (r (a t)) - mass (r base)
  continuous_toFun := (mass_cont.comp (r.continuous.comp a.continuous)).sub continuous_const
  source' := by simp
  target' := by simp

@[simp] lemma normalized_apply (r : C(QCircle, QCircle)) (a : L) (t : I) :
    normalized r a t = mass (r (a t)) - mass (r base) := rfl

lemma normalized_cont (r : C(QCircle, QCircle)) : Continuous (normalized r) := by
  apply Path.continuous_uncurry_iff.mp
  exact (mass_cont.comp (r.continuous.comp (continuous_eval :
    Continuous fun z : L × I => z.1 z.2))).sub continuous_const

lemma normalized_trans (r : C(QCircle, QCircle)) (a b : L) :
    normalized r (a.trans b) = (normalized r a).trans (normalized r b) := by
  ext t
  simp only [normalized_apply, Path.trans_apply]
  split <;> rfl

lemma no_retraction : ¬ ∃ r : C(QCircle, QCircle), (r.comp f).Homotopic (ContinuousMap.id QCircle) := by
  rintro ⟨r, ⟨H⟩⟩
  have q : Joined (normalized r (F generator)) turn := by
    let a : I → TL := fun s =>
      { toFun := fun t => mass (H (s, generator t)) - mass (H (s, base))
        continuous_toFun := (mass_cont.comp (H.continuous.comp
          (continuous_const.prodMk generator.continuous))).sub continuous_const
        source' := by simp
        target' := by simp }
    refine ⟨⟨⟨a, Path.continuous_uncurry_iff.mp ?_⟩, ?_, ?_⟩⟩
    · exact (mass_cont.comp (H.continuous.comp
        (continuous_fst.prodMk (generator.continuous.comp continuous_snd)))).sub
        (mass_cont.comp (H.continuous.comp (continuous_fst.prodMk continuous_const)))
    · ext t
      change mass (H (0, generator t)) - mass (H (0, base)) =
        mass (r (f (generator t))) - mass (r base)
      simp
    · ext t
      change mass (H (1, generator t)) - mass (H (1, base)) = turn t
      simp [generator]
  have e := q.symm.trans (F_generator.map (normalized_cont r))
  rw [normalized_trans] at e
  exact not_square _ e

lemma no_H : ¬ ∃ h : C(L, L), IsHHomomorphism h ∧ g.Homotopic h := by
  rintro ⟨h, ⟨_, ⟨m⟩⟩, ⟨H⟩⟩
  have p : Joined (g (F generator)) generator :=
    ⟨inverse_loops.some.toHomotopy.evalAt generator⟩
  have q : Joined (g (F generator)) (h (F generator)) := ⟨H.evalAt _⟩
  have r : Joined (h (generator.trans generator)) ((h generator).trans (h generator)) :=
    ⟨m.toHomotopy.evalAt (generator, generator)⟩
  have e := (((p.symm.trans q).trans (F_generator.map h.continuous)).trans r).map proj_cont
  rw [proj_generator, proj_trans] at e
  exact not_square _ e


/- 映射柱把环路上的同伦左逆提升为严格左逆。 -/

namespace Cylinder

abbrev Raw := (I × QCircle) ⊕ QCircle

inductive Glue : Raw → Raw → Prop
  | top (x : QCircle) : Glue (.inl (1, x)) (.inr (f x))

abbrev Y := Quot Glue

def side (s : I) (x : QCircle) : Y := Quot.mk _ (.inl (s, x))

def top : C(QCircle, Y) := ⟨fun x => Quot.mk _ (.inr x), continuous_quot_mk.comp continuous_inr⟩

def j : C(QCircle, Y) := ⟨side 0,
  continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩

abbrev y := j base

lemma glue (x : QCircle) : side 1 x = top (f x) := Quot.sound (Glue.top x)

def down : C(Y, QCircle) where
  toFun := Quot.lift (Sum.elim (fun z => f z.2) id) (by intro a b h; cases h; rfl)
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := Glue)).continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨f.continuous.comp continuous_snd, continuous_id⟩

lemma down_base : down y = base := f_base

def deform (s : I) : Y → Y :=
  Quot.lift (Sum.elim (fun z => side (max s z.1) z.2) top) (by
    intro a b h
    cases h with
    | top x =>
      change side (max s 1) x = top (f x)
      rw [max_eq_right (show s ≤ 1 from s.2.2), glue])

lemma side_cont : Continuous fun z : I × QCircle => side z.1 z.2 :=
  continuous_quot_mk.comp continuous_inl

lemma deform_cont : Continuous fun z : I × Y => deform z.1 z.2 := by
  let H : Raw → C(I, Y) := Sum.elim
    (fun z => ⟨fun s => side (max s z.1) z.2,
      side_cont.comp ((continuous_id.max continuous_const).prodMk continuous_const)⟩)
    (fun x => .const I (top x))
  have hc : Continuous H := by
    apply continuous_sum_dom.mpr
    constructor
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact side_cont.comp ((continuous_snd.max continuous_fst.fst).prodMk continuous_fst.snd)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact top.continuous.comp continuous_fst
  apply (isQuotientMap_quot_mk (r := Glue)).continuous_lift_prod_right
  have eq : (fun z : I × Raw => deform z.1 (Quot.mk Glue z.2)) =
      (fun z : I × Raw => H z.2 z.1) := by
    funext ⟨s, z⟩
    cases z <;> rfl
  rw [eq]
  exact (hc.comp continuous_snd).eval continuous_fst

def up : (ContinuousMap.id Y).Homotopy (top.comp down) where
  toFun z := deform z.1 z.2
  continuous_toFun := deform_cont
  map_zero_left z := by
    induction z using Quot.inductionOn with
    | h z =>
      cases z with
      | inl w =>
        change side (max 0 w.1) w.2 = side w.1 w.2
        rw [max_eq_right (show 0 ≤ w.1 from w.1.2.1)]
      | inr x => rfl
  map_one_left z := by
    induction z using Quot.inductionOn with
    | h z =>
      cases z with
      | inl w =>
        change side (max 1 w.1) w.2 = top (f w.2)
        rw [max_eq_left (show w.1 ≤ 1 from w.1.2.2), glue]
      | inr x => rfl

def equivalence : ContinuousMap.HomotopyEquiv Y QCircle where
  toFun := down
  invFun := top
  left_inv := ⟨up.symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

lemma j_no_retraction : ¬ ∃ r : C(Y, QCircle), (r.comp j).Homotopic (ContinuousMap.id QCircle) := by
  rintro ⟨r, h⟩
  have h' : (top.comp down).Homotopic (ContinuousMap.id Y) := ⟨up.symm⟩
  have q := (ContinuousMap.Homotopic.refl r).comp (h'.comp (ContinuousMap.Homotopic.refl j))
  exact no_retraction ⟨r.comp top, q.trans h⟩

/- 高度严格小于 1 的部分有到柱底的投影。 -/

def height : C(Y, ℝ) where
  toFun := Quot.lift (Sum.elim (fun z => (z.1 : ℝ)) (fun _ => (1 : ℝ)))
    (by intro a b h; cases h; rfl)
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := Glue)).continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_subtype_val.comp continuous_fst, continuous_const⟩

def foot : Y → QCircle :=
  Quot.lift (Sum.elim (fun z => if (z.1 : ℝ) < 1 then z.2 else base) (fun _ => base)) (by
    intro a b h
    cases h with
    | top x =>
      change (if (1 : ℝ) < 1 then x else base) = base
      simp)

@[simp] lemma foot_j (x : QCircle) : foot (j x) = x := by
  change (if (0 : ℝ) < 1 then x else base) = x
  simp

lemma foot_cont : ContinuousOn foot {z | height z < 1} := by
  apply ((isQuotientMap_quot_mk (r := Glue)).continuousOn_isOpen_iff
    (isOpen_lt height.continuous continuous_const)).mpr
  have c : Continuous (Sum.elim (fun z : I × QCircle => z.2) (fun _ : QCircle => base)) :=
    continuous_sum_dom.mpr ⟨continuous_snd, continuous_const⟩
  apply c.continuousOn.congr
  intro z hz
  cases z with
  | inl w =>
    change (w.1 : ℝ) < 1 at hz
    exact if_pos hz
  | inr x => rfl

lemma foot_down {z : Y} (h : height z < 1) : f (foot z) = down z := by
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl w =>
      change (w.1 : ℝ) < 1 at h
      change f (if (w.1 : ℝ) < 1 then w.2 else base) = f w.2
      rw [if_pos h]
    | inr x => exact (lt_irrefl (1 : ℝ) h).elim

abbrev LoopY := Path y y

def lower (a : LoopY) : L := (a.map down.continuous).cast down_base.symm down_base.symm

lemma lower_cont : Continuous lower := by
  apply Path.continuous_uncurry_iff.mp
  exact down.continuous.comp (continuous_eval : Continuous fun z : LoopY × I => z.1 z.2)

def level (a : LoopY) := height.comp a.toContinuousMap

def peak (a : LoopY) := ‖level a‖

lemma peak_cont : Continuous peak := by
  have hc : Continuous level := ContinuousMap.continuous_of_continuous_uncurry _
    (height.continuous.comp (continuous_eval : Continuous fun z : LoopY × I => z.1 z.2))
  exact hc.norm

def small : Set LoopY := {a | peak a ≤ 1 / 2}

lemma low {a : LoopY} (ha : a ∈ small) (t : I) : height (a t) < 1 := by
  have h : peak a ≤ 1 / 2 := ha
  exact lt_of_le_of_lt ((level a).apply_le_norm t) (lt_of_le_of_lt h (by norm_num))

def traceLoop (a : LoopY) (ha : a ∈ small) : L where
  toFun t := foot (a t)
  continuous_toFun := foot_cont.comp_continuous a.continuous (low ha)
  source' := by rw [a.source]; exact foot_j base
  target' := by rw [a.target]; exact foot_j base

def project (a : LoopY) : L :=
  if h : peak a ≤ 1 / 2 then traceLoop a h else Path.refl base

lemma project_apply {a : LoopY} (ha : a ∈ small) (t : I) : project a t = foot (a t) := by
  rw [project, dif_pos (show peak a ≤ 1 / 2 from ha)]
  rfl

lemma project_cont : ContinuousOn project small := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Path.continuous_uncurry_iff.mp
  have e : (fun z : small × I => project z.1.val z.2) = fun z => foot (z.1.val z.2) :=
    funext fun z => project_apply z.1.property z.2
  change Continuous fun z : small × I => project z.1.val z.2
  rw [e]
  exact foot_cont.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)
    (fun z => low z.1.property z.2)

lemma project_spec {a : LoopY} (ha : a ∈ small) : F (project a) = lower a := by
  ext t
  change f (project a t) = down (a t)
  rw [project_apply ha, foot_down (low ha t)]

/- 柱底附近沿原左逆同伦插值，到达半高后便只用柱投影与 g。 -/

def weight (a : LoopY) : I := Set.projIcc 0 1 zero_le_one (1 - 2 * peak a)

lemma weight_cont : Continuous weight :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul peak_cont))

def k : C(LoopY, L) where
  toFun a := if peak a ≤ 1 / 2 then inverse_loops.some (weight a, project a) else g (lower a)
  continuous_toFun := by
    apply continuous_if_le peak_cont continuous_const
    · exact inverse_loops.some.continuous.comp_continuousOn
        (weight_cont.continuousOn.prodMk project_cont)
    · exact (g.continuous.comp lower_cont).continuousOn
    · intro a h
      have w : weight a = 0 := by
        unfold weight
        rw [projIcc_eq_zero]
        linarith
      rw [w, inverse_loops.some.apply_zero, ContinuousMap.comp_apply, project_spec h.le]

lemma strict : Function.LeftInverse k (omega j (show j base = y from rfl)) := by
  intro a
  let b : LoopY := omega j (show j base = y from rfl) a
  have h : peak b = 0 := by
    have hz : level b = 0 := by ext t; rfl
    rw [peak, hz, norm_zero]
  have hs : peak b ≤ 1 / 2 := by rw [h]; norm_num
  have w : weight b = 1 := by
    unfold weight
    rw [projIcc_eq_one, h]
    norm_num
  change (if peak b ≤ 1 / 2 then inverse_loops.some (weight b, project b) else g (lower b)) = a
  rw [if_pos hs, w, inverse_loops.some.apply_one, ContinuousMap.id_apply]
  ext t
  rw [project_apply (a := b) hs]
  exact foot_j _

lemma based : k (Path.refl y) = Path.refl base := strict (Path.refl base)

lemma example_strict : StrictCounterexample f :=
  ⟨Y, inferInstance, y, equivalence, j, rfl, k, down_base, rfl, based, strict, j_no_retraction⟩

end Cylinder
end
end OMA.S_mo_141151_c2

open OMA.S_mo_141151_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_141151_c2.main :=
  ⟨inferInstance, f, f_base, g, g_refl, inverse_loops, no_retraction, no_H,
    Cylinder.example_strict⟩
