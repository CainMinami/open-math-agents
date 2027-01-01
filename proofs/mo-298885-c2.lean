import OMAStatements.S_mo_298885_c2

open OMA.S_mo_298885_c2
namespace MO298885
noncomputable section
variable {K : Type} [Field K] {A : DG.{1,0} K} {X Y Z : A.O}

lemma inverseComposite {x : A.H X Y} {y : A.H Y X} {u : A.H Y Z} {v : A.H Z Y}
    (gx : A.deg 0 x) (hx : A.d x = 0) (hy : A.d y = 0) (gy : A.deg 0 y)
    (h : ExactD A 0 (A.c y x - A.e X)) (k : ExactD A 0 (A.c v u - A.e Y)) :
    ExactD A 0 (A.c (A.c y v) (A.c u x) - A.e X) := by
  obtain ⟨a, ha, da⟩ := h
  obtain ⟨b, hb, db⟩ := k
  refine ⟨A.c y (A.c b x) + a, A.addD (A.compD gy (A.compD hb gx)) ha, ?_⟩
  · rw [map_add, A.leib _ gy, A.leib _ hb, hy, hx, da, db]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero,
      zpow_zero, one_smul, map_sub, LinearMap.sub_apply, A.left, A.assoc]
    abel

lemma isoSymm (h : IsoD A X Y) : IsoD A Y X := by
  obtain ⟨a, ha, da, b, hb, db, h, k⟩ := h
  exact ⟨b, hb, db, a, ha, da, k, h⟩

lemma isoTrans (h : IsoD A X Y) (k : IsoD A Y Z) : IsoD A X Z := by
  obtain ⟨a, ha, da, b, hb, db, ab, ba⟩ := h
  obtain ⟨u, hu, du, v, hv, dv, uv, vu⟩ := k
  refine ⟨A.c u a, A.compD hu ha, ?_, A.c b v, A.compD hb hv, ?_,
    inverseComposite ha da db hb ab uv, inverseComposite hv dv du hu vu ba⟩
  · rw [A.leib _ hu, du, da]
    simp
  · rw [A.leib _ hb, db, dv]
    simp

universe u
lemma mapEq {B D : DG.{u,0} K} (F : FunDG B D) {U V : B.O} {n : ℤ}
    {a b : B.H U V} (ha : B.deg n a) (hb : B.deg n b) (h : a = b) :
    F.map a ha = F.map b hb := by
  subst b
  rfl

variable {D : DG.{1,0} K}

lemma subGrade {n : ℤ} {a b : A.H X Y} (ha : A.deg n a) (hb : A.deg n b) :
    A.deg n (a-b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using A.addD ha (A.smulD (-1 : K) hb)

lemma mapSub (F : FunDG A D) {n : ℤ} {a b : A.H X Y}
    (ha : A.deg n a) (hb : A.deg n b) :
    F.map (a-b) (subGrade ha hb) = F.map a ha - F.map b hb := by
  refine (mapEq F _ (A.addD ha (A.smulD (-1 : K) hb)) ?_).trans ?_
  · rw [neg_one_smul, sub_eq_add_neg]
  · rw [F.add a _ ha (A.smulD (-1 : K) hb), F.smul _ b hb, neg_one_smul, sub_eq_add_neg]

lemma mapClosed (F : FunDG A D) {n : ℤ} {a : A.H X Y}
    (ha : A.deg n a) (da : A.d a = 0) : D.d (F.map a ha) = 0 := by
  refine (F.diff a ha).symm.trans ?_
  refine (mapEq F _ (A.smulD (0 : K) (A.diffD ha)) ?_).trans ?_
  · rw [zero_smul, da]
  · rw [F.smul _ _ (A.diffD ha), zero_smul]

lemma mapInverse (F : FunDG A D) {a : A.H X Y} {b : A.H Y X}
    (ha : A.deg 0 a) (hb : A.deg 0 b) (h : ExactD A 0 (A.c b a - A.e X)) :
    ExactD D 0 (D.c (F.map b hb) (F.map a ha) - D.e (F.obj X)) := by
  obtain ⟨s, hs, ds⟩ := h
  refine ⟨F.map s hs, F.grade s hs, (F.diff s hs).symm.trans ?_⟩
  refine (mapEq F _ (subGrade (A.compD hb ha) (A.unitD X)) ds).trans ?_
  rw [mapSub F (A.compD hb ha) (A.unitD X), F.comp b a hb ha, F.unit X]

/-- 两个闭元分别改变一个边界后，H⁰ 中的逆元等式仍成立。
前两项给出原同伦所需的修正。 -/
lemma replaceInverse {a p : A.H X Y} {b q : A.H Y X}
    (hp : A.deg 0 p) (dp : A.d p = 0) (hb : A.deg 0 b) (db : A.d b = 0)
    (pa : ExactD A 0 (p-a)) (qb : ExactD A 0 (q-b))
    (h : ExactD A 0 (A.c b a - A.e X)) : ExactD A 0 (A.c q p - A.e X) := by
  obtain ⟨s, hs, ds⟩ := pa
  obtain ⟨t, ht, dt⟩ := qb
  obtain ⟨k, hk, dk⟩ := h
  refine ⟨A.c t p + A.c b s + k, A.addD (A.addD (A.compD ht hp) (A.compD hb hs)) hk, ?_⟩
  rw [map_add, map_add, A.leib _ ht, A.leib _ hb, dp, db, ds, dt, dk]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero, zpow_zero,
    one_smul, map_sub, LinearMap.sub_apply]
  abel

lemma reflectInverse (F : FunDG A D) (h : Quasi F) {p : A.H X Y} {q : A.H Y X}
    (hp : A.deg 0 p) (dp : A.d p = 0) (hq : A.deg 0 q) (dq : A.d q = 0)
    (k : ExactD D 0 (D.c (F.map q hq) (F.map p hp) - D.e (F.obj X))) :
    ExactD A 0 (A.c q p - A.e X) := by
  refine (h.1 X X 0).1 _ (subGrade (A.compD hq hp) (A.unitD X)) ?_ ?_
  · rw [map_sub, A.leib _ hq, dq, dp, A.de]
    simp
  · rw [mapSub F (A.compD hq hp) (A.unitD X), F.comp q p hq hp, F.unit X]
    exact k

lemma onClasses (F : FunDG A D) (h : Quasi F) (U V : A.O) :
    IsoD D (F.obj U) (F.obj V) ↔ IsoD A U V := by
  constructor
  · rintro ⟨a, ha, da, b, hb, db, ab, ba⟩
    obtain ⟨p, hp, dp, pa⟩ := (h.1 U V 0).2 a ha da
    obtain ⟨q, hq, dq, qb⟩ := (h.1 V U 0).2 b hb db
    exact ⟨p, hp, dp, q, hq, dq,
      reflectInverse F h hp dp hq dq
        (replaceInverse (F.grade p hp) (mapClosed F hp dp) hb db pa qb ab),
      reflectInverse F h hq dq hp dp
        (replaceInverse (F.grade q hq) (mapClosed F hq dq) ha da qb pa ba)⟩
  · rintro ⟨a, ha, da, b, hb, db, ab, ba⟩
    exact ⟨F.map a ha, F.grade a ha, mapClosed F ha da,
      F.map b hb, F.grade b hb, mapClosed F hb db, mapInverse F ha hb ab, mapInverse F hb ha ba⟩

def SingleClass (B : DG.{1,0} K) := ∀ X Y, IsoD B X Y

lemma invariant {B D : DG.{1,0} K} (h : QuasiEquivalent B D) :
    SingleClass B ↔ SingleClass D := by
  induction h with
  | rel B D h =>
    obtain ⟨F, q⟩ := h
    have classes := onClasses F q
    have onto := q.2
    constructor
    · intro h X Y
      obtain ⟨x, hx⟩ := onto X
      obtain ⟨y, hy⟩ := onto Y
      exact isoTrans (isoSymm hx) (isoTrans ((classes x y).mpr (h x y)) hy)
    · intro h X Y
      exact (classes X Y).mp (h _ _)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

/- 两个单对象范畴的微分均为零。wide 为 false 时取集中在零次的 K。
为 true 时各次各有一份 K，合成由系数相乘给出，即 |z| = -1 的 Laurent 代数 K[z,z⁻¹]。 -/
def point (K : Type) [Field K] (wide : Bool) : DG.{0,0} K where
  O := Unit
  H _ _ := ModuleCat.of K K
  deg := fun n a => wide = true ∨ n = 0 ∨ a = (0 : K)
  e _ := (1 : K)
  d := 0
  c := LinearMap.mul K K
  zeroD := Or.inr (Or.inr rfl)
  addD := by
    intro _ _ n a b ha hb
    rcases ha with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    rcases hb with k|k|k
    · exact .inl k
    · exact .inr (.inl k)
    exact .inr (.inr (by rw [h, k]; exact zero_add (0 : K)))
  smulD := by
    intro _ _ n r a ha
    rcases ha with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr (by rw [h]; exact smul_zero r (M := K)))
  unitD _ := .inr (.inl rfl)
  diffD := by intros; exact .inr (.inr rfl)
  compD := by
    intro _ _ _ n m a b ha hb
    rcases ha with h|h|h
    · exact .inl h
    · rcases hb with k|k|k
      · exact .inl k
      · exact .inr (.inl (by rw [h,k]; rfl))
      · exact .inr (.inr (by rw [k]; exact mul_zero (a : K)))
    · exact .inr (.inr (by rw [h]; exact zero_mul (b : K)))
  dd _ := rfl
  de _ := rfl
  left a := one_mul (a : K)
  right a := mul_one (a : K)
  assoc a b t := mul_assoc (a : K) b t
  leib := by
    intro _ _ _ n a b _
    change (0 : K) = 0 * (b : K) + (-1 : K)^n • ((a : K) * 0)
    simp

def arrow (K : Type) [Field K] : Arrow (point K false) where
  X := ()
  Y := ()
  f := (1 : K)
  hf := .inr (.inl rfl)
  closed := rfl

def inclusion (K : Type) [Field K] : FunDG (point K false) (point K true) where
  obj _ := ()
  map a _ := a
  grade _ _ := .inl rfl
  add _ _ _ _ := rfl
  smul _ _ _ := rfl
  unit _ := rfl
  diff _ _ := rfl
  comp _ _ _ _ := rfl

def model (r : K) : Model (arrow K) where
  A := point K true
  F := inclusion K
  g := (1 : K)
  r := r
  s := r
  t := (0 : K)
  hg := .inl rfl
  hr := .inl rfl
  hs := .inl rfl
  ht := .inl rfl
  dg := rfl
  dr := by change (0 : K) = 1 * 1 - 1; simp
  ds := by change (0 : K) = 1 * 1 - 1; simp
  dt := by change (0 : K) = 1 * r - r * 1; simp

/-- 每个模型通过对表达式求值得到真正的严格 DG 函子。 -/
def evaluate {B : DG.{0,0} K} {f : Arrow B} (M : Model f) : FunDG (LH f) M.A where
  obj := M.F.obj
  map a _ := a M
  grade _ h := h.2 M
  add _ _ _ _ := rfl
  smul _ _ _ := rfl
  unit _ := rfl
  diff _ _ := rfl
  comp _ _ _ _ := rfl

abbrev source (K : Type) [Field K] :=
  DGFun (point K false) (point K true) (Inverts (arrow K) (point K true))

abbrev localized (K : Type) [Field K] :=
  DGFun (LH (arrow K)) (point K true) (fun _ => True)

/-- 由线性和保单位推出每个分次上的映射，包括非零次数上的零空间。 -/
lemma forced (F : FunDG (point K false) (point K true))
    {X Y : (point K false).O} {n : ℤ} (a : (point K false).H X Y)
    (ha : (point K false).deg n a) : (F.map a ha : K) = a := by
  cases X
  cases Y
  have hcases : false = true ∨ n = 0 ∨ (a : K) = 0 := ha
  rcases hcases with h | h | h
  · contradiction
  · subst n
    let r : K := a
    have hu := (point K false).unitD ()
    refine (mapEq F ha ((point K false).smulD r hu) (mul_one r).symm).trans ?_
    refine (F.smul r _ hu).trans ?_
    exact (congrArg (fun t : K => r * t) (F.unit ())).trans (mul_one r)
  · subst a
    refine (mapEq F ha ((point K false).smulD (0 : K) ha) (zero_mul (0 : K)).symm).trans ?_
    exact (F.smul (0 : K) _ ha).trans (zero_mul (show K from F.map _ ha))

lemma uniqueFunctor (F : FunDG (point K false) (point K true)) : F = inclusion K := by
  have ho : F.obj = (inclusion K).obj := funext fun X => @Subsingleton.elim Unit _ (F.obj X) ()
  have hm := @forced K _ F
  cases F with
  | mk obj map grade add smul unit diff comp =>
    change obj = _ at ho
    subst obj
    have hmap : @map = @FunDG.map _ _ _ _ (inclusion K) := by
      funext X Y n a ha
      exact hm a ha
    subst map
    rfl

lemma trivialSource (K : Type) [Field K] : SingleClass (source K) := by
  intro F G
  have eq : F = G := by
    apply ULift.ext
    apply Subtype.ext
    exact (uniqueFunctor F.down.val).trans (uniqueFunctor G.down.val).symm
  subst G
  let D := source K
  have h : ExactD D 0 (D.c (D.e F) (D.e F) - D.e F) := by
    refine ⟨0, D.zeroD, ?_⟩
    rw [map_zero, D.left, sub_self]
  exact ⟨D.e F, D.unitD _, D.de _, D.e F, D.unitD _, D.de _, h, h⟩

def test (r : K) : (localized K).O :=
  ULift.up ⟨evaluate (model r), trivial⟩

lemma separated (K : Type) [Field K] : ¬ IsoD (localized K) (test (0 : K)) (test 1) := by
  rintro ⟨a, ha, _, b, _, _, ⟨s, _, hs⟩, _⟩
  let r : (LH (arrow K)).H () () := fun M => M.r
  have hr : (LH (arrow K)).deg (-1) r := ⟨.rx, fun M => M.hr⟩
  have e := ha.2 r hr
  let x : K := a ()
  let y : K := b ()
  change x * 0 = (-1 : K)^((0 : ℤ)*(-1)) • (1 * x) at e
  have h0 : x = 0 := by simpa using e.symm
  have h1 := congrFun hs ()
  change (0 : K) = y * x - 1 at h1
  simp [h0] at h1

end
end MO298885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298885_c2.main) := by
  intro h
  have q := h ℚ (MO298885.point ℚ false) (MO298885.arrow ℚ) (MO298885.point ℚ true)
  exact MO298885.separated ℚ ((MO298885.invariant q).mp (MO298885.trivialSource ℚ) _ _)
