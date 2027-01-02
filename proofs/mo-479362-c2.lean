import OMAStatements.S_mo_479362_c2

/-!
# 从三个方形看 Toda 恒等式

记四个相邻复合的零伦为 A、B、C、D。两个不重叠的复合可以同时收缩，
因而恰有三块自然的参数方形，分别来自 (A,C)、(B,D)、(A,D)。
在每块方形里，两条坐标轴给出两条从同一起点出发的零伦，另两条边恒为基点。
沿另两条边取点 (i,j)，再让 s 走过 (min s i, min s j)，便把一条坐标轴
连续移到另一条，两个端点始终不动。这就是 bend。

把三个内括号记作 L、M、N，省略为了对齐定义域所作的复合。
前两块方形给出路径 p 从 L 到反向的 M，以及 q 从反向的 M 到 N。
设 l 和 n 分别为 D 收缩 L、A 收缩 N 所给的路径。核心等式是
  p · q · n ≃ l。
boundary 先用一块方形交换两条独立变化的路径，再用 slideB 和 slideA
把两种收缩移到公共的 (A,D) 方形。shrink 在那里比较这两种收缩。

最后，任选 M 两侧的零伦 P、Q，用 p、q 把它们转为 L、N 的零伦。
在外层第一项与第三项的拼接中，上式使 p、q、l、n 逐对抵消，只剩下
第二项的内圈反向。exchange 与 reflectCancel 是双环路上的交换和逆元公式。
所有方形都显式检查四条边，所用同伦均对原来的空间变量联合连续。
-/

noncomputable section
open scoped unitInterval
open unitInterval
namespace OMA.S_mo_479362_c2

variable {W X Y Z : Sp} {f g h k : Map X Y}

lemma te {p q : Track f g} (H : ∀ x t, p.p x t = q.p x t) : p = q := by
  cases p; cases q
  congr
  exact funext fun x => Path.ext (funext (H x))

lemma me {f g : Map X Y} (H : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext H

abbrev Cl (f g : Map X Y) := Quot (@deform X Y f g)

lemma joinR (p q : Track f g) (r : Track g h) (e : deform p q) :
    cls (cat p r) = cls (cat q r) := by
  obtain ⟨H, rfl, rfl, hc⟩ := e
  apply Quot.sound
  refine ⟨fun t => cat (H t) r, rfl, rfl, ?_⟩
  exact Path.trans_continuous_family (fun z : I × X => (H z.1).p z.2) hc
    (fun z => r.p z.2) (r.cont.comp (continuous_fst.snd.prodMk continuous_snd))

lemma joinL (p : Track f g) (q r : Track g h) (e : deform q r) :
    cls (cat p q) = cls (cat p r) := by
  obtain ⟨H, rfl, rfl, hc⟩ := e
  apply Quot.sound
  refine ⟨fun t => cat p (H t), rfl, rfl, ?_⟩
  exact Path.trans_continuous_family (fun z : I × X => p.p z.2)
    (p.cont.comp (continuous_fst.snd.prodMk continuous_snd))
    (fun z => (H z.1).p z.2) hc

def mulC (u : Cl f g) (v : Cl g h) : Cl f h :=
  Quot.lift (fun p => Quot.lift (fun q => cls (cat p q)) (joinL p) v)
    (by intro p q e; induction v using Quot.ind with | _ r => exact joinR p q r e) u

lemma cm (p : Track f g) (q : Track g h) : cls (cat p q) = mulC (cls p) (cls q) := rfl

/- 将参数空间内的路径同伦拉回。空间变量 x 始终保留在连续性条件里。 -/
local instance : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

lemma via {S : Type} [TopologicalSpace S] [SimplyConnectedSpace S] {i j : S}
    (F : S → X → Y) (hc : Continuous (fun z : S × X => F z.1 z.2))
    (hb : ∀ s, F s X.pt = Y.pt) (l r : Path i j)
    (p q : Track f g) (hl : ∀ x t, p.p x t = F (l t) x)
    (hr : ∀ x t, q.p x t = F (r t) x) : cls p = cls q := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic l r
  let K : I → Track f g := fun a => {
    p := fun x => {
      toFun := fun t => F (H (a,t)) x
      continuous_toFun := hc.comp ((H.continuous.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)
      source' := by rw [H.source, ← l.source, ← hl, Path.source]
      target' := by rw [H.target, ← l.target, ← hl, Path.target] }
    cont := hc.comp ((H.continuous.comp
      (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)
    pt := fun _ => hb _ }
  apply Quot.sound
  refine ⟨K, te ?_, te ?_, hc.comp ((H.continuous.comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)⟩
  · intro x t
    change F (H (0,t)) x = _
    rw [hl]; simp
  · intro x t
    change F (H (1,t)) x = _
    rw [hr]; simp

lemma timing (p : Track f g) (q : Track f g) (l : Path (0 : I) 1)
    (hl : ∀ x t, q.p x t = p.p x (l t)) : cls q = cls p :=
  via (fun t x => p.p x t) (p.cont.comp continuous_swap) p.pt l Path.id q p hl
    (fun _ _ => rfl)

open Path.Homotopy in
lemma assocC (p : Cl f g) (q : Cl g h) (r : Cl h k) :
    mulC (mulC p q) r = mulC p (mulC q r) := by
  induction p using Quot.ind with | _ p =>
  induction q using Quot.ind with | _ q =>
  induction r using Quot.ind with | _ r =>
  apply timing (cat p (cat q r)) (cat (cat p q) r)
    ⟨⟨fun t => ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩, by fun_prop⟩,
      Subtype.ext transAssocReparamAux_zero, Subtype.ext transAssocReparamAux_one⟩
  intro x t
  exact congrArg (fun v : Path (f x) (k x) => v t)
    (trans_assoc_reparam (p.p x) (q.p x) (r.p x))

lemma idR (p : Cl f g) : mulC p (cls (idle g)) = p := by
  induction p using Quot.ind with | _ p =>
  apply timing p (cat p (idle g)) (Path.id.trans (Path.refl 1))
  intro x t
  change ((p.p x).trans (Path.refl _)) t = _
  rw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact (p.p x).target.symm

lemma idL (p : Cl f g) : mulC (cls (idle f)) p = p := by
  induction p using Quot.ind with | _ p =>
  apply timing p (cat (idle f) p) ((Path.refl 0).trans Path.id)
  intro x t
  change ((Path.refl _).trans (p.p x)) t = _
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact (p.p x).source.symm
  · rfl

lemma cancel (p : Track f g) : mulC (cls p) (cls (rev p)) = cls (idle f) := by
  apply via (fun t x => p.p x t) (p.cont.comp continuous_swap) p.pt
    (Path.id.trans Path.id.symm) (Path.refl 0) (cat p (rev p)) (idle f)
  · intro x t
    change ((p.p x).trans (p.p x).symm) t = _
    rw [Path.trans_apply, Path.trans_apply]
    split <;> rfl
  · exact fun x _ => (p.p x).source.symm

lemma rr (p : Track f g) : rev (rev p) = p :=
  te fun x t => congrArg (fun v : Path (f x) (g x) => v t) (p.p x).symm_symm

lemma cancel' (p : Track f g) : mulC (cls (rev p)) (cls p) = cls (idle g) := by
  simpa only [rr] using cancel (rev p)

lemma rc (p : Track f g) (q : Track g h) : rev (cat p q) = cat (rev q) (rev p) :=
  te fun x t => congrArg (fun v : Path (h x) (f x) => v t) ((p.p x).trans_symm (q.p x))

/-- 方形的两条折线相对端点同伦。 -/
lemma square (p : Track f g) (q : Track g k) (r : Track f h) (s : Track h k)
    (F : I → I → X → Y)
    (hc : Continuous (fun z : (I × I) × X => F z.1.1 z.1.2 z.2))
    (hb : ∀ u v, F u v X.pt = Y.pt)
    (hp : ∀ x t, F t 0 x = p.p x t) (hq : ∀ x t, F 1 t x = q.p x t)
    (hr : ∀ x t, F 0 t x = r.p x t) (hs : ∀ x t, F t 1 x = s.p x t) :
    mulC (cls p) (cls q) = mulC (cls r) (cls s) := by
  apply via (fun z : I × I => F z.1 z.2) hc (fun _ => hb _ _)
    ((Path.id.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.id))
    (((Path.refl 0).prod Path.id).trans (Path.id.prod (Path.refl 1))) (cat p q) (cat r s)
  · intro x t
    change ((p.p x).trans (q.p x)) t = _
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact (hp x _).symm
    · exact (hq x _).symm
  · intro x t
    change ((r.p x).trans (s.p x)) t = _
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact (hr x _).symm
    · exact (hs x _).symm

def edge (f g : Map X Y) (F : I → X → Y)
    (hc : Continuous (fun z : I × X => F z.1 z.2))
    (hb : ∀ s, F s X.pt = Y.pt)
    (h₀ : ∀ x, F 0 x = f x) (h₁ : ∀ x, F 1 x = g x) : Track f g where
  p x := ⟨⟨fun s => F s x, hc.comp (continuous_id.prodMk continuous_const)⟩, h₀ x, h₁ x⟩
  cont := hc.comp continuous_swap
  pt := hb

abbrev DLoop (X Y : Sp) := Track (0 : Map X (loops Y)) 0

def flip (Y : Sp) : Map (loops Y) (loops Y) :=
  ⟨Path.symm, Path.continuous_symm, rfl⟩

def reflect {u : Map X (loops Y)} (P : Null u) := post (flip Y) P

def inner (p : DLoop X Y) {i : I} (l : Path (0 : I) i)
    (hl : i = 0 ∨ i = 1) : DLoop X Y :=
  edge 0 0 (fun s x =>
    (⟨⟨fun t => p.p x s (l t), (p.p x s : Path Y.pt Y.pt).continuous.comp l.continuous⟩,
    by change p.p x s (l 0) = _; rw [l.source]; exact (p.p x s : Path Y.pt Y.pt).source,
    by
      change p.p x s (l 1) = _
      rw [l.target]
      rcases hl with j | j
      · rw [j]; exact (p.p x s : Path Y.pt Y.pt).source
      · rw [j]; exact (p.p x s : Path Y.pt Y.pt).target⟩ : Path Y.pt Y.pt))
    (Path.continuous_uncurry_iff.mp ((Path.continuous_uncurry_iff.mpr p.cont).comp
      ((continuous_fst.snd.prodMk continuous_fst.fst).prodMk (l.continuous.comp continuous_snd))))
    (fun s => Path.ext (funext fun t => by change p.p X.pt s (l t) = _; rw [p.pt]; rfl))
    (fun x => Path.ext (funext fun t => by change p.p x 0 (l t) = _; rw [Path.source]; rfl))
    (fun x => Path.ext (funext fun t => by change p.p x 1 (l t) = _; rw [Path.target]; rfl))

lemma innerEq (p : DLoop X Y) {i : I} (l r : Path (0 : I) i)
    (hl : i = 0 ∨ i = 1) : cls (inner p l hl) = cls (inner p r hl) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic l r
  apply Quot.sound
  refine ⟨fun u => inner p (H.eval u) hl, by simp, by simp, ?_⟩
  apply Path.continuous_uncurry_iff.mp
  exact (Path.continuous_uncurry_iff.mpr p.cont).comp
    ((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk
      (H.continuous.comp (continuous_fst.fst.fst.prodMk continuous_snd)))

def padR (p : DLoop X Y) := inner p (Path.id.trans (Path.refl 1)) (.inr rfl)
def padL (p : DLoop X Y) := inner p ((Path.refl 0).trans Path.id) (.inr rfl)
def diag (p : DLoop X Y) := inner p (Path.id.trans Path.id.symm) (.inl rfl)

lemma padRc (p : DLoop X Y) : cls (padR p) = cls p :=
  innerEq p _ Path.id (.inr rfl)
lemma padLc (p : DLoop X Y) : cls (padL p) = cls p :=
  innerEq p _ Path.id (.inr rfl)
lemma diagc (p : DLoop X Y) : cls (diag p) = cls (idle 0) := by
  unfold diag
  rw [innerEq p _ (Path.refl 0)]
  congr 1
  apply te
  intro x t
  exact Path.ext (funext fun _ => (p.p x t : Path Y.pt Y.pt).source)

lemma padRe (p : DLoop X Y) (x : X) (t : I) :
    (p.p x t : Path Y.pt Y.pt).trans (Path.refl Y.pt) = (padR p).p x t := by
  apply Path.ext
  funext s
  change _ = p.p x t ((Path.id.trans (Path.refl 1)) s)
  rw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact (p.p x t : Path Y.pt Y.pt).target.symm

lemma padLe (p : DLoop X Y) (x : X) (t : I) :
    (Path.refl Y.pt).trans (p.p x t) = (padL p).p x t := by
  apply Path.ext
  funext s
  change _ = p.p x t (((Path.refl 0).trans Path.id) s)
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact (p.p x t : Path Y.pt Y.pt).source.symm
  · rfl

lemma exchange (p q : DLoop X Y) : mulC (cls p) (cls q) = mulC (cls q) (cls p) := by
  rw [← padRc p, ← padLc q]
  apply square (padR p) (padL q) (padL q) (padR p)
    (fun u v x => (p.p x u : Path Y.pt Y.pt).trans (q.p x v))
  · exact (p.cont.comp (continuous_snd.prodMk continuous_fst.fst)).path_trans
      (q.cont.comp (continuous_snd.prodMk continuous_fst.snd))
  · intro u v
    rw [p.pt, q.pt]; exact Path.refl_trans_refl
  · intro x t; rw [Path.source]; exact padRe p x t
  · intro x t; rw [Path.target]; exact padLe q x t
  · intro x t; rw [Path.source]; exact padLe q x t
  · intro x t; rw [Path.target]; exact padRe p x t

def mirror (p : DLoop X Y) : DLoop X Y := reflect p

lemma reflectCancel (p : DLoop X Y) :
    mulC (cls (mirror p)) (cls p) = cls (idle 0) := by
  rw [exchange (mirror p) p, ← padRc p, ← padLc (mirror p),
    ← diagc p, ← idR (cls (diag p))]
  apply square (padR p) (padL (mirror p)) (diag p) (idle 0)
    (fun u v x => (p.p x (max u v) : Path Y.pt Y.pt).trans (p.p x v : Path Y.pt Y.pt).symm)
  · exact (p.cont.comp (continuous_snd.prodMk (continuous_fst.fst.max
      continuous_fst.snd))).path_trans (Path.continuous_symm.comp
        (p.cont.comp (continuous_snd.prodMk continuous_fst.snd)))
  · intro u v
    rw [p.pt, p.pt]; exact Path.refl_trans_refl
  · intro x t; rw [max_eq_left (show (0 : I) ≤ t from t.2.1), Path.source]; exact padRe p x t
  · intro x t; rw [max_eq_left (show t ≤ (1 : I) from t.2.2), Path.target]; exact padLe (mirror p) x t
  · intro x t
    rw [max_eq_right (show (0 : I) ≤ t from t.2.1)]
    apply Path.ext
    funext s
    change _ = p.p x t ((Path.id.trans Path.id.symm) s)
    rw [Path.trans_apply, Path.trans_apply]
    split <;> rfl
  · intro x t
    rw [max_eq_right (show t ≤ (1 : I) from t.2.2), Path.target]
    exact Path.refl_trans_refl

/- 两条共起点的辐线。sp 仅描述求值，realize 同时证明联合连续性。 -/
def sp {T : Type} (a b : I → T) (t : I) : T :=
  if h : (t : ℝ) ≤ 1 / 2 then a (σ ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩)
  else b ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

lemma sp_congr {T : Type} {a b a' b' : I → T} (l : ∀ s, a s = a' s)
    (r : ∀ s, b s = b' s) : sp a b = sp a' b' := by rw [funext l, funext r]

lemma sp_const {T : Type} (y : T) (t : I) :
    sp (fun _ => y) (fun _ => y) t = y := by unfold sp; split <;> rfl

lemma sp_map {T U : Type} (f : T → U) (a b : I → T) (t : I) :
    f (sp a b t) = sp (fun s => f (a s)) (fun s => f (b s)) t := by
  unfold sp; split <;> rfl

lemma sep_eval (P Q : Null f) (x : X) (t : I) :
    sep P Q x t = sp (P.p x) (Q.p x) t := by
  change ((P.p x).symm.trans (Q.p x)) t = _
  rw [Path.trans_apply]; rfl

lemma sep_flip (P Q : Null f) (x : X) :
    (sep P Q x : Path Y.pt Y.pt).symm = sep Q P x := by
  change ((P.p x).symm.trans (Q.p x)).symm = _
  rw [Path.trans_symm, Path.symm_symm]
  rfl

lemma realize {S : Type} [TopologicalSpace S] (Y : Sp) (a b : S → I → Y)
    (ha : Continuous (fun z : S × I => a z.1 z.2))
    (hb : Continuous (fun z : S × I => b z.1 z.2))
    (ab : ∀ z, a z 0 = b z 0)
    (ea : ∀ z, a z 1 = Y.pt) (eb : ∀ z, b z 1 = Y.pt) :
    ∃ F : S → Path Y.pt Y.pt, Continuous F ∧ ∀ z t, F z t = sp (a z) (b z) t := by
  let l : ∀ z, Path (a z 0) Y.pt := fun z =>
    ⟨⟨a z, ha.comp (continuous_const.prodMk continuous_id)⟩, rfl, ea z⟩
  let r : ∀ z, Path (a z 0) Y.pt := fun z =>
    ⟨⟨b z, hb.comp (continuous_const.prodMk continuous_id)⟩, (ab z).symm, eb z⟩
  refine ⟨fun z => (l z).symm.trans (r z), Path.continuous_uncurry_iff.mp
    (Path.trans_continuous_family _ (Path.symm_continuous_family l ha) r hb), ?_⟩
  intro z t
  rw [Path.trans_apply]; rfl

lemma traceEdge (f g : Map X (loops Y)) (a b : I → X → I → Y)
    (ha : Continuous (fun z : (I × X) × I => a z.1.1 z.1.2 z.2))
    (hb : Continuous (fun z : (I × X) × I => b z.1.1 z.1.2 z.2))
    (ab : ∀ u x, a u x 0 = b u x 0)
    (ea : ∀ u x, a u x 1 = Y.pt) (eb : ∀ u x, b u x 1 = Y.pt)
    (ba : ∀ u s, a u X.pt s = Y.pt) (bb : ∀ u s, b u X.pt s = Y.pt)
    (hf : ∀ x t, sp (a 0 x) (b 0 x) t = f x t)
    (hg : ∀ x t, sp (a 1 x) (b 1 x) t = g x t) :
    ∃ p : Track f g, ∀ u x t, p.p x u t = sp (a u x) (b u x) t := by
  obtain ⟨F,c,e⟩ := realize Y (fun z : I × X => a z.1 z.2) (fun z => b z.1 z.2)
    ha hb (fun _ => ab _ _) (fun _ => ea _ _) (fun _ => eb _ _)
  refine ⟨edge f g (fun u x => F (u,x)) c ?_
    (fun x => Path.ext (funext fun t => (e (0,x) t).trans (hf x t)))
    (fun x => Path.ext (funext fun t => (e (1,x) t).trans (hg x t))), fun u x => e (u,x)⟩
  intro u
  apply Path.ext
  funext t
  rw [e]
  exact (congrFun (sp_congr (ba u) (bb u)) t).trans (sp_const Y.pt t)

lemma tileSquare {l m n o : Map X (loops Y)}
    (p : Track l m) (q : Track m o) (r : Track l n) (s : Track n o)
    (a b : I → I → X → I → Y)
    (ha : Continuous (fun z : ((I × I) × X) × I => a z.1.1.1 z.1.1.2 z.1.2 z.2))
    (hb : Continuous (fun z : ((I × I) × X) × I => b z.1.1.1 z.1.1.2 z.1.2 z.2))
    (ab : ∀ u v x, a u v x 0 = b u v x 0)
    (ea : ∀ u v x, a u v x 1 = Y.pt) (eb : ∀ u v x, b u v x 1 = Y.pt)
    (ba : ∀ u v t, a u v X.pt t = Y.pt) (bb : ∀ u v t, b u v X.pt t = Y.pt)
    (ep : ∀ u x t, p.p x u t = sp (a u 0 x) (b u 0 x) t)
    (eq : ∀ v x t, q.p x v t = sp (a 1 v x) (b 1 v x) t)
    (er : ∀ v x t, r.p x v t = sp (a 0 v x) (b 0 v x) t)
    (es : ∀ u x t, s.p x u t = sp (a u 1 x) (b u 1 x) t) :
    mulC (cls p) (cls q) = mulC (cls r) (cls s) := by
  obtain ⟨F,c,e⟩ := realize Y (fun z : (I × I) × X => a z.1.1 z.1.2 z.2)
    (fun z => b z.1.1 z.1.2 z.2) ha hb
    (fun _ => ab _ _ _) (fun _ => ea _ _ _) (fun _ => eb _ _ _)
  refine square p q r s (fun u v x => F ((u,v),x)) c ?_
    (fun x u => Path.ext (funext fun t => (e ((u,0),x) t).trans (ep u x t).symm))
    (fun x v => Path.ext (funext fun t => (e ((1,v),x) t).trans (eq v x t).symm))
    (fun x v => Path.ext (funext fun t => (e ((0,v),x) t).trans (er v x t).symm))
    (fun x u => Path.ext (funext fun t => (e ((u,1),x) t).trans (es u x t).symm))
  intro u v
  apply Path.ext
  funext t
  rw [e]
  exact (congrFun (sp_congr (ba u v) (bb u v)) t).trans (sp_const Y.pt t)

/- 参数折线 (i,j) 沿单位方形的上边与右边，从 (1,0) 到 (0,1)。
把 s 截到 i 和 j 以内，就在两条坐标轴的零伦之间得到固定端点的同伦。 -/
def i : Path (1 : I) 0 := (Path.refl 1).trans Path.id.symm
def j : Path (0 : I) 1 := Path.id.trans (Path.refl 1)
lemma rim (u : I) : i u = 1 ∨ j u = 1 := by
  unfold i j
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

structure Tile (X Y : Sp) where
  val : I → I → X → Y
  cont : Continuous (fun z : (I × I) × X => val z.1.1 z.1.2 z.2)
  base : ∀ u v, val u v X.pt = Y.pt
  right : ∀ v x, val 1 v x = Y.pt
  top : ∀ u x, val u 1 x = Y.pt

@[local simp] lemma tileBase (T : Tile X Y) (u v : I) : T.val u v X.pt = Y.pt :=
  T.base u v
@[local simp] lemma tileRight (T : Tile X Y) (v : I) (x : X) : T.val 1 v x = Y.pt :=
  T.right v x
@[local simp] lemma tileTop (T : Tile X Y) (u : I) (x : X) : T.val u 1 x = Y.pt :=
  T.top u x
@[local simp] lemma mn0 (t : I) : min t 0 = 0 := min_eq_right t.2.1
@[local simp] lemma mn1 (t : I) : min t 1 = t := min_eq_left t.2.2
@[local simp] lemma mx0 (t : I) : max t 0 = t := max_eq_left t.2.1
@[local simp] lemma mx1 (t : I) : max t 1 = 1 := max_eq_right t.2.2
@[local simp] lemma mn0' (t : I) : min 0 t = 0 := min_eq_left t.2.1
@[local simp] lemma mn1' (t : I) : min 1 t = t := min_eq_right t.2.2
@[local simp] lemma mx0' (t : I) : max 0 t = t := max_eq_right t.2.1
@[local simp] lemma mx1' (t : I) : max 1 t = 1 := max_eq_left t.2.2

def bend (T : Tile X Y) (u : I) (x : X) (s : I) := T.val (min s (i u)) (min s (j u)) x

@[local simp] lemma bend_end (T : Tile X Y) (u : I) (x : X) :
    bend T u x 1 = Y.pt := by
  rcases rim u with h | h <;> simp [bend, h]

lemma tile_cont {S : Type} [TopologicalSpace S] (T : Tile X Y)
    (u v : S → I) (x : S → X) (hu : Continuous u) (hv : Continuous v)
    (hx : Continuous x) : Continuous (fun z => T.val (u z) (v z) (x z)) :=
  T.cont.comp ((hu.prodMk hv).prodMk hx)

lemma bend_cont {S : Type} [TopologicalSpace S] (T : Tile X Y)
    (u : S → I) (x : S → X) (s : S → I)
    (hu : Continuous u) (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun z => bend T (u z) (x z) (s z)) := by
  unfold bend
  apply tile_cont <;> fun_prop

lemma bendFn (T : Tile X Y) (u : I) (x : X) :
    bend T u x = fun s => T.val (min s (i u)) (min s (j u)) x := rfl

def Tile.root (T : Tile X Y) : Map X Y :=
  ⟨T.val 0 0, T.cont.comp ((continuous_const (y := ((0 : I), (0 : I)))).prodMk continuous_id), T.base _ _⟩

def Tile.corner (T : Tile X Y) : Map X (loops Y) :=
  sep (edge T.root 0 (fun u => T.val u 0)
        (by apply tile_cont <;> fun_prop)
        (fun _ => T.base _ _) (fun _ => rfl) (T.right 0))
      (edge T.root 0 (fun v => T.val 0 v)
        (by apply tile_cont <;> fun_prop)
        (fun _ => T.base _ _) (fun _ => rfl) (T.top 0))

lemma cornerE (T : Tile X Y) (x : X) (t : I) :
    T.corner x t = sp (fun s => T.val s 0 x) (fun s => T.val 0 s x) t := by
  unfold Tile.corner
  rw [sep_eval]; rfl

/- 同一个方形给出两种缩法。再走一遍方形边界即可比较它们。 -/
lemma shrink (T : Tile X Y) :
    ∃ l r : Null T.corner, cls l = cls r ∧
    (∀ v x t, l.p x v t =
      sp (fun s => T.val s v x) (fun s => T.val 0 (max v s) x) t) ∧
    (∀ u x t, r.p x u t =
      sp (fun s => T.val (max u s) 0 x) (fun s => T.val u s x) t) := by
  obtain ⟨l,hl⟩ := traceEdge T.corner 0 (fun v x s => T.val s v x)
    (fun v x s => T.val 0 (max v s) x)
    (by apply tile_cont <;> fun_prop) (by apply tile_cont <;> fun_prop) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)
    (by intro x t; simp; exact (cornerE T x t).symm)
    (by intro x t; simp only [Tile.top, mx1', sp_const]; rfl)
  obtain ⟨r,hr⟩ := traceEdge T.corner 0 (fun u x s => T.val (max u s) 0 x)
    (fun u x s => T.val u s x)
    (by apply tile_cont <;> fun_prop) (by apply tile_cont <;> fun_prop) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)
    (by intro x t; simp; exact (cornerE T x t).symm)
    (by intro x t; simp only [Tile.right, mx1', sp_const]; rfl)
  refine ⟨l,r,?_,hl,hr⟩
  rw [← idR (cls l), ← idR (cls r)]
  symm
  apply tileSquare r (idle 0) l (idle 0)
    (fun u v x s => T.val (max u s) v x)
    (fun u v x s => T.val u (max v s) x)
  · apply tile_cont <;> fun_prop
  · apply tile_cont <;> fun_prop
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp [hr]
  · intros; simp only [mx1', Tile.right, sp_const]; rfl
  · intros; simp [hl]
  · intros; simp only [mx1', Tile.top, sp_const]; rfl

/- 右边的方形逐步把第二条辐线移到公共角。 -/
lemma slideB (S T : Tile X Y) (d : ∀ v x, S.val 0 v x = T.val 0 v x)
    {L : Map X (loops Y)} (l : Null L) (m : Null T.corner)
    (el : ∀ v x t, l.p x v t =
      sp (fun s => T.val s v x) (fun s => S.val s v x) t)
    (em : ∀ v x t, m.p x v t =
      sp (fun s => T.val s v x) (fun s => T.val 0 (max v s) x) t) :
    ∃ b : Track L T.corner, mulC (cls b) (cls m) = cls l ∧
    ∀ u x t, b.p x u t = sp (fun s => T.val s 0 x) (bend S u x) t := by
  obtain ⟨b,hb⟩ := traceEdge L T.corner (fun _ x s => T.val s 0 x) (bend S)
    (by apply tile_cont <;> fun_prop) (by apply bend_cont <;> fun_prop) (by intros; simp [bend,d])
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp [bend])
    (by intro x t; have e := el 0 x t; rw [Path.source] at e; simp [bendFn,e])
    (by intro x t; simp [bendFn,d]; exact (cornerE T x t).symm)
  refine ⟨b,?_,hb⟩
  rw [← idR (cls l)]
  apply tileSquare b m l (idle 0) (fun _ v x s => T.val s v x)
    (fun u v x s => S.val (min s (i u)) (max v (min s (j u))) x)
  · apply tile_cont <;> fun_prop
  · apply tile_cont <;> fun_prop
  · intros; simp [d]
  · intros; simp
  · intro u v x; rcases rim u with e|e <;> simp [e]
  · intros; simp
  · intros; simp
  · intros; simp [hb,bendFn]
  · intros; simp [em,d]
  · intros; simp [el]
  · intros; simp only [mx1', Tile.top, sp_const]; rfl

lemma slideA (R T : Tile X Y) (a : ∀ u x, R.val u 0 x = T.val u 0 x)
    {N : Map X (loops Y)} (n : Null N) (m : Null T.corner)
    (en : ∀ u x t, n.p x u t =
      sp (fun s => R.val u s x) (fun s => T.val u s x) t)
    (em : ∀ u x t, m.p x u t =
      sp (fun s => T.val (max u s) 0 x) (fun s => T.val u s x) t) :
    ∃ c : Track T.corner N, mulC (cls c) (cls n) = cls m ∧
    ∀ u x t, c.p x u t = sp (bend R u x) (fun s => T.val 0 s x) t := by
  obtain ⟨c,hc⟩ := traceEdge T.corner N (bend R) (fun _ x s => T.val 0 s x)
    (by apply bend_cont <;> fun_prop) (by apply tile_cont <;> fun_prop) (by intros; simp [bend,a])
    (by intros; simp) (by intros; simp) (by intros; simp [bend]) (by intros; simp)
    (by intro x t; simp [bendFn,a]; exact (cornerE T x t).symm)
    (by intro x t; have e := en 0 x t; rw [Path.source] at e; simp [bendFn,e])
  refine ⟨c,?_,hc⟩
  rw [← idR (cls m)]
  apply tileSquare c n m (idle 0)
    (fun u v x s => R.val (max v (min s (i u))) (min s (j u)) x)
    (fun _ v x s => T.val v s x)
  · apply tile_cont <;> fun_prop
  · apply tile_cont <;> fun_prop
  · intros; simp [a]
  · intro u v x; rcases rim u with e|e <;> simp [e]
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp [hc,bendFn]
  · intros; simp [en]
  · intros; simp [em,a]
  · intros; simp only [mx1', Tile.right, sp_const]; rfl

/-- 比较两个外侧零伦。先沿公共角缩，再用独立变化的两条辐线交换路线。 -/
lemma boundary (R S T : Tile X Y)
    (a : ∀ u x, R.val u 0 x = T.val u 0 x)
    (d : ∀ v x, S.val 0 v x = T.val 0 v x)
    {L M N : Map X (loops Y)} (p : Track L M) (q : Track M N) (l : Null L) (n : Null N)
    (ep : ∀ u x t, p.p x u t = sp (bend R u x) (fun s => S.val s 0 x) t)
    (eq : ∀ u x t, q.p x u t = sp (fun s => R.val 0 s x) (bend S u x) t)
    (el : ∀ v x t, l.p x v t = sp (fun s => T.val s v x) (fun s => S.val s v x) t)
    (en : ∀ u x t, n.p x u t = sp (fun s => R.val u s x) (fun s => T.val u s x) t) :
    mulC (mulC (cls p) (cls q)) (cls n) = cls l := by
  obtain ⟨m,m',ee,em,em'⟩ := shrink T
  obtain ⟨b,hb,eb⟩ := slideB S T d l m el em
  obtain ⟨c,hc,ec⟩ := slideA R T a n m' en em'
  have E : mulC (cls p) (cls q) = mulC (cls b) (cls c) := by
    apply tileSquare p q b c (fun u _ => bend R u) (fun _ v => bend S v)
    · apply bend_cont <;> fun_prop
    · apply bend_cont <;> fun_prop
    · intro u v x; simp [bend,a,d]
    · intros; simp
    · intros; simp
    · intros; simp [bend]
    · intros; simp [bend]
    · intros; simp [ep,bendFn]
    · intros; simp [eq,bendFn]
    · intros; simp [eb,bendFn,a]
    · intros; simp [ec,bendFn,d]
  rw [E, assocC, hc, ← ee, hb]

lemma reflectCat {M : Map X (loops Y)} (P Q : Null M) :
    mirror (cat (rev P) Q) = cat (rev (reflect P)) (reflect Q) := by
  apply te
  intro x t
  change (flip Y) (((P.p x).symm.trans (Q.p x)) t) =
    (((reflect P).p x).symm.trans ((reflect Q).p x)) t
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

lemma middle {L M N : Map X (loops Y)} (p : Track L (comp (flip Y) M))
    (q : Track (comp (flip Y) M) N) (l : Null L) (n : Null N)
    (E : mulC (mulC (cls p) (cls q)) (cls n) = cls l) (P Q : Null M) :
    cls (cat (cat (cat (rev (cat p (reflect P))) l) (cat (rev P) Q))
      (cat (rev n) (cat (rev q) (reflect Q)))) = cls (idle 0) := by
  let w : DLoop X Y := cat (rev P) Q
  let v : DLoop X Y := cat (rev n) (cat (rev q) (reflect Q))
  have e : mulC (cls (cat (rev (cat p (reflect P))) l)) (cls v) = cls (mirror w) := by
    unfold w v
    rw [reflectCat, rc]
    simp only [cm]
    rw [← E]
    simp only [← assocC]
    rw [assocC _ (cls (rev p)) (cls p), cancel', idR,
      assocC _ (cls n) (cls (rev n)), cancel, idR,
      assocC _ (cls q) (cls (rev q)), cancel, idR]
  change mulC (mulC (cls (cat (rev (cat p (reflect P))) l)) (cls w)) (cls v) = _
  rw [assocC, exchange w v, ← assocC, e, reflectCancel]

/- 相邻两个复合的零伦在不相交的位置可独立变化。 -/
def rect {a : Map Y Z} {b : Map X Y} (A : Null a) (B : Null b) : Tile X Z where
  val u v x := A.p (B.p x v) u
  cont := A.cont.comp ((B.cont.comp (continuous_snd.prodMk continuous_fst.snd)).prodMk
    continuous_fst.fst)
  base u v := by rw [B.pt, A.pt]
  right v x := (A.p _).target
  top u x := by rw [Path.target]; exact A.pt u

def pull (T : Tile X Y) (e : Map W X) : Tile W Y where
  val u v x := T.val u v (e x)
  cont := T.cont.comp (continuous_fst.prodMk (e.cont.comp continuous_snd))
  base u v := by rw [e.pt,T.base]
  right _ _ := T.right _ _
  top _ _ := T.top _ _

def push (a : Map Y Z) (T : Tile X Y) : Tile X Z where
  val u v x := a (T.val u v x)
  cont := a.cont.comp T.cont
  base u v := by rw [T.base, a.pt]
  right v x := by rw [T.right, a.pt]
  top u x := by rw [T.top, a.pt]

lemma filled {M : Map X (loops Y)} (P : Null (comp (flip Y) M)) : Nonempty (Null M) := by
  have e : comp (flip Y) (comp (flip Y) M) = M :=
    me (fun x => (M x : Path Y.pt Y.pt).symm_symm)
  have h := reflect P
  rw [e] at h
  exact ⟨h⟩

def along (a : Map Y Z) (P : Track f g) : Track (comp a f) (comp a g) where
  p x := (P.p x).map a.cont
  cont := a.cont.comp P.cont
  pt t := by change a (P.p X.pt t) = _; rw [P.pt, a.pt]

lemma postRevCat (a : Map Y Z) (P : Track f g) (Q : Null f) :
    post a (cat (rev P) Q) = cat (rev (along a P)) (post a Q) := by
  apply te
  intro x t
  change a (((P.p x).symm.trans (Q.p x)) t) =
    (((along a P).p x).symm.trans ((post a Q).p x)) t
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

section
variable {X₁ X₂ X₃ X₄ X₅ X₆ : Sp}
    (a : Map X₅ X₆) (b : Map X₄ X₅) (c : Map X₃ X₄)
    (d : Map X₂ X₃) (e : Map X₁ X₂)
    (A : Null (comp a b)) (B : Null (comp b c)) (C : Null (comp c d)) (D : Null (comp d e))

lemma brE (x : X₃) (t : I) :
    bracket a b c A B x t = sp (fun s => A.p (c x) s) (fun s => a (B.p x s)) t :=
  sep_eval (pre A c) (post a B) x t

lemma brF (x : X₃) (t : I) :
    (bracket a b c A B x : Path X₆.pt X₆.pt).symm t =
      sp (fun s => a (B.p x s)) (fun s => A.p (c x) s) t := by
  unfold bracket
  exact (congrArg (fun v : Path X₆.pt X₆.pt => v t)
    (sep_flip (pre A c) (post a B) x)).trans (sep_eval (post a B) (pre A c) x t)

lemma leftLink :
    ∃ p : Track (comp (bracket a b c A B) d) (comp (flip X₆)
        (comp (onLoops a) (bracket b c d B C))),
    ∀ u x t, p.p x u t = sp (bend (rect A C) u x) (fun s => a (B.p (d x) s)) t := by
  apply traceEdge
  · apply bend_cont <;> fun_prop
  · exact a.cont.comp (B.cont.comp ((d.cont.comp continuous_fst.snd).prodMk continuous_snd))
  · intro u x
    simp only [bend,mn0',rect,Path.source]
    rfl
  · intros; simp
  · intro u x; rw [Path.target]; exact a.pt
  · intros; simp [bend]
  · intro u s; rw [d.pt, B.pt, a.pt]
  · intro x t
    change _ = bracket a b c A B (d x) t
    rw [brE, bendFn]
    simp only [Path.source,mn1,mn0,rect]
    rw [(C.p x).source]
    rfl
  · intro x t
    change _ = a ((bracket b c d B C x : Path X₅.pt X₅.pt).symm t)
    rw [brF, sp_map a.fn, bendFn]
    simp only [Path.target,mn1,mn0,rect,Path.source]
    rfl

lemma rightLink :
    ∃ q : Track (comp (flip X₅) (comp (bracket b c d B C) e))
        (comp (onLoops b) (bracket c d e C D)),
    ∀ u x t, q.p x u t = sp (fun s => b (C.p (e x) s)) (bend (rect B D) u x) t := by
  apply traceEdge
  · exact b.cont.comp (C.cont.comp ((e.cont.comp continuous_fst.snd).prodMk continuous_snd))
  · apply bend_cont <;> fun_prop
  · intro u x
    simp only [bend,mn0',rect,Path.source]
    rfl
  · intro u x; rw [Path.target]; exact b.pt
  · intros; simp
  · intro u s; rw [e.pt, C.pt, b.pt]
  · intros; simp [bend]
  · intro x t
    change _ = (bracket b c d B C (e x) : Path X₅.pt X₅.pt).symm t
    rw [brF, bendFn]
    simp only [Path.source,mn1,mn0,rect]
    rw [(D.p x).source]
    rfl
  · intro x t
    change _ = b (bracket c d e C D x t)
    rw [brE, sp_map b.fn, bendFn]
    simp only [Path.target,mn1,mn0,rect,Path.source]
    rfl

/- α 消去中间括号的条件只约束 B，而 ε 一侧只约束 C。
分别通过两条连接路径来更换另一项选择。 -/
include A in
lemma chooseLeft (C' : Null (comp c d))
    (P : Null (comp (onLoops a) (bracket b c d B C'))) :
    Nonempty (Null (comp (onLoops a) (bracket b c d B C))) := by
  obtain ⟨p,_⟩ := leftLink a b c d A B C
  obtain ⟨p',_⟩ := leftLink a b c d A B C'
  exact filled (cat (rev p) (cat p' (reflect P)))

include D in
lemma chooseRight (B' : Null (comp b c))
    (Q : Null (comp (bracket b c d B' C) e)) :
    Nonempty (Null (comp (bracket b c d B C) e)) := by
  obtain ⟨q,_⟩ := rightLink b c d e B C D
  obtain ⟨q',_⟩ := rightLink b c d e B' C D
  exact filled (cat q (cat (rev q') (reflect Q)))

/-- 三块实际使用的方形分别由 (A,C)、(B,D)、(A,D) 产生。 -/
lemma assemble
    (P : Null (comp (onLoops a) (bracket b c d B C)))
    (Q : Null (comp (bracket b c d B C) e)) :
    ∃ (U : Null (comp (bracket a b c A B) d))
      (V : Null (comp (onLoops b) (bracket c d e C D))),
    cls (cat (cat (cat (rev (pre U e)) (post (bracket a b c A B) D))
      (cat (rev (pre P e)) (post (onLoops a) Q)))
      (cat (rev (act A (bracket c d e C D))) (post (onLoops a) V))) = cls (idle 0) := by
  obtain ⟨p,ep⟩ := leftLink a b c d A B C
  obtain ⟨q,eq⟩ := rightLink b c d e B C D
  refine ⟨cat p (reflect P), cat (rev q) (reflect Q), ?_⟩
  rw [postRevCat]
  let L := comp (bracket a b c A B) (comp d e)
  let M := comp (comp (onLoops a) (bracket b c d B C)) e
  let N := comp (onLoops (comp a b)) (bracket c d e C D)
  let p' : Track L (comp (flip X₆) M) := pre p e
  let q' : Track (comp (flip X₆) M) N := along (onLoops a) q
  let l : Null L := post (bracket a b c A B) D
  let n : Null N := act A (bracket c d e C D)
  suffices E : mulC (mulC (cls p') (cls q')) (cls n) = cls l from
    middle p' q' l n E (pre P e) (post (onLoops a) Q)
  apply boundary (pull (rect A C) e) (push a (rect B D)) (rect A (post c D))
  · intro u x
    change A.p (C.p (e x) 0) u = A.p (c (D.p x 0)) u
    rw [Path.source,Path.source]; rfl
  · intro v x
    change a (B.p (D.p x v) 0) = A.p (c (D.p x v)) 0
    rw [Path.source,Path.source]; rfl
  · intro u x t
    change p.p (e x) u t = sp (bend (pull (rect A C) e) u x)
      (fun s => a (B.p (D.p x 0) s)) t
    rw [ep, Path.source]; rfl
  · intro u x t
    change a (q.p x u t) = sp (fun s => A.p (C.p (e x) s) 0)
      (bend (push a (rect B D)) u x) t
    rw [eq, sp_map a.fn]
    simp only [Path.source]
    rfl
  · intro v x t
    change bracket a b c A B (D.p x v) t = _
    exact brE a b c A B (D.p x v) t
  · intro u x t
    change A.p (bracket c d e C D x t) u = _
    rw [brE]
    exact sp_map (fun y => A.p y u) _ _ t

end
end OMA.S_mo_479362_c2
open OMA.S_mo_479362_c2

theorem OMA.solution : type_of% @OMA.S_mo_479362_c2.main := by
  intro X₁ X₂ X₃ X₄ X₅ X₆ a b c d e A D h₁ h₂
  obtain ⟨B,C',⟨P'⟩⟩ := h₁
  obtain ⟨B',C,⟨Q'⟩⟩ := h₂
  obtain ⟨P⟩ := chooseLeft a b c d A B C C' P'
  obtain ⟨Q⟩ := chooseRight b c d e B C D B' Q'
  obtain ⟨U,V,H⟩ := assemble a b c d e A B C D P Q
  exact ⟨B,C,U,P,Q,V,H⟩

