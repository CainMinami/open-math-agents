import OMAStatements.S_mo_440002_c2

open CategoryTheory CategoryTheory.Limits Simplicial OMA.S_mo_440002_c2

namespace ExtensionProof

variable {G H K : Type} [Group G] [Group H] [Group K]
  [TopologicalSpace H] [TopologicalSpace K] {n m : Dim}

lemma bar_ext {x y : Bar H n} (h : ∀ a b e z, x.edge a b e z = y.edge a b e z) :
    x = y := by
  cases x
  cases y
  congr 1
  exact funext fun a => funext fun b => funext fun e => funext (h a b e)

lemma co_ext {x y : Cochain G n} (h : ∀ a b e, x.val a b e = y.val a b e) :
    x = y := by
  cases x
  cases y
  congr 1
  exact funext fun a => funext fun b => funext (h a b)

lemma z_ext {x y : Cocycle G n} (h : ∀ a b c e l, x.val a b c e l = y.val a b c e l) :
    x = y := by
  cases x
  cases y
  congr 1
  exact funext fun a => funext fun b => funext fun c => funext fun e => funext (h a b c e)

omit [TopologicalSpace H] [TopologicalSpace K] in
lemma ker_eq (i : G →* H) (p : H →* K) (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h)
    (g : G) : p (i g) = 1 := (ex _).2 ⟨g, rfl⟩

/- 选择一个集合截面。只在顶点读取它，完全不要求全局连续截面。 -/
omit [TopologicalSpace H] [TopologicalSpace K] in
lemma coordinates (i : G →* H) (p : H →* K) (inj : Function.Injective i)
    (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h) (sur : Function.Surjective p) :
    ∃ t : H → G, t 1 = 1 ∧ ∀ g h, t (i g * h) = g * t h := by
  choose s hs using sur
  have lift (h : H) : ∃ g, i g = h * (s (p h))⁻¹ :=
    (ex _).1 (by rw [map_mul, map_inv, hs, mul_inv_cancel])
  choose r hr using lift
  refine ⟨fun h => r h * (r 1)⁻¹, mul_inv_cancel _, ?_⟩
  intro g h
  have e : r (i g * h) = g * r h := by
    apply inj
    rw [hr, map_mul p, ker_eq i p ex, one_mul, map_mul i, hr, mul_assoc]
  dsimp only
  rw [e, mul_assoc]

variable [IsTopologicalGroup H]

lemma liftBar (p : H →* K) (hp : Continuous p) (cov : IsCoveringMap p)
    (sur : Function.Surjective p) (x : Bar K n) :
    ∃ y : Bar H n, Bar.push p hp y = x := by
  let z₀ : D n := stdSimplex.vertex 0
  let _ : ContractibleSpace (D n) :=
    (convex_stdSimplex ℝ (V n)).contractibleSpace ⟨_, z₀.property⟩
  let _ : LocallyPathConnectedSpace (D n) :=
    (convex_stdSimplex ℝ (V n)).locallyPathConnectedSpace
  have lifts (a : V n) : ∃ f : C(D n, H), ∀ z, p (f z) = x.edge 0 a (Fin.zero_le a) z := by
    let u : C(D n, K) := ⟨_, x.cont 0 a (Fin.zero_le a)⟩
    obtain ⟨h, hh⟩ := sur (u z₀)
    obtain ⟨f, ⟨_, hf⟩, _⟩ := cov.existsUnique_continuousMap_lifts u z₀ h hh
    exact ⟨f, fun z => congrFun hf z⟩
  choose f hf using lifts
  let y : Bar H n := {
    edge := fun a b _ z => (f a z)⁻¹ * f b z
    cont := fun a b _ => (f a).continuous.inv.mul (f b).continuous
    unit := fun _ _ => inv_mul_cancel _
    chain := fun a b c _ _ z => by group }
  refine ⟨y, bar_ext ?_⟩
  intro a b e z
  change p ((f a z)⁻¹ * f b z) = _
  rw [map_mul, map_inv, hf, hf, inv_mul_eq_iff_eq_mul]
  exact (x.chain 0 a b (Fin.zero_le a) e z).symm

def diff (v u : Cochain G n) : Cochain G n where
  val a b h := v.val a b h * (u.val a b h)⁻¹
  unit a := by simp [u.unit, v.unit]

lemma diff_chain (comm : ∀ a b : G, a * b = b * a) (v u : Cochain G n) :
    cob comm v = cob comm u ↔ ∀ a b c h k,
      (diff v u).val a b h * (diff v u).val b c k = (diff v u).val a c (h.trans k) := by
  have alg (A B C X Y Z : G) :
      A * B * C⁻¹ = X * Y * Z⁻¹ ↔ A * X⁻¹ * (B * Y⁻¹) = C * Z⁻¹ := by
    have r : A * X⁻¹ * (B * Y⁻¹) = A * B * (X * Y)⁻¹ := by
      rw [mul_inv_rev, mul_assoc A, ← mul_assoc X⁻¹, comm X⁻¹ B,
        mul_assoc B, comm X⁻¹ Y⁻¹, mul_assoc A]
    rw [r, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc (X * Y),
      comm Z⁻¹ C, comm (X * Y) (C * Z⁻¹)]
  constructor
  · intro he a b c h k
    exact (alg _ _ _ _ _ _).mp (congrArg (fun w => w.val a b c h k) he)
  · intro he
    apply z_ext
    intro a b c h k
    exact (alg _ _ _ _ _ _).mpr (he a b c h k)

variable (i : G →* H) (p : H →* K) (hp : Continuous p) (t : H → G) (ht : t 1 = 1)

noncomputable def labels (y : Bar H n) : Cochain G n := (readEdges t ht).app n y

lemma compare_edges (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h)
    (cov : IsCoveringMap p) (act : ∀ g h, t (i g * h) = g * t h)
    (y w : Bar H n) (e : Bar.push p hp w = Bar.push p hp y)
    (a b : V n) (l : a ≤ b) (z : D n) :
    w.edge a b l z =
      i ((diff (labels t ht w) (labels t ht y)).val a b l) * y.edge a b l z := by
  let v : D n := stdSimplex.vertex a
  have he (r : D n) : p (w.edge a b l r) = p (y.edge a b l r) :=
    congrArg (fun x => x.edge a b l r) e
  obtain ⟨g, hg⟩ := (ex (w.edge a b l v * (y.edge a b l v)⁻¹)).mp
    (by rw [map_mul, map_inv, he, mul_inv_cancel])
  have hv : w.edge a b l v = i g * y.edge a b l v := by rw [hg, inv_mul_cancel_right]
  have d : (diff (labels t ht w) (labels t ht y)).val a b l = g := by
    change t (w.edge a b l v) * (t (y.edge a b l v))⁻¹ = g
    rw [hv, act, mul_inv_cancel_right]
  rw [d]
  refine congrFun (cov.eq_of_comp_eq (w.cont a b l)
    (continuous_const.mul (y.cont a b l)) ?_ v hv) z
  funext r
  exact (he r).trans (by simp only [Function.comp_apply, Pi.mul_apply, map_mul, ker_eq i p ex, one_mul])

omit [TopologicalSpace H] [IsTopologicalGroup H] in
lemma product (cent : ∀ g h, i g * h = h * i g) (g g' : G) (h h' : H) :
    i g * h * (i g' * h') = i (g * g') * (h * h') := by
  rw [map_mul, mul_assoc, ← mul_assoc h, ← cent, mul_assoc, mul_assoc]

lemma descend (inj : Function.Injective i) (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h)
    (cov : IsCoveringMap p) (act : ∀ g h, t (i g * h) = g * t h)
    (cent : ∀ g h, i g * h = h * i g) (comm : ∀ a b : G, a * b = b * a)
    (w y : Bar H n) (e : Bar.push p hp w = Bar.push p hp y) :
    cob comm (labels t ht w) = cob comm (labels t ht y) := by
  apply (diff_chain comm _ _).mpr
  intro a b c h k
  let z : D n := stdSimplex.vertex a
  have he := w.chain a b c h k z
  have cp := compare_edges i p hp t ht ex cov act y w e
  rw [cp a b, cp b c, cp a c, product i cent, y.chain] at he
  exact inj (mul_right_cancel he)

lemma uniqueBar (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h)
    (cov : IsCoveringMap p) (act : ∀ g h, t (i g * h) = g * t h)
    (w y : Bar H n) (e : Bar.push p hp w = Bar.push p hp y)
    (eq : labels t ht w = labels t ht y) : w = y := by
  apply bar_ext
  intro a b l z
  rw [compare_edges i p hp t ht ex cov act y w e, eq]
  simp only [diff, mul_inv_cancel, map_one, one_mul]

lemma realize (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h)
    (act : ∀ g h, t (i g * h) = g * t h)
    (cent : ∀ g h, i g * h = h * i g) (comm : ∀ a b : G, a * b = b * a)
    (y : Bar H n) (b : Cochain G n) (e : cob comm b = cob comm (labels t ht y)) :
    ∃ w : Bar H n, Bar.push p hp w = Bar.push p hp y ∧ labels t ht w = b := by
  let d := diff b (labels t ht y)
  have hd := (diff_chain comm b (labels t ht y)).mp e
  let w : Bar H n := {
    edge := fun a c l z => i (d.val a c l) * y.edge a c l z
    cont := fun a c l => continuous_const.mul (y.cont a c l)
    unit := fun a z => by rw [d.unit, map_one, y.unit, one_mul]
    chain := fun a c r l k z => by
      rw [product i cent, y.chain, show d.val a c l * d.val c r k = _ from hd a c r l k] }
  refine ⟨w, bar_ext ?_, co_ext ?_⟩
  · intro a c l z
    change p (i (d.val a c l) * y.edge a c l z) = _
    rw [map_mul, ker_eq i p ex, one_mul]
    rfl
  · intro a c l
    change t (i (d.val a c l) * y.edge a c l (stdSimplex.vertex a)) = _
    rw [act]
    exact inv_mul_cancel_right _ _

/- 逐维满射上的下降，保证所得分类映射与所有面和退化相容。 -/
lemma descendMap {X Y Z : SSet.{0}} (q : X ⟶ Y) (d : X ⟶ Z)
    (sur : ∀ n, Function.Surjective (q.app n))
    (const : ∀ n (x y : X.obj n), q.app n x = q.app n y → d.app n x = d.app n y) :
    ∃ f : Y ⟶ Z, d = q ≫ f := by
  have sel (n : Dim) (y : Y.obj n) := sur n y
  choose s hs using sel
  have hd (n : Dim) (x : X.obj n) : d.app n (s n (q.app n x)) = d.app n x :=
    const n _ _ (hs n _)
  let f : Y ⟶ Z := {
    app := fun n => ↾fun y => d.app n (s n y)
    naturality := by
      intro n m r
      apply ConcreteCategory.hom_ext
      intro y
      obtain ⟨x, rfl⟩ := sur n y
      change d.app m (s m (Y.map r (q.app n x))) = Z.map r (d.app n (s n (q.app n x)))
      rw [← NatTrans.naturality_apply q, hd, hd, NatTrans.naturality_apply] }
  refine ⟨f, ?_⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  exact (hd n x).symm

variable [TopologicalSpace G] [DiscreteTopology G]

lemma homotopy_eq {X Y : SSet.{0}} {a b : X ⟶ Y} (h : a = b) :
    Nonempty (SSet.Homotopy a b) := by
  subst b
  exact ⟨SSet.RelativeMorphism.Homotopy.refl (SSet.RelativeMorphism.botEquiv.symm a)⟩

lemma sufficient (inj : Function.Injective i)
    (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h) (sur : Function.Surjective p)
    (cov : IsCoveringMap p) (cent : ∀ g h, i g * h = h * i g) : Principal i p hp := by
  have comm : ∀ a b : G, a * b = b * a := by
    intro a b
    apply inj
    rw [map_mul, map_mul, cent]
  obtain ⟨t, ht, act⟩ := coordinates i p inj ex sur
  let u := readEdges t ht
  obtain ⟨f, hf⟩ := descendMap (Bmap p hp) (u ≫ δ comm)
    (fun _ x => liftBar p hp cov sur x)
    (fun _ w y e => descend i p hp t ht inj ex cov act cent comm w y e)
  have fiber : Bmap i continuous_of_discreteTopology ≫ u = readEdges (id : G → G) rfl := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply co_ext
    intro a b l
    have ti (g : G) : t (i g) = g := by simpa only [mul_one, ht] using act g 1
    exact ti _
  have pb : IsPullback u (Bmap p hp) (δ comm) f := by
    apply IsPullback.of_forall_isPullback_app
    intro n
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨NatTrans.congr_app hf n, ?_, ?_⟩
    · intro w y e
      exact uniqueBar i p hp t ht ex cov act w y e.2 e.1
    intro b x hb
    obtain ⟨y, rfl⟩ := liftBar p hp cov sur x
    have he : cob comm (labels t ht y) = f.app n (Bar.push p hp y) :=
      congrArg (fun d : B H ⟶ K2 G => d.app n y) hf
    obtain ⟨w, hw, ew⟩ := realize i p hp t ht ex act cent comm y b (hb.trans he.symm)
    exact ⟨w, ew, hw⟩
  refine ⟨comm, f, pb.isoPullback.hom, pb.isoPullback_hom_snd, ?_, pb.isoPullback.inv,
    homotopy_eq pb.isoPullback.hom_inv_id, homotopy_eq pb.isoPullback.inv_hom_id⟩
  rw [pb.isoPullback_hom_fst]
  exact fiber

end ExtensionProof

namespace ExtensionProof

variable {G H K : Type} [Group G] [Group H] [Group K]
  [TopologicalSpace H] [TopologicalSpace K] {n : Dim}

abbrev N (d : ℕ) : Dim := Opposite.op ⦋d⦌

/- 必要性只用到常值奇异单形上的三角形，以及分类方块限制到核的条件。 -/
def simplex (v : V n → H) : Bar H n where
  edge a b _ _ := (v a)⁻¹ * v b
  cont _ _ _ := continuous_const
  unit a _ := inv_mul_cancel _
  chain a b c _ _ _ := by group

def line (h : H) : Bar H (N 1) := simplex ![1, h]
def triangle (h k : H) : Bar H (N 2) := simplex ![1, h, h * k]

lemma line_ext (x : Bar H (N 1)) (h : H)
    (e : ∀ z, x.edge 0 1 (by decide) z = h) : x = line h := by
  apply bar_ext
  intro a b l z
  change Fin 2 at a b
  fin_cases a <;> fin_cases b
  · exact (x.unit _ z).trans ((line h).unit _ z).symm
  · change x.edge 0 1 _ z = (1 : H)⁻¹ * h
    rw [e, inv_one, one_mul]
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) l)
  · exact (x.unit _ z).trans ((line h).unit _ z).symm

lemma push_tri (p : H →* K) (hp : Continuous p) (h k : H) :
    Bar.push p hp (triangle h k) = triangle (p h) (p k) := by
  have ev (a : Fin 3) : p (![1, h, h * k] a) = ![1, p h, p h * p k] a := by
    fin_cases a <;> simp
  apply bar_ext
  intro a b l z
  change p ((![1, h, h * k] a)⁻¹ * ![1, h, h * k] b) = _
  rw [map_mul, map_inv, ev, ev]
  rfl

noncomputable def weight (u : B H ⟶ E G) (h : H) : G :=
  Cochain.val (u.app (N 1) (line h)) 0 1 (by decide)

lemma edge_weight (u : B H ⟶ E G) (x : Bar H n) (a b : V n) (l : a ≤ b)
    (h : H) (e : ∀ z, x.edge a b l z = h) :
    Cochain.val (u.app n x) a b l = weight u h := by
  let r : n ⟶ N 1 := (SimplexCategory.mkOfLe a b l).op
  have hr : (B H).map r x = line h :=
    line_ext _ h (fun z => e (stdSimplex.map r.unop.toOrderHom z))
  have hu := NatTrans.naturality_apply u r x
  rw [hr] at hu
  exact congrArg (fun w : Cochain G (N 1) => w.val 0 1 (by decide)) hu.symm

lemma triangle_eq (comm : ∀ a b : G, a * b = b * a)
    (p : H →* K) (hp : Continuous p) (u : B H ⟶ E G) (f : B K ⟶ K2 G)
    (sq : u ≫ δ comm = Bmap p hp ≫ f) (h k : H) :
    weight u h * weight u k * (weight u (h * k))⁻¹ =
      Cocycle.val (f.app (N 2) (triangle (p h) (p k))) 0 1 2 (by decide) (by decide) := by
  let x := triangle h k
  have e : cob comm (u.app (N 2) x) = f.app (N 2) (Bar.push p hp x) :=
    congrArg (fun d : B H ⟶ K2 G => d.app (N 2) x) sq
  rw [← push_tri p hp, ← e]
  have e01 := edge_weight u x 0 1 (by decide) h (fun _ => by
    change (1 : H)⁻¹ * h = h
    rw [inv_one, one_mul])
  have e12 := edge_weight u x 1 2 (by decide) k (fun _ => by
    change h⁻¹ * (h * k) = k
    rw [inv_mul_cancel_left])
  have e02 := edge_weight u x 0 2 (by decide) (h * k) (fun _ => by
    change (1 : H)⁻¹ * (h * k) = h * k
    rw [inv_one, one_mul])
  rw [← e01, ← e12, ← e02]
  rfl

variable [TopologicalSpace G] [DiscreteTopology G]

lemma necessary (i : G →* H) (p : H →* K) (hp : Continuous p)
    (ex : ∀ h, p h = 1 ↔ ∃ g, i g = h) (pr : Principal i p hp) :
    ∀ g h, i g * h = h * i g := by
  obtain ⟨comm, f, e, baseEq, fiber, _⟩ := pr
  let u := e ≫ pullback.fst (δ comm) f
  have sq : u ≫ δ comm = Bmap p hp ≫ f := by
    unfold u
    rw [Category.assoc, pullback.condition, ← Category.assoc, baseEq]
  have wi (g : G) : weight u (i g) = g := by
    have el : (Bmap i continuous_of_discreteTopology).app (N 1) (line g) = line (i g) := by
      apply line_ext
      intro z
      change i ((1 : G)⁻¹ * g) = i g
      rw [inv_one, one_mul]
    have e := congrArg (fun d : B G ⟶ E G => d.app (N 1) (line g)) fiber
    change u.app (N 1) ((Bmap i continuous_of_discreteTopology).app (N 1) (line g)) = _ at e
    rw [el] at e
    unfold weight
    rw [e]
    change (1 : G)⁻¹ * g = g
    rw [inv_one, one_mul]
  have w1 : weight u 1 = 1 := by simpa only [map_one] using wi 1
  have tri := triangle_eq comm p hp u f sq
  have pi := ker_eq i p ex
  have wl (g : G) (h : H) : weight u (i g * h) = g * weight u h := by
    have e := tri (i g) h
    rw [pi, ← map_one p, ← tri 1 h, w1, one_mul, one_mul, mul_inv_cancel, wi] at e
    exact (mul_inv_eq_one.mp e).symm
  have wr (h : H) (g : G) : weight u (h * i g) = weight u h * g := by
    have e := tri h (i g)
    rw [pi, ← map_one p, ← tri h 1, w1, mul_one, mul_one, mul_inv_cancel, wi] at e
    exact (mul_inv_eq_one.mp e).symm
  intro g h
  obtain ⟨a, ea⟩ := (ex (h * i g * h⁻¹)).mp
    (by rw [map_mul, map_mul, pi, mul_one, map_inv, mul_inv_cancel])
  have eq : i a * h = h * i g := by rw [ea, inv_mul_cancel_right]
  have ew := congrArg (weight u) eq
  rw [wl, wr, comm (weight u h)] at ew
  have ag : a = g := mul_right_cancel ew
  exact ag ▸ eq

end ExtensionProof

theorem OMA.solution : type_of% @OMA.S_mo_440002_c2.main := by
  intro G H K _ _ _ _ _ _ _ _ _ _ i p inj ex disc hp
  have cov := (hp.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom disc).isCoveringMap
  exact ⟨ExtensionProof.necessary i p hp.continuous ex,
    ExtensionProof.sufficient i p hp.continuous inj ex hp.surjective cov⟩
