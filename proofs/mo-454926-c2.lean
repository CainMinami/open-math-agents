import OMAStatements.S_mo_454926_c2

open CategoryTheory Simplicial OMA.S_mo_454926_c2
noncomputable section
namespace FlatRealization

variable {X Y Z : SSet.{0}} {m n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma vertex_cut (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Cell X n) (i : Fin (m+1)) :
    vertex (cut f s) i = vertex s (f.toOrderHom i) := by
  unfold vertex cut
  rw [← Functor.map_comp_apply]
  rfl

lemma vertex_zero (x : Cell X 0) : vertex x 0 = x := by
  unfold vertex cut
  rw [SimplexCategory.const_eq_id]
  simp

lemma d_zero (L : Flat X V) (b : Cell X 0 → V) (e : Cell X 1) :
    d L 0 b e = L.tr e 0 1 (b (vertex e 1)) - b (vertex e 0) := by
  have h0 : (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h1 : (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  simp [d, h0, h1, vertex, sub_eq_add_neg]

def times (p : Y ⟶ X) (b : Cell Y 0 → V) (a : Cell X n → ℝ) (e : Cell Y n) : V :=
  a (p.app _ e) • b (vertex e 0)

lemma times_eq (p : Y ⟶ X) (b : Cell Y 0 → V) (a : Cell X n → ℝ) :
    times p b a = reindex (Nat.zero_add n) (cup p 0 n b a) := by
  have aux (k : ℕ) (h : k = n) (f : ⦋n⦌ ⟶ ⦋k⦌) (g : ⦋0⦌ ⟶ ⦋k⦌)
      (hf : ∀ i, (f.toOrderHom i).val = i.val) (hg : g.toOrderHom 0 = 0) :
      times p b a = reindex h (fun s : Cell Y k => a (p.app _ (cut f s)) • b (cut g s)) := by
    subst k
    have h1 : f = 𝟙 ⦋n⦌ := by
      ext i : 3
      exact Fin.ext (hf i)
    have h0 : g = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _ hg
    rw [h1, h0]
    funext s
    simp [times, vertex, cut, reindex]
  exact aux _ (Nat.zero_add n) (back 0 n) (front 0 n) (fun i => Nat.zero_add i.val) rfl

variable {p : Y ⟶ X} {q : Z ⟶ X} {L : Flat Y V} {K : Flat Z W}

lemma map_times (F : DGMap p L q K) (b : Cell Y 0 → V) (a : Cell X n → ℝ) :
    F.f n (times p b a) = times q (F.f 0 b) a := by
  have aux (k : ℕ) (h : k = n) (c : Cell Y k → V) :
      F.f n (reindex h c) = reindex h (F.f k c) := by subst k; rfl
  rw [times_eq, times_eq, aux, F.act]

lemma map_mask (F : DGMap p L q K) (b : Cell Y 0 → V) (a : Cell X 0 → ℝ) :
    F.f 0 (fun y => a (p.app _ y) • b y) = fun z => a (q.app _ z) • F.f 0 b z := by
  have h0 : front 0 0 = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _
  have h1 : back 0 0 = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _
  have h := F.act 0 0 b a
  unfold cup at h
  simpa [h0, h1, cut] using h

lemma fixed (F : DGMap p L q K) (G : DGMap q K p L) (H : Retracts F G)
    (b : Cell Y 0 → V) {I : Type} [Fintype I] (u : I → Cell Y 0 → V) (a : I → Cell X 1 → ℝ)
    (e : d L 0 b = ∑ i, times p (u i) (a i)) :
    G.f 0 (F.f 0 b) = b := by
  obtain ⟨h, ha, _, h0, _⟩ := H
  have kill (i : I) : h 0 (times p (u i) (a i)) = 0 := by
    rw [times_eq]
    exact ha 0 (u i) (a i)
  dsimp only at h0
  rw [h0, e, map_sum]
  simp [kill]

section FiberMaps
variable {A : Flat X V} {D : Flat Y W} (F : DGMap (𝟙 X) A p D)

/-- 在常值零次上链上读取逐点线性映射。 -/
def ev (y : Cell Y 0) : V →ₗ[ℝ] W where
  toFun v := F.f 0 (fun _ => v) y
  map_add' u v := by
    change F.f 0 ((fun _ => u) + (fun _ => v)) y = _
    rw [map_add]; rfl
  map_smul' r v := by
    change F.f 0 (r • (fun _ => v)) y = _
    rw [map_smul]; rfl

variable [FiniteDimensional ℝ V]

lemma expand (b : Cell X n → V) :
    b = ∑ i, times (𝟙 X) (fun _ => Module.finBasis ℝ V i)
      (fun e => (Module.finBasis ℝ V).repr (b e) i) := by
  funext e
  rw [Finset.sum_apply]
  exact ((Module.finBasis ℝ V).sum_repr (b e)).symm

lemma at_simplex (b : Cell X n → V) (s : Cell Y n) :
    F.f n b s = ev F (vertex s 0) (b (p.app _ s)) := by
  conv_lhs => rw [expand b]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_times]
  conv_rhs => rw [← (Module.finBasis ℝ V).sum_repr (b (p.app _ s)), map_sum]
  simp_rw [map_smul]
  rfl

lemma transport (e : Cell Y 1) (v : V) :
    ev F (vertex e 0) (A.tr (p.app _ e) 0 1 v) = D.tr e 0 1 (ev F (vertex e 1) v) := by
  have c := congrFun (F.chain 0 (fun _ => v)) e
  rw [at_simplex, d_zero, d_zero, map_sub] at c
  exact sub_left_injective c

end FiberMaps

section Necessary

variable {A : Flat X V} (F : DGMap (𝟙 X) A p (scalar Y))
  (G : DGMap p (scalar Y) (𝟙 X) A) [FiniteDimensional ℝ V]

lemma left_id (H : Retracts F G) (b : Cell X 0 → V) : G.f 0 (F.f 0 b) = b :=
  fixed F G H b _ _ (expand (d A 0 b))

lemma ev_edge (e : Cell Y 1) (v : V) :
    ev F (vertex e 1) v = ev F (vertex e 0) (A.tr (p.app _ e) 0 1 v) :=
  (transport F e v).symm

omit [FiniteDimensional ℝ V] in
/-- 若沿边的增量是有限个零次上链与底空间一次上链的杯积之和，
则同伦误差消失，且可在底空间逐边计算其像的平行移动。 -/
lemma descend (H : Retracts G F) (b : Cell Y 0 → ℝ) (B : Cell X 1 → Cell Y 0 → ℝ)
    (t : ∀ e : Cell Y 1, b (vertex e 1) = B (p.app _ e) (vertex e 0))
    {I : Type} [Fintype I] (u : I → Cell Y 0 → ℝ) (a : I → Cell X 1 → ℝ)
    (r : ∀ e, B e - b = ∑ i, a i e • u i) :
    F.f 0 (G.f 0 b) = b ∧
      ∀ e : Cell X 1, A.tr e 0 1 (G.f 0 b (vertex e 1)) = G.f 0 (B e) (vertex e 0) := by
  have eq : d (scalar Y) 0 b = ∑ i, times p (u i) (a i) := by
    funext e
    rw [d_zero, Finset.sum_apply]
    change b (vertex e 1) - b (vertex e 0) = _
    rw [t]
    have z := congrFun (r (p.app _ e)) (vertex e 0)
    rw [Finset.sum_apply] at z
    exact z
  refine ⟨fixed G F H b u a eq, fun e => ?_⟩
  have c := congrFun (G.chain 0 b) e
  rw [eq, map_sum, Finset.sum_apply, d_zero] at c
  have z := congrFun (congrArg (G.f 0) (r e)) (vertex e 0)
  rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply] at z
  simp_rw [map_smul] at z
  refine sub_left_injective (c.symm.trans (Eq.trans ?_ z.symm))
  exact Finset.sum_congr rfl fun i _ => congrFun (map_times G (u i) (a i)) e

def productAt (u v : V) (y : Cell Y 0) : ℝ := ev F y u * ev F y v

omit [FiniteDimensional ℝ V] in
lemma product_expand {I : Type} [Fintype I] (β : Module.Basis I ℝ V) (u v : V) :
    productAt F u v = ∑ ij : I × I,
      (β.repr u ij.1 * β.repr v ij.2) • productAt F (β ij.1) (β ij.2) := by
  funext y
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  have aux (x : V) : ev F y x = ∑ i, β.repr x i * ev F y (β i) := by
    conv_lhs => rw [← β.sum_repr x, map_sum]
    simp [map_smul]
  unfold productAt
  rw [aux u, aux v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def mult (x : Cell X 0) (u v : V) : V := G.f 0 (productAt F u v) x
def oneAt (x : Cell X 0) : V := G.f 0 (fun _ => 1) x

lemma product_lift (H : Retracts G F) (u v : V) :
    F.f 0 (G.f 0 (productAt F u v)) = productAt F u v ∧
      ∀ e : Cell X 1, A.tr e 0 1 (mult F G (vertex e 1) u v) =
        mult F G (vertex e 0) (A.tr e 0 1 u) (A.tr e 0 1 v) := by
  let β := Module.finBasis ℝ V
  let c (u v : V) (ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V)) :=
    β.repr u ij.1 * β.repr v ij.2
  refine descend F G H (productAt F u v)
    (fun e => productAt F (A.tr e 0 1 u) (A.tr e 0 1 v)) ?_
    (fun ij => productAt F (β ij.1) (β ij.2))
    (fun ij e => c (A.tr e 0 1 u) (A.tr e 0 1 v) ij - c u v ij) ?_
  · intro e
    unfold productAt
    rw [ev_edge, ev_edge F e v]
  · intro e
    rw [product_expand F β (A.tr e 0 1 u) (A.tr e 0 1 v), product_expand F β u v,
      ← Finset.sum_sub_distrib]
    simp only [sub_smul, c]

omit [FiniteDimensional ℝ V] in
lemma unit_lift (H : Retracts G F) :
    F.f 0 (G.f 0 (fun _ => 1)) = (fun _ => 1) ∧
      ∀ e : Cell X 1, A.tr e 0 1 (oneAt G (vertex e 1)) = oneAt G (vertex e 0) := by
  exact descend F G H (fun _ => 1) (fun _ _ => 1) (fun _ => rfl)
    (I := Unit) (fun _ _ => 0) (fun _ _ => 0) (by intro e; simp)

lemma pointwise (y : Cell Y 0) (b : Cell X 0 → V) :
    F.f 0 b y = ev F y (b (p.app _ y)) := by
  rw [at_simplex, vertex_zero]

def characters (x : Cell X 0) : Set (V →ₗ[ℝ] ℝ) :=
  {w | w (oneAt G x) = 1 ∧ ∀ u v, w (mult F G x u v) = w u * w v}

lemma eval_mem (H : Retracts G F) (y : Cell Y 0) :
    ev F y ∈ characters F G (p.app _ y) := by
  constructor
  · unfold oneAt
    rw [← pointwise, (unit_lift F G H).1]
  · intro u v
    unfold mult
    rw [← pointwise, (product_lift F G H u v).1]
    rfl

lemma char_inj (H : Retracts F G) (H' : Retracts G F) (x : Cell X 0) :
    Function.Injective (fun v : V => fun w : characters F G x => w.val v) := by
  classical
  intro u v he
  let a : Cell X 0 → ℝ := fun t => if t = x then 1 else 0
  have eq : (fun y => a (p.app _ y) • F.f 0 (fun _ => u) y) =
      (fun y => a (p.app _ y) • F.f 0 (fun _ => v) y) := by
    funext y
    by_cases h : p.app _ y = x
    · have hw := eval_mem F G H' y
      rw [h] at hw
      exact congrArg (a (p.app _ y) • ·) (congrFun he ⟨ev F y, hw⟩)
    · simp [a, h]
  rw [← map_mask, ← map_mask] at eq
  have e := congrArg (G.f 0) eq
  rw [left_id F G H, left_id F G H] at e
  simpa [a] using congrFun e x

lemma char_tr (H : Retracts G F) (e : Cell X 1) (w : V →ₗ[ℝ] ℝ) :
    w ∈ characters F G (vertex e 0) ↔
      w.comp (A.tr e 0 1).toLinearMap ∈ characters F G (vertex e 1) := by
  simp only [characters, Set.mem_ofPred_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (unit_lift F G H).2 e, fun u v => (product_lift F G H u v).2 e]
  constructor
  · exact fun h => ⟨h.1, fun u v => h.2 _ _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u v => ?_⟩
    obtain ⟨u, rfl⟩ := (A.tr e 0 1).surjective u
    obtain ⟨v, rfl⟩ := (A.tr e 0 1).surjective v
    exact h2 _ _

omit [FiniteDimensional ℝ V] in
/-- 有限个不同的乘法线性泛函可以用乘积逐个分离。 -/
lemma interpolate (x : Cell X 0) (w : characters F G x) (s : Finset (characters F G x)) :
    ∃ v : V, w.val v = 1 ∧ ∀ t ∈ s, t ≠ w → t.val v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨oneAt G x, w.property.1, by simp⟩
  | @insert t s _ ih =>
    obtain ⟨v, hv, hz⟩ := ih
    by_cases eq : t = w
    · subst t
      exact ⟨v, hv, by
        intro j hj h
        exact hz j ((Finset.mem_insert.mp hj).resolve_left h) h⟩
    have hne : ∃ u : V, w.val u ≠ t.val u := by
      by_contra! h
      exact eq (Subtype.ext (LinearMap.ext fun u => (h u).symm))
    obtain ⟨u, hu⟩ := hne
    let z := (w.val u - t.val u)⁻¹ • (u - t.val u • oneAt G x)
    have wz : w.val z = 1 := by
      simp [z, map_smul, w.property.1, inv_mul_cancel₀ (sub_ne_zero.mpr hu)]
    have tz : t.val z = 0 := by simp [z, map_smul, t.property.1]
    refine ⟨mult F G x v z, by rw [w.property.2, hv, wz, one_mul], ?_⟩
    intro j hj h
    rw [j.property.2]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [tz, mul_zero]
    · rw [hz j hj h, zero_mul]

lemma char_surj (x : Cell X 0) :
    Function.Surjective (fun v : V => fun w : characters F G x => w.val v) := by
  classical
  have li : LinearIndependent ℝ (fun w : characters F G x => w.val) := by
    rw [linearIndependent_iff']
    intro s g h i hi
    obtain ⟨v, hv, hz⟩ := interpolate F G x i s
    have e := LinearMap.congr_fun h v
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi] at e
    · simpa [hv] using e
    · intro j hj he
      simp [hz j hj he]
  let : Finite (characters F G x) := li.finite
  let := Fintype.ofFinite (characters F G x)
  choose v h using fun w => interpolate F G x w Finset.univ
  intro b
  refine ⟨∑ i, b i • v i, ?_⟩
  funext w
  change w.val (∑ i, b i • v i) = b w
  rw [map_sum, Finset.sum_eq_single w]
  · simp [(h w).1]
  · intro i _ hi
    simp [(h i).2 w (Finset.mem_univ _) (Ne.symm hi)]
  · simp

lemma necessary (A : Flat X V) (h : Realized A) : Permutation A := by
  obtain ⟨Y, p, F, G, h, h'⟩ := h
  exact ⟨characters F G, fun x => ⟨char_inj F G h h' x, char_surj F G x⟩, char_tr F G h'⟩

end Necessary

section Covering
open ConcreteCategory

structure Frame (A : Flat X V) where
  B : Cell X 0 → Set (V →ₗ[ℝ] ℝ)
  coord : ∀ x, Function.Bijective (fun v : V => fun w : B x => w.val v)
  edge : ∀ (e : Cell X 1) (w : V →ₗ[ℝ] ℝ),
    w ∈ B (vertex e 0) ↔ w.comp (A.tr e 0 1).toLinearMap ∈ B (vertex e 1)

variable {A : Flat X V} (D : Frame A)

abbrev Lifted (n : ℕ) :=
  {a : Cell X n × (V →ₗ[ℝ] ℝ) // a.2 ∈ D.B (vertex a.1 0)}

lemma lift_mem (s : Lifted D n) (i : Fin (n+1)) :
    s.val.2.comp (A.tr s.val.1 0 i).toLinearMap ∈ D.B (vertex s.val.1 i) := by
  let f := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  have h := D.edge (cut f s.val.1) s.val.2
  rw [vertex_cut, vertex_cut, A.res] at h
  exact h.mp s.property

def restrictLift (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Lifted D n) : Lifted D m :=
  ⟨(cut f s.val.1, s.val.2.comp (A.tr s.val.1 0 (f.toOrderHom 0)).toLinearMap), by
    change _ ∈ D.B (vertex (cut f s.val.1) 0)
    rw [vertex_cut]
    exact lift_mem D s _⟩

lemma restrict_id (s : Lifted D n) : restrictLift D (𝟙 ⦋n⦌) s = s := by
  apply Subtype.ext
  apply Prod.ext
  · change cut (𝟙 ⦋n⦌) s.val.1 = s.val.1
    simp [cut]
  · apply LinearMap.ext
    intro v
    change s.val.2 (A.tr s.val.1 0 0 v) = _
    rw [A.refl]

lemma restrict_comp {k : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (s : Lifted D n) :
    restrictLift D (f ≫ g) s = restrictLift D f (restrictLift D g s) := by
  apply Subtype.ext
  apply Prod.ext
  · change cut (f ≫ g) s.val.1 = cut f (cut g s.val.1)
    unfold cut
    rw [← Functor.map_comp_apply]
    rfl
  · apply LinearMap.ext
    intro v
    change s.val.2 (A.tr s.val.1 0 (g.toOrderHom (f.toOrderHom 0)) v) =
      s.val.2 (A.tr s.val.1 0 (g.toOrderHom 0) (A.tr (cut g s.val.1) 0 (f.toOrderHom 0) v))
    rw [A.res, A.comp]

/-- 每个单形的提升由首顶点上的一张覆盖片唯一指定。 -/
abbrev cover : SSet.{0} where
  obj j := Lifted D j.unop.len
  map f := ↾(restrictLift D f.unop)
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro s
    exact restrict_id D s
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact restrict_comp D g.unop f.unop s

def projection : cover D ⟶ X where
  app _ := ↾fun s => s.val.1
  naturality _ _ _ := by rfl

def readSheet (n : ℕ) : (Cell X n → V) →ₗ[ℝ] (Cell (cover D) n → ℝ) where
  toFun b := fun s : Lifted D n => s.val.2 (b s.val.1)
  map_add' b c := by
    funext s
    exact map_add s.val.2 (b s.val.1) (c s.val.1)
  map_smul' r b := by
    funext s
    exact map_smul s.val.2 r (b s.val.1)

lemma read_bij (n : ℕ) : Function.Bijective (readSheet D n) := by
  constructor
  · intro b c h
    funext s
    apply (D.coord (vertex s 0)).1
    funext w
    exact congrFun h (show Lifted D n from ⟨(s, w.val), w.property⟩)
  · intro c
    have h (s : Cell X n) := (D.coord (vertex s 0)).2
      (fun w => c (show Lifted D n from ⟨(s, w.val), w.property⟩))
    choose b hb using h
    refine ⟨b, ?_⟩
    funext s
    exact congrFun (hb s.val.1) ⟨s.val.2, s.property⟩

lemma read_cut (f : ⦋m⦌ ⟶ ⦋n⦌) (b : Cell X m → V) (s : Lifted D n) :
    readSheet D m b (cut (X := cover D) f s) =
      s.val.2 (A.tr s.val.1 0 (f.toOrderHom 0) (b (cut f s.val.1))) := rfl

lemma read_chain (n : ℕ) (b : Cell X n → V) :
    readSheet D (n+1) (d A n b) = d (scalar (cover D)) n (readSheet D n b) := by
  funext s
  change s.val.2 (d A n b s.val.1) =
    readSheet D n b (cut (X := cover D) (SimplexCategory.δ 0) s) +
    ∑ i : Fin (n+1), (-1 : ℝ) ^ (i.val + 1) •
      readSheet D n b (cut (X := cover D) (SimplexCategory.δ i.succ) s)
  unfold d
  rw [map_add, map_sum, read_cut D (SimplexCategory.δ 0) b s]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (SimplexCategory.δ i.succ).toOrderHom 0 = 0 :=
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)
    rw [map_smul, read_cut D (SimplexCategory.δ i.succ) b s, hi, A.refl]

lemma read_act (n m : ℕ) (b : Cell X n → V) (a : Cell X m → ℝ) :
    readSheet D (n+m) (cup (𝟙 X) n m b a) = cup (projection D) n m (readSheet D n b) a := by
  funext s
  change s.val.2 (a (cut (back n m) s.val.1) • b (cut (front n m) s.val.1)) =
    a (cut (back n m) s.val.1) • readSheet D n b (cut (X := cover D) (front n m) s)
  have hz : (front n m).toOrderHom 0 = 0 := rfl
  rw [map_smul, read_cut D (front n m) b s, hz, A.refl]

def forward : DGMap (𝟙 X) A (projection D) (scalar (cover D)) where
  f := readSheet D
  chain := read_chain D
  act := read_act D

end Covering

lemma stationary (p : Y ⟶ X) (L : Flat Y V) (q : Z ⟶ X) (K : Flat Z W)
    (f : ∀ n, (Cell Y n → V) → (Cell Z n → W)) : Homotopic p L q K f f := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intro n m b a
    funext s
    simp [cup]
  · intro b
    simp
  · intro n b
    funext s
    simp [d]

lemma strict_retract (F : DGMap p L q K) (G : DGMap q K p L)
    (h : ∀ n b, G.f n (F.f n b) = b) : Retracts F G := by
  have e : (fun n b => G.f n (F.f n b)) = (fun _ b => b) := funext fun n => funext (h n)
  unfold Retracts
  rw [e]
  exact stationary _ _ _ _ _

lemma invert (F : DGMap p L q K) (h : ∀ n, Function.Bijective (F.f n)) :
    ∃ G : DGMap q K p L, Retracts F G ∧ Retracts G F := by
  let g := fun n => (LinearEquiv.ofBijective (F.f n) (h n)).symm.toLinearMap
  have fg (n) (b) : F.f n (g n b) = b :=
    (LinearEquiv.ofBijective (F.f n) (h n)).apply_symm_apply b
  have gf (n) (b) : g n (F.f n b) = b :=
    (LinearEquiv.ofBijective (F.f n) (h n)).symm_apply_apply b
  let G : DGMap q K p L := {
    f := g
    chain := by
      intro n b
      apply (h _).1
      rw [fg, F.chain, fg]
    act := by
      intro n m b a
      apply (h _).1
      rw [fg, F.act, fg] }
  exact ⟨G, strict_retract F G gf, strict_retract G F fg⟩

lemma sufficient (A : Flat X V) (h : Permutation A) : Realized A := by
  obtain ⟨B, c, e⟩ := h
  let D : Frame A := ⟨B, c, e⟩
  exact ⟨cover D, projection D, forward D, invert (forward D) (read_bij D)⟩

section ParallelMaps
variable {A : Flat X V} {B : Flat X W}

/-- 平行性可沿任一单形的初始边使用。 -/
lemma parallel_first (u : {u // Parallel A B u}) (s : Cell X (n+1)) (v : V) :
    u.val (vertex s 0) (A.tr s 0 1 v) = B.tr s 0 1 (u.val (vertex s 1) v) := by
  let f := SimplexCategory.mkOfLe (0 : Fin (n+2)) 1 (Fin.zero_le _)
  have h := u.property (cut f s) v
  rw [vertex_cut, vertex_cut, A.res, B.res] at h
  exact h

def onCoeffs (u : {u // Parallel A B u}) (n : ℕ) :
    (Cell X n → V) →ₗ[ℝ] (Cell X n → W) where
  toFun b s := u.val (vertex s 0) (b s)
  map_add' a b := funext fun s => map_add (u.val (vertex s 0)) (a s) (b s)
  map_smul' r a := funext fun s => map_smul (u.val (vertex s 0)) r (a s)

def induce (u : {u // Parallel A B u}) : DGMap (𝟙 X) A (𝟙 X) B where
  f := onCoeffs u
  chain := by
    intro n b
    funext s
    change u.val (vertex s 0) (d A n b s) = d B n (fun t => u.val (vertex t 0) (b t)) s
    dsimp only [d]
    rw [map_add, map_sum, parallel_first, vertex_cut]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (SimplexCategory.δ i.succ).toOrderHom 0 = 0 :=
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)
    rw [map_smul, vertex_cut, hi]
  act := by
    intro n m b a
    funext s
    change u.val (vertex s 0) (a (cut (back n m) s) • b (cut (front n m) s)) =
      a (cut (back n m) s) • u.val (vertex (cut (front n m) s) 0) (b (cut (front n m) s))
    rw [map_smul, vertex_cut]
    rfl

lemma dg_ext (F G : DGMap (𝟙 X) A (𝟙 X) B)
    (h : ∀ n b s, F.f n b s = G.f n b s) : F = G := by
  have he : F.f = G.f := funext fun n => LinearMap.ext fun b => funext (h n b)
  cases F
  cases G
  cases he
  rfl

variable [FiniteDimensional ℝ V]

def homEquiv (A : Flat X V) (B : Flat X W) :
    {u // Parallel A B u} ≃ DGMap (𝟙 X) A (𝟙 X) B where
  toFun := induce
  invFun F := ⟨ev F, transport F⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro v
    change u.val (vertex x 0) v = u.val x v
    rw [vertex_zero]
  right_inv F := by
    apply dg_ext
    intro n b s
    exact (at_simplex F b s).symm

/-- 所有系数上链由零次生成，故次数为负一的右模同伦在此恒为零。 -/
lemma rigid (F G : DGMap (𝟙 X) A (𝟙 X) B) :
    Homotopic (𝟙 X) A (𝟙 X) B (fun n => F.f n) (fun n => G.f n) ↔ F = G := by
  constructor
  · rintro ⟨h, ha, _, h0, _⟩
    have hz (b : Cell X 1 → V) : h 0 b = 0 := by
      rw [expand b, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [times_eq]
      exact ha 0 _ _
    have he : ev F = ev G := by
      funext x
      apply LinearMap.ext
      intro v
      have e := h0 (fun _ => v)
      rw [hz, add_zero] at e
      exact congrFun e x
    apply dg_ext
    intro n b s
    rw [at_simplex F, at_simplex G, he]
  · rintro rfl
    exact stationary _ _ _ _ _

lemma correspondence (A : Flat X V) (B : Flat X W) : Correspondence A B :=
  ⟨⟨homEquiv A B, fun _ _ _ _ => rfl⟩, rigid⟩

end ParallelMaps
end FlatRealization
end

theorem OMA.solution : type_of% @OMA.S_mo_454926_c2.main := by
  intro X V _ _ _ A
  refine ⟨?_, FlatRealization.necessary A, FlatRealization.sufficient A⟩
  intro W _ _ _ B
  exact FlatRealization.correspondence A B
