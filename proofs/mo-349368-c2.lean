import OMAStatements.S_mo_349368_c2

namespace OMA.S_mo_349368_c2

open CategoryTheory AlgebraicTopology Topology Filter
open scoped Topology unitInterval

noncomputable section

section CupConstruction

open Simplicial
open CategoryTheory.Limits

variable {S : SSet.{0}} {R : Type} [Ring R] {n i j : ℕ}

/-- 单形的连续顶点段。 -/
def seg (l m : ℕ) (h : l + m ≤ n) (t : S _⦋n⦌) : S _⦋m⦌ :=
  S.map (SimplexCategory.subinterval l m h).op t

def cob (a : S _⦋n⦌ → R) (t : S _⦋n + 1⦌) : R :=
  ∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val • a (S.δ k t)

lemma splitSum {m l : ℕ} (h : n = m + l) (f : Fin n → R) :
    ∑ k, f k = (∑ k : Fin m, f ⟨k.val, by omega⟩) +
      ∑ k : Fin l, f ⟨m + k.val, by omega⟩ := by
  subst n
  exact Fin.sum_univ_add f

def omitVertex (k l : ℕ) := if l < k then l else l + 1

lemma comp_val {l m p : SimplexCategory} (f : l ⟶ m) (g : m ⟶ p) (r : Fin (l.len+1)) :
    ((f ≫ g).toOrderHom r).val = (g.toOrderHom (f.toOrderHom r)).val := rfl

lemma delta_val {m : ℕ} (k : Fin (m+2)) (r : Fin (m+1)) :
    ((SimplexCategory.δ k).toOrderHom r).val = omitVertex k.val r.val := by
  change (k.succAbove r).val = _
  unfold Fin.succAbove omitVertex
  simp only [Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

lemma seg_val {m : ℕ} (k : ℕ) (h : k+m ≤ n) (r : Fin (m+1)) :
    ((SimplexCategory.subinterval k m h).toOrderHom r).val = r.val + k := rfl

lemma seg_face_left (t : S _⦋i + j + 1⦌) (k : Fin (i + 1)) :
    seg 0 i (by omega) (S.δ ⟨k.val, by omega⟩ t) =
        S.δ k.castSucc (seg 0 (i + 1) (by omega) t) ∧
    seg i j le_rfl (S.δ ⟨k.val, by omega⟩ t) = seg (i + 1) j (by omega) t := by
  constructor
  all_goals
    unfold seg CategoryTheory.SimplicialObject.δ
    simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← op_comp]
    congr 4
    ext r
    simp only [comp_val, delta_val, seg_val]
  · change Fin (i+1) at r
    change omitVertex k.val (r.val+0) = omitVertex k.val r.val + 0
    simp
  · change Fin (j+1) at r
    unfold omitVertex
    split <;> omega

lemma seg_face_right (t : S _⦋i + j + 1⦌) (k : Fin (j + 1)) :
    seg 0 i (by omega) (S.δ ⟨i + 1 + k.val, by omega⟩ t) = seg 0 i (by omega) t ∧
    seg i j le_rfl (S.δ ⟨i + 1 + k.val, by omega⟩ t) =
      S.δ k.succ (seg i (j + 1) le_rfl t) := by
  constructor
  all_goals
    unfold seg CategoryTheory.SimplicialObject.δ
    simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← op_comp]
    congr 4
    ext r
    simp only [comp_val, delta_val, seg_val]
  · change Fin (i+1) at r
    unfold omitVertex
    split <;> omega
  · change Fin (j+1) at r
    change omitVertex (i+1+k.val) (r.val+i) = omitVertex (k.val+1) r.val + i
    unfold omitVertex
    split_ifs <;> omega

lemma seg_middle (t : S _⦋i + j + 1⦌) :
    S.δ (Fin.last (i + 1)) (seg 0 (i + 1) (by omega) t) = seg 0 i (by omega) t ∧
    S.δ 0 (seg i (j + 1) le_rfl t) = seg (i + 1) j (by omega) t := by
  constructor
  all_goals
    unfold seg CategoryTheory.SimplicialObject.δ
    simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← op_comp]
    congr 4
    ext r
    simp only [comp_val, delta_val, seg_val]
  · change Fin (i+1) at r
    change omitVertex (i+1) r.val + 0 = r.val+0
    unfold omitVertex
    split <;> omega
  · change Fin (j+1) at r
    change omitVertex 0 r.val + i = r.val + (i+1)
    unfold omitVertex
    split <;> omega

/-- 整数链复形上同态的取值与交错面算子。 -/
abbrev Lin (S : SSet.{0}) (R : Type) [Ring R] (n : ℕ) :=
  (ZChain S).X n ⟶ AddCommGrpCat.of R

def evalLin : Lin S R n →+ (S _⦋n⦌ → R) :=
  AddMonoidHom.mk' (fun u t => (S.ιChainComplex (R := AddCommGrpCat.of ℤ) t ≫ u) (1 : ℤ))
    (by intro u v; funext t; rfl)

def lin (a : S _⦋n⦌ → R) : Lin S R n :=
  Sigma.desc (fun t => AddCommGrpCat.ofHom (zmultiplesHom R (a t)))

lemma eval_lin (a : S _⦋n⦌ → R) : evalLin (lin a) = a := by
  funext t
  change (S.ιChainComplex t ≫ lin a) (1 : ℤ) = a t
  let b (s : S _⦋n⦌) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of R :=
    AddCommGrpCat.ofHom (zmultiplesHom R (a s))
  have e : S.ιChainComplex t ≫ lin a = b t := Sigma.ι_desc b t
  rw [e]
  change (1 : ℤ) • a t = a t
  exact one_smul ℤ _

lemma eval_inj : Function.Injective (evalLin (S := S) (R := R) (n := n)) := by
  intro u v e
  apply SSet.chainComplex_hom_ext
  intro t
  apply ConcreteCategory.hom_injective
  exact AddMonoidHom.ext_int (congrFun e t)

lemma eval_cob (u : Lin S R n) :
    evalLin ((ZChain S).d (n+1) n ≫ u) = cob (evalLin u) := by
  funext t
  let ev : (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of R) →+ R :=
    AddMonoidHom.mk' (fun f => f (1 : ℤ)) (by intro f g; rfl)
  change ev (S.ιChainComplex t ≫ (ZChain S).d (n+1) n ≫ u) = _
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, map_sum, map_zsmul]
  rfl

lemma closed (a : Cocycle R n S) : cob (value a) = 0 := by
  let e := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n (AddCommGrpCat.of R)).hom
  change cob (evalLin (a.f n ≫ e)) = 0
  rw [← eval_cob, ← Category.assoc, ← a.comm, HomologicalComplex.single_obj_d,
    Limits.comp_zero, Limits.zero_comp, map_zero]

lemma to_cocycle (a : S _⦋n⦌ → R) (ha : cob a = 0) :
    ∃ A : Cocycle R n S, value A = a := by
  have hz : ∀ k, (ComplexShape.down ℕ).Rel k n → (ZChain S).d k n ≫ lin a = 0 := by
    intro k hk
    change n + 1 = k at hk
    subst k
    apply eval_inj
    rw [eval_cob, eval_lin, ha, map_zero]
  refine ⟨HomologicalComplex.mkHomToSingle (lin a) hz, ?_⟩
  unfold value
  rw [HomologicalComplex.mkHomToSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact eval_lin a

/-- 前后两段的交界项符号相反，合并后得到分次 Leibniz 公式。 -/
lemma cob_aw (a : S _⦋i⦌ → R) (b : S _⦋j⦌ → R) (t : S _⦋i + j + 1⦌) :
    cob (aw a b) t =
      cob a (seg 0 (i+1) (by omega) t) * b (seg (i+1) j (by omega) t) +
      (-1 : ℤ)^i • (a (seg 0 i (by omega) t) * cob b (seg i (j+1) le_rfl t)) := by
  let L (k : Fin (i+2)) := (-1 : ℤ)^k.val •
    (a (S.δ k (seg 0 (i+1) (by omega) t)) * b (seg (i+1) j (by omega) t))
  let M (k : Fin (j+2)) := (-1 : ℤ)^(i + k.val) •
    (a (seg 0 i (by omega) t) * b (S.δ k (seg i (j+1) le_rfl t)))
  have hl (k : Fin (i+1)) : aw a b (S.δ ⟨k.val, by omega⟩ t) =
      a (S.δ k.castSucc (seg 0 (i+1) (by omega) t)) * b (seg (i+1) j (by omega) t) := by
    exact congrArg₂ (fun x y => a x * b y) (seg_face_left t k).1 (seg_face_left t k).2
  have hr (k : Fin (j+1)) : aw a b (S.δ ⟨i+1+k.val, by omega⟩ t) =
      a (seg 0 i (by omega) t) * b (S.δ k.succ (seg i (j+1) le_rfl t)) := by
    exact congrArg₂ (fun x y => a x * b y) (seg_face_right t k).1 (seg_face_right t k).2
  have cancel : L (Fin.last (i+1)) + M 0 = 0 := by
    dsimp only [L, M, Fin.val_last, Fin.val_zero]
    rw [(seg_middle t).1, (seg_middle t).2, pow_succ (-1 : ℤ) i, mul_neg_one,
      neg_smul]
    exact neg_add_cancel _
  calc
    _ = (∑ k : Fin (i+1), L k.castSucc) + ∑ k : Fin (j+1), M k.succ := by
      unfold cob
      rw [splitSum (m := i+1) (l := j+1) (by omega)]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro k _
        rw [hl]
        rfl
      · apply Finset.sum_congr rfl
        intro k _
        rw [hr]
        dsimp only [M, Fin.val_succ]
        rw [show i + 1 + k.val = i + (k.val + 1) by omega]
    _ = (∑ k, L k) + ∑ k, M k := by
      rw [Fin.sum_univ_castSucc L, Fin.sum_univ_succ M, ← add_assoc,
        add_assoc _ (L _) _, cancel, add_zero]
    _ = _ := by
      unfold cob
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
        mul_smul_comm, smul_smul, L, M, pow_add]

lemma aw_closed (a : Cocycle R i S) (b : Cocycle R j S) :
    cob (aw (value a) (value b)) = 0 := by
  funext t
  rw [cob_aw, closed, closed]
  simp

lemma cup_exists {Y : Type} [TopologicalSpace Y] (a : H R i Y) (b : H R j Y) :
    ∃ z, Cup a b z := by
  obtain ⟨A, rfl⟩ : ∃ A : Cocycle R i (singular Y), cohomClass A = a :=
    ⟨Quot.out a, Quot.out_eq a⟩
  obtain ⟨B, rfl⟩ : ∃ B : Cocycle R j (singular Y), cohomClass B = b :=
    ⟨Quot.out b, Quot.out_eq b⟩
  obtain ⟨D, hd⟩ := to_cocycle _ (aw_closed A B)
  exact ⟨cohomClass D, A, B, D, rfl, rfl, rfl, hd⟩

/-- 上边缘，在零次只有零。 -/
def Boundary {m : ℕ} : (S _⦋m⦌ → R) → Prop :=
  Nat.casesOn (motive := fun k => (S _⦋k⦌ → R) → Prop) m (fun a => a = 0)
    (fun k a => ∃ b : S _⦋k⦌ → R, cob b = a)

lemma bound_of_homotopy {a b : Cocycle R n S} (F : Homotopy a b) :
    Boundary (value a - value b) := by
  let e := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n (AddCommGrpCat.of R)).hom
  have h : a.f n - b.f n = (ZChain S).d n (n-1) ≫ F.hom (n-1) n := by
    have h := F.comm n
    rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      HomologicalComplex.single_obj_d, comp_zero, add_zero] at h
    exact sub_eq_iff_eq_add.mpr h
  change Boundary (evalLin (a.f n ≫ e) - evalLin (b.f n ≫ e))
  rw [← map_sub, ← Preadditive.sub_comp, h, Category.assoc]
  cases n with
  | zero =>
    change evalLin ((ZChain S).d 0 0 ≫ _) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), zero_comp, map_zero]
  | succ n =>
    exact ⟨evalLin (F.hom n (n+1) ≫ e), (eval_cob _).symm⟩

lemma class_eq_of_bound {Y : Type} [TopologicalSpace Y]
    {a b : Cocycle R n (singular Y)} (h : Boundary (value a - value b)) :
    cohomClass a = cohomClass b := by
  let S := singular Y
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n (AddCommGrpCat.of R)
  have hu : ∃ u : Lin S R (n-1), (ZChain S).d n (n-1) ≫ u = (a.f n - b.f n) ≫ e.hom := by
    have hh : Boundary (evalLin ((a.f n - b.f n) ≫ e.hom)) := by
      rw [Preadditive.sub_comp, map_sub]
      exact h
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [comp_zero]
      exact eval_inj ((map_zero evalLin).trans (Eq.symm hh))
    | succ n =>
      obtain ⟨u, hu⟩ := hh
      refine ⟨lin u, ?_⟩
      apply eval_inj
      exact (eval_cob (lin u)).trans ((congrArg cob (eval_lin u)).trans hu)
  obtain ⟨u, hu⟩ := hu
  let D := Concentrated R n
  let K : ∀ i j, (ZChain S).X i ⟶ D.X j := fun i j =>
    if h : (i = n-1 ∧ j = n) ∧ (ComplexShape.down ℕ).Rel j i then
      ((ZChain S).XIsoOfEq h.1.1).hom ≫ u ≫ e.inv ≫ (D.XIsoOfEq h.1.2).inv
    else 0
  have hd : dNext n K = a.f n - b.f n := by
    rw [dNext_nat]
    by_cases hn : (ComplexShape.down ℕ).Rel n (n-1)
    · have hk : K (n-1) n = u ≫ e.inv := by
        unfold K
        rw [dif_pos ⟨⟨rfl, rfl⟩, hn⟩]
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.id_comp]
        change u ≫ e.inv ≫ 𝟙 _ = _
        rw [Category.comp_id]
      rw [hk, ← Category.assoc, hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [HomologicalComplex.shape _ _ _ hn, zero_comp] at hu ⊢
      exact (cancel_mono e.hom).mp (by rw [zero_comp, ← hu])
  apply HomotopyCategory.eq_of_homotopy a b
  refine ⟨K, ?_, ?_⟩
  · intro i j hn
    exact dif_neg (fun h => hn h.2)
  · intro k
    by_cases hk : k = n
    · subst k
      rw [hd, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
        HomologicalComplex.single_obj_d, comp_zero, add_zero, sub_add_cancel]
    · exact (HomologicalComplex.isZero_single_obj_X _ n _ k hk).eq_of_tgt _ _

lemma bound_zero : Boundary (0 : S _⦋n⦌ → R) := by
  cases n with
  | zero => exact rfl
  | succ n =>
    refine ⟨0, ?_⟩
    funext t
    simp [cob]

lemma bound_add {a b : S _⦋n⦌ → R} (ha : Boundary a) (hb : Boundary b) :
    Boundary (a + b) := by
  cases n with
  | zero =>
    change a = 0 at ha
    change b = 0 at hb
    rw [ha, hb, add_zero]
    exact bound_zero
  | succ n =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    refine ⟨x + y, ?_⟩
    funext t
    simp [cob, smul_add, Finset.sum_add_distrib]

lemma bound_left {a : S _⦋i⦌ → R} {b : S _⦋j⦌ → R}
    (ha : Boundary a) (hb : cob b = 0) : Boundary (aw a b) := by
  cases i with
  | zero =>
    change a = 0 at ha
    have e : aw a b = 0 := by funext t; simp [aw, ha]
    rw [e]
    exact bound_zero
  | succ i =>
    obtain ⟨u, hu⟩ := ha
    have aux (m : ℕ) (hm : i+j+1 = m) :
        Boundary (fun t : S _⦋m⦌ =>
          a (seg 0 (i+1) (by omega) t) * b (seg (i+1) j (by omega) t)) := by
      subst m
      refine ⟨aw u b, ?_⟩
      funext t
      rw [cob_aw, hu, hb]
      simp
    exact aux (i+1+j) (by omega)

lemma bound_right {a : S _⦋i⦌ → R} {b : S _⦋j⦌ → R}
    (ha : cob a = 0) (hb : Boundary b) : Boundary (aw a b) := by
  cases j with
  | zero =>
    change b = 0 at hb
    have e : aw a b = 0 := by funext t; simp [aw, hb]
    rw [e]
    exact bound_zero
  | succ j =>
    obtain ⟨u, hu⟩ := hb
    refine ⟨(-1 : ℤ)^i • aw a u, ?_⟩
    funext t
    have step : cob ((-1 : ℤ)^i • aw a u) t = (-1 : ℤ)^i • cob (aw a u) t := by
      unfold cob
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Pi.smul_apply, smul_smul]
      rw [mul_comm]
    rw [step, cob_aw, ha, hu, Pi.zero_apply, zero_mul, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    rfl

lemma cup_unique {Y : Type} [TopologicalSpace Y] {a : H R i Y} {b : H R j Y}
    {z w : H R (i+j) Y} (hz : Cup a b z) (hw : Cup a b w) : z = w := by
  obtain ⟨A, B, C, rfl, rfl, rfl, hc⟩ := hz
  obtain ⟨D, E, F, hd, he, rfl, hf⟩ := hw
  have h₁ := bound_of_homotopy (HomotopyCategory.homotopyOfEq A D hd.symm)
  have h₂ := bound_of_homotopy (HomotopyCategory.homotopyOfEq B E he.symm)
  apply class_eq_of_bound
  rw [hc, hf]
  have eq : aw (value A) (value B) - aw (value D) (value E) =
      aw (value A - value D) (value B) + aw (value D) (value B - value E) := by
    funext t
    simp only [Pi.sub_apply, Pi.add_apply, aw, sub_mul, mul_sub]
    abel
  rw [eq]
  exact bound_add (bound_left h₁ (closed B)) (bound_right (closed D) h₂)


end CupConstruction

section Cohomology

variable {R : Type} [Ring R] {n : ℕ} {Y Z W : Type}
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

lemma pull_comp (f : C(Y, Z)) (k : C(Z, W)) (a : H R n W) :
    pull f (pull k a) = pull (k.comp f) a := by
  unfold pull
  rw [TopCat.ofHom_comp, chains.map_comp]
  exact (Category.assoc _ _ _).symm

lemma pull_id (a : H R n Y) : pull (ContinuousMap.id Y) a = a := by
  unfold pull
  rw [TopCat.ofHom_id, chains.map_id]
  exact Category.id_comp _

lemma pull_homotopy {f k : C(Y, Z)} (F : f.Homotopy k) (a : H R n Z) :
    pull f a = pull k a := by
  have h : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom k) := F
  have eq : chains.map (TopCat.ofHom f) = chains.map (TopCat.ofHom k) :=
    HomotopyCategory.eq_of_homotopy _ _
      (TopCat.Homotopy.singularChainComplexFunctorObjMap h (AddCommGrpCat.of ℤ))
  unfold pull
  rw [eq]

open Simplicial

lemma value_precomp {S T : SSet.{0}} (f : S ⟶ T) (a : Cocycle R n T) (τ : S _⦋n⦌) :
    value (SSet.chainComplexMap f (AddCommGrpCat.of ℤ) ≫ a) τ =
      value a (f.app _ τ) := by
  unfold value
  rw [HomologicalComplex.comp_f, Category.assoc, SSet.ι_chainComplexMap_f_assoc]

lemma pull_class (f : C(Y, Z)) (a : Cocycle R n (singular Z)) :
    pull f (cohomClass a) = cohomClass
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ) ≫ a) := by
  unfold pull cohomClass
  exact ((HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)).map_comp
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ)) a).symm

lemma Cup.pullback {i j : ℕ} {a : H R i Z} {b : H R j Z} {z : H R (i + j) Z}
    (h : Cup a b z) (f : C(Y, Z)) : Cup (pull f a) (pull f b) (pull f z) := by
  obtain ⟨A, B, D, rfl, rfl, rfl, hd⟩ := h
  refine ⟨_, _, _, (pull_class f A).symm, (pull_class f B).symm, (pull_class f D).symm, ?_⟩
  funext τ
  rw [value_precomp, hd]
  unfold aw
  rw [value_precomp, value_precomp, NatTrans.naturality_apply, NatTrans.naturality_apply]

end Cohomology

variable {G X E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

omit [ContinuousSMul G E] in
/-- 用局部等变坐标证明同一条轨道上两点之间的群元素连续依赖于参数。 -/
lemma division {Y : Type} [TopologicalSpace Y] (hE : NumerablePrincipal G E)
    (u v : C(Y, E)) (hs : ∀ y, proj G (v y) = proj G (u y)) :
    ∃ d : C(Y, G), ∀ y, d y • u y = v y := by
  have hex : ∀ y, ∃ g : G, g • u y = v y := fun y => Quotient.exact (hs y)
  choose d hd using hex
  refine ⟨⟨d, ?_⟩, hd⟩
  obtain ⟨_, ι, w, hinv, _, cover, coord⟩ := hE
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨i, hi⟩ := cover (u y)
  obtain ⟨a, ha, he⟩ := coord i
  have ho : IsOpen {e | w i e ≠ 0} := isOpen_ne_fun (w i).continuous continuous_const
  have hv : w i (v y) ≠ 0 := by rw [← hd y, hinv]; exact hi
  have h₁ : ContinuousAt (fun z => a (u z)) y :=
    (ha.continuousAt (ho.mem_nhds hi)).comp u.continuous.continuousAt
  have h₂ : ContinuousAt (fun z => a (v z)) y :=
    (ha.continuousAt (ho.mem_nhds hv)).comp v.continuous.continuousAt
  refine (h₂.mul h₁.inv).congr ?_
  filter_upwards [u.continuous.continuousAt (ho.mem_nhds hi)] with z hz
  change a (v z) * (a (u z))⁻¹ = d z
  rw [← hd z, he (d z) (u z) hz, mul_inv_cancel_right]

omit [ContinuousSMul G E] in
/-- 拉回到 X × E 后，借助该群元素把 x 调整到 f 的指定纤维中。 -/
lemma classifies_onBase (hE : NumerablePrincipal G E) (f : C(X, E))
    (hf : Equivariant G f) : Classifies G X E (onBase G f hf) := by
  let B : Set (Base G X × E) := {z | onBase G f hf z.1 = proj G z.2}
  let Φ : X → B := fun x => ⟨(proj G x, f x), rfl⟩
  refine ⟨f, hf, fun _ => rfl, isHomeomorph_iff_isQuotientMap_injective.mpr ?_⟩
  change IsQuotientMap Φ ∧ Function.Injective Φ
  constructor
  · let r := Prod.map (proj G : C(X, Base G X)) (id : E → E)
    let Y := ↥(r ⁻¹' B)
    let x : C(Y, X) := ⟨fun z => z.val.1, continuous_subtype_val.fst⟩
    let e : C(Y, E) := ⟨fun z => z.val.2, continuous_subtype_val.snd⟩
    obtain ⟨d, hd⟩ := division hE (f.comp x) e (fun z => Eq.symm z.property)
    have hr : IsOpenQuotientMap r :=
      MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
    have eq : Φ ∘ (fun z : Y => d z • x z) = B.restrictPreimage r := by
      funext z
      apply Subtype.ext
      apply Prod.ext
      · exact Quotient.sound ⟨d z, rfl⟩
      · change f (d z • x z) = e z
        rw [hf, ← hd z]
        rfl
    have hΦ : Continuous Φ :=
      ((proj G).continuous.prodMk f.continuous).subtype_mk _
    apply IsQuotientMap.of_comp (d.continuous.smul x.continuous) hΦ
    change IsQuotientMap (Φ ∘ (fun z : Y => d z • x z))
    rw [eq]
    exact (hr.restrictPreimage B).isQuotientMap
  · intro x y h
    have hb : proj G x = proj G y := congrArg (fun z : B => z.val.1) h
    have he : f x = f y := congrArg (fun z : B => z.val.2) h
    obtain ⟨g, rfl⟩ := Quotient.exact hb
    rw [hf] at he
    have hg : g = 1 := hE.1 (f y) (he.trans (one_smul G (f y)).symm)
    change g • y = y
    rw [hg, one_smul]

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G E] in
lemma principal_prod (hX : NumerablePrincipal G X) :
    NumerablePrincipal G (X × E) := by
  obtain ⟨free, ι, w, inv, fin, cover, gauge⟩ := hX
  refine ⟨fun z _ _ h => free z.1 (congrArg Prod.fst h), ι,
    fun i => (w i).comp ContinuousMap.fst, fun i g z => inv i g z.1,
    fin.preimage_continuous continuous_fst, fun z => cover z.1, ?_⟩
  intro i
  obtain ⟨a, ha, he⟩ := gauge i
  exact ⟨a ∘ Prod.fst, ha.comp continuous_fst.continuousOn (fun _ h => h),
    fun g z h => he g z.1 h⟩

omit [IsTopologicalGroup G] in
/-- 分类映射的提升 f 给出截面 [x] ↦ [x,f(x)]。
在 X × E 上应用万有性，把这个截面与 q 的复合等变地变形到恒等映射。 -/
lemma borel_section (hX : NumerablePrincipal G X) (hE : Universal G E)
    (c : C(Base G X, Base G E)) (hc : Classifies G X E c) :
    ∃ s : C(Base G X, Borel G X E), (q G X E).comp s = ContinuousMap.id _ ∧
      (p G X E).comp s = c ∧ Nonempty ((s.comp (q G X E)).Homotopy (ContinuousMap.id _)) := by
  obtain ⟨f, hf, covers, _⟩ := hc
  let graph : C(X, X × E) := (ContinuousMap.id X).prodMk f
  have hgraph : Equivariant G graph :=
    fun g x => Prod.ext rfl (hf g x)
  let s := onBase G graph hgraph
  refine ⟨s, ?_, ?_, ?_⟩
  · ext z
    exact Quotient.inductionOn z (fun _ => rfl)
  · ext z
    exact Quotient.inductionOn z (fun x => (covers x).symm)
  obtain ⟨F, hF⟩ := (hE.2 (X × E) (principal_prod hX)).2
    (f.comp ContinuousMap.fst) ContinuousMap.snd (fun g z => hf g z.1) (fun _ _ => rfl)
  let D (t : I) : C(X × E, X × E) :=
    ⟨fun z => (z.1, F (t, z)),
      continuous_fst.prodMk (F.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hD (t : I) : Equivariant G (D t) :=
    fun g z => Prod.ext rfl (hF t g z)
  let K : I × Borel G X E → Borel G X E :=
    fun z => onBase G (D z.1) (hD z.1) z.2
  have hK : Continuous K := by
    have hπ : IsOpenQuotientMap (proj G : C(X × E, Borel G X E)) :=
      MulAction.isOpenQuotientMap_quotientMk
    apply (IsOpenQuotientMap.id.prodMap hπ).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : I × (X × E) => proj G (z.2.1, F z))
    exact (proj G).continuous.comp (continuous_snd.fst.prodMk F.continuous)
  refine ⟨⟨⟨K, hK⟩, ?_, ?_⟩⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      change proj G (z.1, F (0, z)) = proj G (z.1, f z.1)
      exact congrArg (fun e : E => proj G (z.1, e)) (F.map_zero_left z)
  · intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      change proj G (z.1, F (1, z)) = proj G z
      exact congrArg (fun e : E => proj G (z.1, e)) (F.map_one_left z)

end
end OMA.S_mo_349368_c2

open OMA.S_mo_349368_c2

theorem OMA.solution : type_of% @OMA.S_mo_349368_c2.main := by
  intro G X E _ _ _ _ _ _ _ _ _ hX hE
  constructor
  · obtain ⟨f, hf⟩ := (hE.2 X hX).1
    exact ⟨onBase G f hf, classifies_onBase hE.1 f hf⟩
  intro c hc R _
  obtain ⟨s, hqs, hps, ⟨F⟩⟩ := borel_section hX hE c hc
  have left (n : ℕ) (x : H R n (Base G X)) : pull s (pull (q G X E) x) = x := by
    rw [pull_comp, hqs, pull_id]
  have right (n : ℕ) (z : H R n (Borel G X E)) : pull (q G X E) (pull s z) = z := by
    rw [pull_comp, pull_homotopy F, pull_id]
  have coeff (n : ℕ) (a : H R n (Base G E)) :
      pull (q G X E) (pull c a) = pull (p G X E) a := by
    rw [← hps, ← pull_comp, right]
  constructor
  · intro n
    exact ⟨⟨Function.LeftInverse.injective (left n),
      Function.RightInverse.surjective (right n)⟩, coeff n⟩
  · let cup {Y : Type} [TopologicalSpace Y] {i j : ℕ} (a : H R i Y) (b : H R j Y) :=
      Classical.choose (cup_exists a b)
    have spec {Y : Type} [TopologicalSpace Y] {i j : ℕ} (a : H R i Y) (b : H R j Y) :
        Cup a b (cup a b) := Classical.choose_spec (cup_exists a b)
    refine ⟨@cup, ?_, ?_⟩
    · intro Y _ i j a b z
      exact ⟨fun h => cup_unique h (spec a b), fun e => e.symm ▸ spec a b⟩
    · intro i j a x
      have e := (spec (pull c a) x).pullback (q G X E)
      rw [coeff] at e
      exact cup_unique e (spec _ _)
