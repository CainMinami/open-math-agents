import OMAStatements.S_mo_462401
import Mathlib
-- Credit: @pankajarm

namespace OMA.X462401
open OMA.S_mo_462401

lemma eqToHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  subst h; exact C.id_comp _

lemma cj {C : SmallCat} {F : ℕ → C.Obj} (t : ∀ n, C.Hom (F n) (F n)) {a b : ℕ} (h : a = b) :
    C.comp (eqToHom (congrArg F h).symm) (C.comp (t b) (eqToHom (congrArg F h))) = t a := by
  subst h
  exact (C.id_comp _).trans (C.comp_id _)

def shiftBy (n : ℕ) (c : ℤ) : ParaMap n n where
  toFun x := x + c
  monotone _ _ h := by omega
  periodic x := by omega

lemma theta_pow_k (k n : ℕ) : endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n := by
  have h : ∀ j : ℕ, endoPow (LambdaK k) n (thetaK k n) j =
      Quotient.mk (cyclicKSetoid k n n) (shiftBy n (j * (n + 1 : ℕ))) := fun j => by
    induction j with
    | zero => exact Quotient.sound ⟨0, fun x => by simp [ParaMap.id, shiftBy]⟩
    | succ j ih =>
      show (LambdaK k).comp _ _ = _
      rw [ih]
      exact Quotient.sound ⟨0, fun x => by
        simp only [ParaMap.comp, ParaMap.theta, shiftBy]; push_cast; ring⟩
  rw [h]
  exact Quotient.sound ⟨-1, fun x => by simp only [shiftBy, ParaMap.id]; push_cast; ring⟩

lemma theta_central (k : ℕ) {m n : ℕ} (f : (LambdaK k).Hom m n) :
    (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m) :=
  Quotient.inductionOn f fun f => Quotient.sound ⟨0, fun x =>
    (f.periodic x).trans (by simp [ParaMap.comp, ParaMap.theta])⟩

def liftF (k : ℕ) (C : SmallCat) (Y : CatFunctor (OpCat (LambdaK k)) C) :
    CatFunctor (OpCat (LambdaK k)) (ActionCat C k) where
  obj (n : ℕ) := ⟨Y.obj n, Y.map (thetaK k n), by
    have h : ∀ j, Y.map (endoPow (LambdaK k) n (thetaK k n) j) =
        endoPow C (Y.obj n) (Y.map (thetaK k n)) j := fun j => by
      induction j with
      | zero => exact Y.map_id n
      | succ j ih =>
        show Y.map ((LambdaK k).comp _ _) = C.comp _ _
        rw [theta_central, ← ih]
        exact Y.map_comp _ _
    rw [← h, theta_pow_k]
    exact Y.map_id n⟩
  map {m n : ℕ} f := ⟨Y.map f, (Y.map_comp (thetaK k n) f).symm.trans
    ((congrArg Y.map (theta_central k f).symm).trans (Y.map_comp f (thetaK k m)))⟩
  map_id n := Subtype.ext (Y.map_id n)
  map_comp g f := Subtype.ext (Y.map_comp g f)

lemma hom00 (f g : Lambda.Hom (0 : ℕ) (0 : ℕ)) : f = g :=
  Quotient.inductionOn₂ f g fun f g => Quotient.sound ⟨g.toFun 0 - f.toFun 0, fun x => by
    have h (p : ParaMap 0 0) : p.toFun x - x = p.toFun 0 := by
      have : Function.Periodic (fun y => p.toFun y - y) 1 := fun y => by
        have := p.periodic y; simp at this ⊢; omega
      simpa using this.int_mul_eq x
    have := h f; have := h g; simp; omega⟩

def cst (m n : ℕ) : DeltaMap m n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
def cH (m n : ℕ) : Lambda.Hom m n := deltaToLambda.map (cst m n)

section part2
variable {C : SmallCat} (X : CatFunctor (OpCat Lambda) C)

lemma right_inv' {n : ℕ} (g : Lambda.Hom (0 : ℕ) n) :
    C.comp (X.map g) (X.map (cH n 0)) = C.id (X.obj (0 : ℕ)) :=
  (X.map_comp _ _).symm.trans ((congrArg X.map (hom00 _ _)).trans (X.map_id _))

variable {X}

lemma left_inv' (hX : IsAllIso X) {n : ℕ} (g : Lambda.Hom (0 : ℕ) n) :
    C.comp (X.map (cH n 0)) (X.map g) = C.id (X.obj n) := by
  obtain ⟨inv, _, h2⟩ := hX (cH n 0)
  rwa [show X.map g = inv by rw [← C.id_comp inv, ← right_inv' X g, C.comp_assoc, h2, C.comp_id]]

lemma key (hX : IsAllIso X) {n : ℕ} (g g' : Lambda.Hom (0 : ℕ) n) : X.map g = X.map g' := by
  rw [← C.comp_id (X.map g), ← left_inv' hX g', ← C.comp_assoc, right_inv', C.id_comp]

lemma tau_id (hX : IsAllIso X) (n : ℕ) : X.map (tauGen n) = C.id (X.obj n) := by
  have e : C.comp (X.map (cH 0 n)) (X.map (tauGen n)) = X.map (cH 0 n) :=
    (X.map_comp _ _).symm.trans (key hX _ _)
  rw [← C.id_comp (X.map (tauGen n)), ← left_inv' hX (cH 0 n), C.comp_assoc, e]

end part2

lemma shift_eq (k : ℕ) [NeZero k] (a b : ℤ) (h : (a : ZMod k) = b) :
    Quotient.mk (cyclicSetoid (k - 1) (k - 1)) (shiftBy (k - 1) a) =
      Quotient.mk _ (shiftBy (k - 1) b) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  exact Quotient.sound ⟨c, fun x => by
    simp only [shiftBy, Nat.sub_add_cancel (NeZero.one_le (n := k))]
    linear_combination hc⟩

def jF (k : ℕ) [NeZero k] : CatFunctor (KLambda k) Lambda where
  obj _ := k - 1
  map f := Quotient.mk (cyclicSetoid (k - 1) (k - 1)) (shiftBy (k - 1) f.shift.val)
  map_id n := Quotient.sound ⟨0, fun x => by simp [shiftBy, ParaMap.id, KLambda]⟩
  map_comp g f := (shift_eq k _ (f.shift.val + g.shift.val) (by simp [KLambda])).trans
    (Quotient.sound ⟨0, fun x => by simp [ParaMap.comp, shiftBy, add_assoc]⟩)

lemma sw {C : SmallCat} {X Y Z : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y} {c : C.Hom Y X}
    {d : C.Hom Z Y} (h : C.comp b c = C.id Y) (h' : C.comp a d = C.id Z) :
    C.comp (C.comp a b) (C.comp c d) = C.id Z := by
  rw [C.comp_assoc, ← C.comp_assoc b, h, C.id_comp, h']

section mon
variable (M : StrictSymMonCat) (A : MonoidObj M)
  (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj))

lemma bubble_id (X : M.cat.Obj) (hb : M.braid X X = M.cat.id (M.tensorObj X X)) (n : ℕ) :
    bubbleRight M X n = M.cat.id (tensorPow M X (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bubbleRight, ih, hb, M.tensorHom_id, M.tensorHom_id, M.cat.id_comp]
    exact (M.cat.id_comp _).trans (eqToHom_symm_comp _)

def invMul : ∀ n : ℕ, M.cat.Hom A.obj (tensorPow M A.obj (n + 1))
  | 0 => eqToHom (M.unit_tensorObj A.obj).symm
  | n + 1 => M.cat.comp (M.tensorHom (invMul n) (M.cat.id A.obj)) inv

lemma braid_eq_id (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj)) :
    M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) := by
  have hm : ∀ {Z} {u : M.cat.Hom Z (M.tensorObj A.obj A.obj)} {v}, M.cat.comp A.mul u = v →
      u = M.cat.comp inv v := fun h => by rw [← h, ← M.cat.comp_assoc, h1, M.cat.id_comp]
  have hn := M.braid_natural A.one (M.cat.id A.obj)
  rw [hm A.one_mul, hm A.mul_one, M.cat.comp_assoc inv, M.braid_unit_left, ← M.cat.comp_assoc] at hn
  have := congrArg (M.cat.comp · (eqToHom (M.unit_tensorObj A.obj).symm)) hn
  simp only [M.cat.comp_assoc, eqToHom_symm_comp (M.unit_tensorObj A.obj).symm, M.cat.comp_id] at this
  rw [← M.cat.comp_id (M.braid _ _), ← h1, ← M.cat.comp_assoc, this]

lemma invMul_iter (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj)) (n : ℕ) :
    M.cat.comp (invMul M A inv n) (iterMul M A n) = M.cat.id (tensorPow M A.obj (n + 1)) := by
  induction n with
  | zero => exact eqToHom_symm_comp _
  | succ n ih =>
    exact sw h1 ((M.tensorHom_comp _ _ _ _).symm.trans
      ((congrArg₂ M.tensorHom ih (M.cat.id_comp _)).trans (M.tensorHom_id _ _)))

lemma iter_invMul (h2 : M.cat.comp A.mul inv = M.cat.id A.obj) (n : ℕ) : M.cat.comp (iterMul M A n) (invMul M A inv n) = M.cat.id A.obj := by
  induction n with
  | zero => exact eqToHom_symm_comp _
  | succ n ih =>
    exact sw ((M.tensorHom_comp _ _ _ _).symm.trans
      ((congrArg₂ M.tensorHom ih (M.cat.id_comp _)).trans (M.tensorHom_id _ _))) h2

lemma cc (h2 : M.cat.comp A.mul inv = M.cat.id A.obj) (a b c : ℕ) : M.cat.comp (M.cat.comp (invMul M A inv c) (iterMul M A b))
    (M.cat.comp (invMul M A inv b) (iterMul M A a)) =
      M.cat.comp (invMul M A inv c) (iterMul M A a) := by
  rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A b), iter_invMul M A inv h2,
    M.cat.id_comp]

def bcyc (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj))
    (h2 : M.cat.comp A.mul inv = M.cat.id A.obj) : CatFunctor (OpCat Lambda) M.cat where
  obj (n : ℕ) := tensorPow M A.obj (n + 1)
  map {m n : ℕ} _ := M.cat.comp (invMul M A inv n) (iterMul M A m)
  map_id n := invMul_iter M A inv h1 n
  map_comp _ _ := (cc M A inv h2 _ _ _).symm

end mon

end OMA.X462401

section
open OMA.S_mo_462401 OMA.X462401

theorem OMA.solution : type_of% @OMA.S_mo_462401.main :=
  by
  refine ⟨fun k _ => ?_, fun k _ C => ?_, fun k _ => ?_, fun M A ⟨inv, h1, h2⟩ k _ => ?_⟩
  · have h0 : (sdFunctor k).obj (0 : ℕ) = k - 1 := congrArg (· - 1) (mul_one k)
    exact ⟨theta_pow_k k, theta_central k, ⟨h0, (cj tauGen h0).symm⟩, fun C =>
      ⟨liftF k C, fun X => (liftF k C (X.comp (sdFunctor k).op)).obj (0 : ℕ),
        fun α => ⟨α.app _, (α.nat _).symm⟩, fun _ => rfl,
        fun _ _ => ⟨rfl, ((C.id_comp _).trans (C.comp_id _)).symm⟩, fun _ => rfl,
        fun X => ⟨congrArg X.obj h0, (cj (fun n => X.map (tauGen n)) h0).symm⟩,
        fun α => congr_arg_heq α.app h0⟩⟩
  · refine ⟨fun X hX => ⟨⟨fun n => X.map (cH 0 n), fun _ => (X.map_comp _ _).symm.trans (key hX _ _),
        fun _ c hc => ⟨c (0 : ℕ), fun n => hc (cst 0 n), fun u hu => ?_⟩⟩, tau_id hX⟩,
      fun X hX => ⟨(congrArg (endoPow C _ · k) (tau_id hX _)).trans (trivActionObj C k _).act_pow,
        ⟨⟨X.map (cH 0 (k - 1)), (C.id_comp _).trans ((key hX _ _).trans (X.map_comp _ _))⟩,
          ⟨X.map (cH (k - 1) 0), (congrArg (C.comp · _) (tau_id hX _)).trans
            ((C.id_comp _).trans (C.comp_id _).symm)⟩, Subtype.ext (left_inv' hX _),
          Subtype.ext (right_inv' X _)⟩⟩, fun _ _ α => α.nat (cH 0 (k - 1))⟩
    exact (C.comp_id u).symm.trans
      ((congrArg _ ((X.map_id _).symm.trans (key hX _ _))).trans (hu (0 : ℕ)))
  · exact ⟨jF k, rfl, (shift_eq k _ 1 (by simp [kLambdaGen])).trans (cj tauGen rfl).symm⟩
  · have hb := braid_eq_id M A inv h1
    have hbub := bubble_id M A.obj hb
    refine ⟨hb, hbub _, ⟨invMul M A inv (k - 1), invMul_iter M A inv h1 _,
        iter_invMul M A inv h2 _⟩, bcyc M A inv h1 h2,
      by rw [hbub]; exact (trivActionObj _ k _).act_pow,
      ⟨⟨iterMul M A (k - 1), ?_⟩, ⟨invMul M A inv (k - 1), ?_⟩,
        Subtype.ext (invMul_iter M A inv h1 _), Subtype.ext (iter_invMul M A inv h2 _)⟩,
      fun _ => rfl, fun n => ⟨rfl, (invMul_iter M A inv h1 n).trans
        ((hbub n).symm.trans (cj (bubbleRight M A.obj) rfl).symm)⟩,
      fun {m n} _ => ⟨M.cat.comp (invMul M A inv m) (iterMul M A n),
        (cc M A inv h2 _ _ _).trans (invMul_iter M A inv h1 _),
        (cc M A inv h2 _ _ _).trans (invMul_iter M A inv h1 _)⟩, rfl⟩
    all_goals simp [trivActionObj, hbub, M.cat.id_comp, M.cat.comp_id]

end
