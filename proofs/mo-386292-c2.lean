import OMAStatements.S_mo_386292_c2

/-!
在二元域上取上三角矩阵 [a b w / 0 c t / 0 0 c]，零次坐标为 (a,b,c)，
一次坐标为 (w,t)，微分将 (a,b,c) 送到 (a−c,0)。零次上同调是对偶数环，
故其 K₀ 由一个元素生成。两个对角特征给出一对模二迹，链同伦不改变迹，
分块上三角投影的迹等于对角块的迹之和。自由模和 b 的映射锥的一个直和项
分别给出 (1,1) 和 (0,1)，所以 DGA 的 K₀ 有非循环商群。
-/
open OMA.S_mo_386292_c2 FreeAbelianGroup

namespace Counterexample

noncomputable section

section Local
variable (R : Type) [CommRing R]

def regular : FiniteProjective R where
  carrier := Rᵐᵒᵖ

def freeP (n : ℕ) : FiniteProjective R where
  carrier := Fin n → Rᵐᵒᵖ

def cls (P : FiniteProjective R) : RingKzero R :=
  QuotientAddGroup.mk' _ (of P)

lemma rel {x : FreeAbelianGroup (FiniteProjective R)} (h : RingRelation R x) :
    (QuotientAddGroup.mk' (AddSubgroup.closure {z | RingRelation R z})) x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure h)

lemma sumCls (P Q S : FiniteProjective R) (e : (P.carrier × Q.carrier) ≃ₗ[Rᵐᵒᵖ] S.carrier) :
    cls R S = cls R P + cls R Q := by
  have h := rel R (.sum P Q S e)
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at h
  exact h.trans (add_comm _ _)

lemma free_cls (n : ℕ) : cls R (freeP R n) = (n : ℤ) • cls R (regular R) := by
  induction n with
  | zero =>
    have e : ((Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] (Fin 0 → Rᵐᵒᵖ) :=
      LinearEquiv.ofSubsingleton _ _
    have h := sumCls R (freeP R 0) (freeP R 0) (freeP R 0) e
    simpa using (add_left_cancel ((add_zero _).trans h) :
      (0 : RingKzero R) = cls R (freeP R 0)).symm
  | succ n ih =>
    let e := LinearEquiv.piCongrLeft Rᵐᵒᵖ (fun _ ↦ Rᵐᵒᵖ) (finSuccEquiv n) ≪≫ₗ
      LinearEquiv.piOptionEquivProd Rᵐᵒᵖ
    rw [sumCls R (regular R) (freeP R n) (freeP R (n+1)) e.symm, ih,
      Nat.cast_succ, add_smul, one_smul, add_comm]

lemma generated [IsLocalRing Rᵐᵒᵖ] (x : RingKzero R) : ∃ n : ℤ, x = n • cls R (regular R) := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change ∃ n : ℤ, QuotientAddGroup.mk' (AddSubgroup.closure {z | RingRelation R z}) x =
      n • cls R (regular R)
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | of P =>
      let : Module.Free Rᵐᵒᵖ P.carrier := Module.free_of_flat_of_isLocalRing
      have h := rel R (.equiv P (freeP R (Module.finrank Rᵐᵒᵖ P.carrier))
        (Module.finBasis Rᵐᵒᵖ P.carrier).equivFun)
      rw [map_sub, sub_eq_zero] at h
      exact ⟨_, h.trans (free_cls R _)⟩
    | neg P ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [map_neg, hn, neg_smul]⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨n+m, by rw [map_add, hn, hm, add_smul]⟩
end Local

abbrev F := ZMod 2
abbrev V := F × F

lemma twice (v : V) : v + v = 0 := by
  have hh (a : F) : a+a = 0 := by
    simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel a
  exact Prod.ext (hh _) (hh _)

section Trace
variable {A : DGA} (φ : A.carrier →+* V)

def tr {I : Type} [Fintype I] : Matrix I I A.carrier →+ V where
  toFun m := (m.map φ).trace
  map_zero' := by simp [Matrix.trace]
  map_add' m n := by simp [Matrix.trace, Finset.sum_add_distrib]

lemma tr_mul {I J : Type} [Fintype I] [Fintype J]
    (f : Matrix I J A.carrier) (g : Matrix J I A.carrier) :
    tr φ (f * g) = tr φ (g * f) := by
  change ((f*g).map φ).trace = ((g*f).map φ).trace
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.trace_mul_comm]

variable (hd : ∀ x, φ (A.d x) = 0)

include hd in
lemma tr_homotopy {X : Cell A} {f g : Matrix X.ι X.ι A.carrier}
    (h : Homotopic X X f g) : tr φ f = tr φ g := by
  obtain ⟨k, _, hk⟩ := h
  have hz : tr φ (entryD A X.deg k) = 0 := by
    change ((entryD A X.deg k).map φ).trace = 0
    apply Finset.sum_eq_zero
    intro i _
    change φ (signed (X.deg i) (A.d (k i i))) = 0
    unfold signed
    split <;> simp [hd]
  rw [← sub_eq_zero, ← map_sub, hk, map_add, map_add, hz, zero_add, tr_mul, twice]

def weight (P : Perfect A) := tr φ P.p

lemma weight_ext {L M N : Perfect A} (h : Extension L M N) :
    weight φ M = weight φ L + weight φ N := by
  obtain ⟨e, _, _, _, _, _, hL, hN, _⟩ := h
  change (∑ i, φ (M.p i i)) = (∑ i, φ (L.p i i)) + (∑ i, φ (N.p i i))
  rw [← e.sum_comp (fun i => φ (M.p i i)), Fintype.sum_sum_type]
  simp only [hL, hN]

def invariant (hd : ∀ x, φ (A.d x) = 0) : DgaKzero A →+ V :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (weight φ)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change DgaRelation A x at hx
    change FreeAbelianGroup.lift (weight φ) x = 0
    cases hx with
    | equiv P Q h =>
      obtain ⟨f, g, _, _, hp, hq⟩ := h
      rw [map_sub, lift_apply_of, lift_apply_of, sub_eq_zero]
      exact (tr_homotopy φ hd hp).symm.trans ((tr_mul φ g f).trans (tr_homotopy φ hd hq))
    | triangle L M N h =>
      rw [map_sub, map_sub, lift_apply_of, lift_apply_of, lift_apply_of,
        weight_ext φ h, add_sub_cancel_left, sub_self])

lemma invariant_of (hd : ∀ x, φ (A.d x) = 0) (P : Perfect A) :
    invariant φ hd (QuotientAddGroup.mk (of P)) = weight φ P := by
  unfold invariant
  rw [QuotientAddGroup.lift_mk', lift_apply_of]
end Trace

def T := F × F × F × F × F

def mat (a b c w t : F) : T := (a,b,c,w,t)

instance : AddCommGroup T := inferInstanceAs (AddCommGroup (F × F × F × F × F))
instance : One T := ⟨mat 1 0 1 0 0⟩
instance : Mul T := ⟨fun x y =>
  mat (x.1*y.1) (x.1*y.2.1 + x.2.1*y.2.2.1) (x.2.2.1*y.2.2.1)
    (x.1*y.2.2.2.1 + x.2.1*y.2.2.2.2 + x.2.2.2.1*y.2.2.1)
    (x.2.2.1*y.2.2.2.2 + x.2.2.2.2*y.2.2.1)⟩

lemma mat_eq (a b c w t a' b' c' w' t' : F) :
    mat a b c w t = mat a' b' c' w' t' ↔
    a = a' ∧ b = b' ∧ c = c' ∧ w = w' ∧ t = t' := by
  simp [mat, T]

lemma mat_add (a b c w t a' b' c' w' t' : F) :
    mat a b c w t + mat a' b' c' w' t' =
      mat (a+a') (b+b') (c+c') (w+w') (t+t') := rfl

lemma mat_mul (a b c w t a' b' c' w' t' : F) :
    mat a b c w t * mat a' b' c' w' t' =
      mat (a*a') (a*b'+b*c') (c*c') (a*w'+b*t'+w*c') (c*t'+t*c') := rfl

lemma mat_zero : (0 : T) = mat 0 0 0 0 0 := rfl
lemma mat_one : (1 : T) = mat 1 0 1 0 0 := rfl

lemma coords (x : T) : ∃ a b c w t, x = mat a b c w t :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rfl⟩

instance : Ring T where
  one_mul x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    simp [mat_one, mat_mul]
  mul_one x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    simp [mat_one, mat_mul]
  zero_mul x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    simp [mat_zero, mat_mul]
  mul_zero x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    simp [mat_zero, mat_mul]
  mul_assoc x y z := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    obtain ⟨a',b',c',w',t',rfl⟩ := coords y
    obtain ⟨a'',b'',c'',w'',t'',rfl⟩ := coords z
    simp only [mat_mul, mat_eq]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  left_distrib x y z := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    obtain ⟨a',b',c',w',t',rfl⟩ := coords y
    obtain ⟨a'',b'',c'',w'',t'',rfl⟩ := coords z
    simp only [mat_add, mat_mul, mat_eq]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  right_distrib x y z := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    obtain ⟨a',b',c',w',t',rfl⟩ := coords y
    obtain ⟨a'',b'',c'',w'',t'',rfl⟩ := coords z
    simp only [mat_add, mat_mul, mat_eq]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

def low : T →+ T where
  toFun x := mat x.1 x.2.1 x.2.2.1 0 0
  map_zero' := rfl
  map_add' x y := by
    change mat _ _ _ 0 0 = mat _ _ _ 0 0 + mat _ _ _ 0 0
    rw [mat_add, add_zero]
    rfl

def high : T →+ T where
  toFun x := mat 0 0 0 x.2.2.2.1 x.2.2.2.2
  map_zero' := rfl
  map_add' x y := by
    change mat 0 0 0 _ _ = mat 0 0 0 _ _ + mat 0 0 0 _ _
    rw [mat_add, add_zero]
    rfl

def part (i : ℤ) : T →+ T := if i = 0 then low else if i = 1 then high else 0

def diff : T →+ T where
  toFun x := mat 0 0 0 (x.1 - x.2.2.1) 0
  map_zero' := by change mat 0 0 0 ((0 : F)-0) 0 = 0; rw [sub_zero]; rfl
  map_add' x y := by
    change mat 0 0 0 (x.1+y.1 - (x.2.2.1+y.2.2.1)) 0 =
      mat 0 0 0 (x.1-x.2.2.1) 0 + mat 0 0 0 (y.1-y.2.2.1) 0
    simp [mat_add, mat_eq]
    ring

lemma low_mat (a b c w t : F) : low (mat a b c w t) = mat a b c 0 0 := rfl
lemma high_mat (a b c w t : F) : high (mat a b c w t) = mat 0 0 0 w t := rfl
lemma diff_mat (a b c w t : F) : diff (mat a b c w t) = mat 0 0 0 (a-c) 0 := rfl

lemma no_sign (i : ℤ) (x : T) : signed i x = x := by
  unfold signed
  split
  · rfl
  obtain ⟨a,b,c,w,t,rfl⟩ := coords x
  change mat (-a) (-b) (-c) (-w) (-t) = _
  simp only [ZMod.neg_eq_self_mod_two]

lemma part_mul (i j : ℤ) (x y : T) (hx : part i x = x) (hy : part j y = y) :
    part (i+j) (x*y) = x*y := by
  rw [← hx, ← hy]
  obtain ⟨a,b,c,w,t,rfl⟩ := coords x
  obtain ⟨a',b',c',w',t',rfl⟩ := coords y
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp [part, low_mat, mat_mul]
    by_cases hk : j = 1
    · subst j; simp [part, low_mat, high_mat, mat_mul]
    simp [part, hj, hk]
  by_cases hk : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j; simp [part, low_mat, high_mat, mat_mul]
    by_cases hl : j = 1
    · subst j; norm_num [part, high_mat, mat_mul, mat_zero]; rfl
    simp [part, hj, hl]
  simp [part, hi, hk]

abbrev exampleA : DGA where
  carrier := T
  proj := part
  idempotent i x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    unfold part
    split
    · rfl
    split <;> rfl
  orthogonal i j hij x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    unfold part
    split_ifs <;> first | rfl | omega
  decompose x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    exact ⟨{0,1}, by simp [part, low_mat, high_mat, mat_add]⟩
  one_mem := rfl
  mul_mem := part_mul
  d := diff
  d_mem i x hx := by
    rw [← hx]
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    by_cases hi : i = 0
    · subst i; simp [part, low_mat, diff_mat, high_mat]
    by_cases hj : i = 1
    · subst i; norm_num [part, high_mat, diff_mat, mat_zero]; rfl
    simp [part, hi, hj]
  d_sq x := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    simp [diff_mat, mat_zero]
  leibniz i x y _ := by
    obtain ⟨a,b,c,w,t,rfl⟩ := coords x
    obtain ⟨a',b',c',w',t',rfl⟩ := coords y
    simp [mat_mul, diff_mat, no_sign, mat_add, mat_eq]
    ring

lemma negative_part {i : ℤ} (hi : i < 0) (x : T) (hx : part i x = x) : x = 0 := by
  simpa [part, show i ≠ 0 by omega, show i ≠ 1 by omega] using hx.symm

lemma coconn : Coconnective exampleA := by
  intro i hi x hx _
  exact ⟨0, map_zero _, (map_zero _).trans (negative_part hi x hx).symm⟩

abbrev D := TrivSqZeroExt F F

lemma localD : IsLocalRing D := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
  by_cases h : x.fst = 0 <;> simp [h]

def readCycle (x : T) : D := (x.1, x.2.1)

lemma cycle_form (x : zeroCycles exampleA) : ∃ a b : F, x.val = mat a b a 0 0 := by
  have hx : low x.val = x.val := x.property.1
  have hd : diff x.val = 0 := x.property.2
  obtain ⟨a,b,c,w,t,h⟩ := coords x.val
  rw [h, diff_mat, mat_zero, mat_eq] at hd
  have e := sub_eq_zero.mp hd.2.2.2.1
  exact ⟨a,b, by rw [← hx, h, low_mat, e]⟩

def cycleMap : zeroCycles exampleA →+* D where
  toFun x := readCycle x.val
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    change readCycle ((x.val : T) * y.val) = readCycle x.val * readCycle y.val
    obtain ⟨a,b,h⟩ := cycle_form x
    obtain ⟨c,d,k⟩ := cycle_form y
    rw [h, k, mat_mul]
    apply TrivSqZeroExt.ext
    · rfl
    · rfl

lemma presents : PresentsHZero exampleA D := by
  refine ⟨cycleMap, ?_, ?_⟩
  · intro x
    refine ⟨⟨mat x.fst x.snd x.fst 0 0, ?_⟩, rfl⟩
    refine ⟨rfl, ?_⟩
    change diff (mat x.fst x.snd x.fst 0 0) = 0
    rw [diff_mat, sub_self, mat_zero]
  · intro x
    constructor
    · intro hx
      change readCycle x.val = 0 at hx
      obtain ⟨a,b,h⟩ := cycle_form x
      rw [h] at hx
      have ha : a = 0 := congrArg TrivSqZeroExt.fst hx
      have hb : b = 0 := congrArg TrivSqZeroExt.snd hx
      refine ⟨0, map_zero _, ?_⟩
      rw [map_zero, h, ha, hb]
      rfl
    · rintro ⟨y, hy, h⟩
      have hy' := negative_part (i := -1) (by decide) y hy
      change readCycle x.val = 0
      rw [← h, hy', map_zero]
      rfl

def diag : exampleA.carrier →+* V where
  toFun x := ((x : T).1, (x : T).2.2.1)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma kills (x) : diag (exampleA.d x) = 0 := rfl

lemma refl_htpy (X : Cell exampleA) (p : Matrix X.ι X.ι exampleA.carrier) :
    Homotopic X X p p := by
  refine ⟨0, fun i j => map_zero _ , ?_⟩
  rw [sub_self, mul_zero, zero_mul, add_zero, add_zero]
  ext i j
  simp [entryD, signed]

abbrev unitCell : Cell exampleA where
  ι := Unit
  deg := fun _ => 0
  order := fun _ => 0
  tw := 0
  triangular i j h := False.elim (h rfl)
  homogeneous i j := map_zero _
  square := by
    rw [mul_zero, add_zero]
    ext i j
    simp [entryD, signed]

def unitP : Perfect exampleA where
  X := unitCell
  p := Matrix.of fun _ _ => (1 : T)
  closed := by
    refine ⟨fun i j => rfl, ?_⟩
    rw [show unitCell.tw = 0 from rfl]
    rw [zero_mul, mul_zero, add_zero]
    ext i j
    change signed 0 (diff (1 : T)) = 0
    simp [signed, mat_one, diff_mat, mat_zero]
  idem := by
    have h : (Matrix.of fun _ _ : Unit => (1 : T)) * (Matrix.of fun _ _ : Unit => (1 : T)) =
        (Matrix.of fun _ _ : Unit => (1 : T)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [show (Matrix.of fun _ _ : unitCell.ι => (1 : T)) *
      (Matrix.of fun _ _ : unitCell.ι => (1 : T)) = Matrix.of (fun _ _ => (1 : T)) from h]
    apply refl_htpy

def shifts : Fin 2 → ℤ := ![0,-1]

def twist : Matrix (Fin 2) (Fin 2) T := !![0, mat 0 1 0 0 0; 0, 0]
def projector : Matrix (Fin 2) (Fin 2) T :=
  !![mat 0 0 1 0 0, 0; mat 0 0 0 0 1, 0]

lemma entry_eq (f : Matrix (Fin 2) (Fin 2) T) (i j : Fin 2) :
    entryD exampleA shifts f i j = diff (f i j) := no_sign _ _

lemma mc : entryD exampleA shifts twist + twist * twist = 0 := by
  ext i j
  rw [Matrix.add_apply, entry_eq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [twist, diff_mat, mat_zero, mat_mul, mat_add] <;> rfl

abbrev cone : Cell exampleA where
  ι := Fin 2
  deg := shifts
  order := Fin.val
  tw := twist
  triangular i j := by
    fin_cases i <;> fin_cases j <;> simp [twist]
  homogeneous i j := by
    change part (shifts j + 1 - shifts i) (twist i j) = twist i j
    fin_cases i <;> fin_cases j <;> rfl
  square := mc

lemma commutes :
    entryD exampleA shifts projector + twist * projector = projector * twist := by
  ext i j
  rw [Matrix.add_apply, entry_eq, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [twist, projector, diff_mat, mat_zero, mat_mul, mat_add, mat_eq,
      ZMod.neg_eq_self_mod_two]
  decide

lemma squares : projector * projector = projector := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [projector, mat_zero, mat_mul, mat_add]

def summand : Perfect exampleA where
  X := cone
  p := projector
  closed := by
    refine ⟨?_, commutes⟩
    intro i j
    change part (shifts j + 0 - shifts i) (projector i j) = projector i j
    fin_cases i <;> fin_cases j <;> rfl
  idem := by
    rw [squares]
    apply refl_htpy

def detect := invariant diag kills

def classOf (P : Perfect exampleA) : DgaKzero exampleA :=
  QuotientAddGroup.mk (of P)

lemma val_unit : detect (classOf unitP) = (1,1) := by
  unfold detect classOf
  rw [invariant_of]
  change (∑ _i : Unit, diag 1) = (1,1)
  rw [Fintype.sum_unique]
  rfl

lemma val_cone : detect (classOf summand) = (0,1) := by
  unfold detect classOf
  rw [invariant_of]
  change (∑ i : Fin 2, diag (projector i i)) = (0,1)
  rw [Fin.sum_univ_two]
  change (0,1) + (0 : V) = _
  rw [add_zero]

lemma scalar (v : V) (n : ℤ) : n • v = 0 ∨ n • v = v := by
  rcases Int.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · left
    rw [h, add_smul, twice]
  · right
    rw [h, add_smul, one_smul, mul_smul, two_smul, twice, zero_add]

end
end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386292_c2.main) := by
  intro h
  obtain ⟨e⟩ := h exampleA coconn D presents
  let _ : IsLocalRing D := localD
  let _ : IsLocalRing Dᵐᵒᵖ := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self x.unop).imp IsUnit.op IsUnit.op
  let v := detect (e.symm (cls D (regular D)))
  have small (x : DgaKzero exampleA) : detect x = 0 ∨ detect x = v := by
    obtain ⟨n, hn⟩ := generated D (e x)
    have eq := congrArg (fun y => detect (e.symm y)) hn
    simp only [e.symm_apply_apply, map_zsmul] at eq
    rw [eq]
    exact scalar v n
  have hu := small (classOf unitP)
  have hs := small (classOf summand)
  rw [val_unit] at hu
  rw [val_cone] at hs
  have hu' := hu.resolve_left (by decide)
  have hs' := hs.resolve_left (by decide)
  exact (by decide : ((1,1) : V) ≠ (0,1)) (hu'.trans hs'.symm)
