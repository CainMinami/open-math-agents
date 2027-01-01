import OMAStatements.S_mo_289096_c2
open OMA.S_mo_289096_c2 Function
open scoped Manifold
noncomputable section
namespace RelativeCE

/- 首变量插入把 q + 1 次上链降为 q 次上链。先在函数空间中计算，再验证交替性。 -/
variable {L M : Type} [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] {n : ℕ}

omit [LieRing L] [LieAlgebra ℝ L] [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
lemma raw_ext {f g : Raw L M (n+1)} (h : ∀ x, ins x f = ins x g) : f = g := by
  funext v
  simpa [ins, Matrix.vecCons] using congrFun (h (v 0)) (Fin.tail v)

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma fzero : form (0 : Raw L M n) := ⟨0, rfl⟩

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma fsub {f g : Raw L M n} (hf : form f) (hg : form g) : form (f - g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a - b, rfl⟩

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma fins {f : Raw L M (n+1)} (hf : form f) (x : L) : form (ins x f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨a.curryLeft x, rfl⟩

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma iadd {f : Raw L M (n+1)} (hf : form f) (x y : L) :
    ins (x+y) f = ins x f + ins y f := by
  obtain ⟨a, rfl⟩ := hf
  change ⇑(a.curryLeft (x+y)) = _
  rw [map_add]
  rfl

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma ismul {f : Raw L M (n+1)} (hf : form f) (r : ℝ) (x : L) :
    ins (r • x) f = r • ins x f := by
  obtain ⟨a, rfl⟩ := hf
  change ⇑(a.curryLeft (r • x)) = _
  rw [map_smul]
  rfl

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma izero {f : Raw L M (n+1)} (hf : form f) : ins 0 f = 0 := by
  obtain ⟨a, rfl⟩ := hf
  change ⇑(a.curryLeft 0) = _
  rw [map_zero]
  rfl

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma ii {f : Raw L M (n+2)} (hf : form f) (x : L) : ins x (ins x f) = 0 := by
  obtain ⟨a, rfl⟩ := hf
  change ⇑((a.curryLeft x).curryLeft x) = _
  rw [AlternatingMap.curryLeft_same]
  rfl

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma deg_zero (f : Raw L M 0) : form f := by
  refine ⟨AlternatingMap.constOfIsEmpty ℝ L (Fin 0) (f 0), ?_⟩
  funext v
  exact congrArg f (Subsingleton.elim 0 v)

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma iAct (x y : L) (f : Raw L M (n+1)) :
    ins y (act x f) = act x (ins y f) - ins ⁅x,y⁆ f := by
  funext v
  simp only [act, ins, Matrix.vecCons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, Pi.sub_apply, Fin.cons_update]
  abel

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma id0 (x : L) (f : Raw L M 0) : ins x (d 0 f) = act x f := by
  funext v
  simp [ins, Matrix.vecCons, d, act]

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma idS (x : L) (f : Raw L M (n+1)) :
    ins x (d (n+1) f) = act x f - d n (ins x f) := by
  funext v
  simp [ins, Matrix.vecCons, d]

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma vanish {f : Raw L M (n+1)} (hf : form f) {x : L} (hz : ins x f = 0)
    (v : Fin (n+1) → L) (i : Fin (n+1)) (hi : v i = x) : f v = 0 := by
  have first (w : Fin (n+1) → L) (hw : w 0 = x) : f w = 0 := by
    rw [← hw] at hz
    simpa [ins, Matrix.vecCons] using congrFun hz (Fin.tail w)
  by_cases h : i = 0
  · exact first v (h ▸ hi)
  obtain ⟨a, rfl⟩ := hf
  have he := first (v ∘ Equiv.swap 0 i) (by simpa using hi)
  rw [a.map_swap v (Ne.symm h), neg_eq_zero] at he
  exact he

/- 首变量线性、尾部交替以及首变量与任意尾变量重合时为零，合起来给出交替多线性。 -/
omit [LieRingModule L M] [LieModule ℝ L M] in
lemma make_form {f : Raw L M (n+1)}
    (ha : ∀ x y, ins (x+y) f = ins x f + ins y f)
    (hs : ∀ (r : ℝ) x, ins (r • x) f = r • ins x f)
    (ht : ∀ x, form (ins x f))
    (hz : ∀ x (v : Fin n → L) i, v i = x → ins x f v = 0) : form f := by
  refine ⟨{ toFun := f, map_update_add' := ?_, map_update_smul' := ?_,
            map_eq_zero_of_eq' := ?_ }, rfl⟩
  · let std : DecidableEq (Fin (n+1)) := inferInstance
    intro dec v
    have hd : dec = std := Subsingleton.elim _ _
    subst dec
    induction v using Fin.consCases
    rename_i y v
    intro i x z
    cases i using Fin.cases with
    | zero => simpa [ins, Matrix.vecCons] using congrFun (ha x z) v
    | succ i =>
      obtain ⟨a, he⟩ := ht y
      simp only [← Fin.cons_update]
      change ins y f _ = ins y f _ + ins y f _
      rw [← he]
      exact a.map_update_add _ _ _ _
  · let std : DecidableEq (Fin (n+1)) := inferInstance
    intro dec v
    have hd : dec = std := Subsingleton.elim _ _
    subst dec
    induction v using Fin.consCases
    rename_i y v
    intro i r x
    cases i using Fin.cases with
    | zero => simpa [ins, Matrix.vecCons] using congrFun (hs r x) v
    | succ i =>
      obtain ⟨a, he⟩ := ht y
      simp only [← Fin.cons_update]
      change ins y f _ = r • ins y f _
      rw [← he]
      exact a.map_update_smul _ _ _ _
  · intro v i j he hn
    have h : f v = ins (v 0) f (Fin.tail v) := by simp [ins, Matrix.vecCons]
    rw [h]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hn rfl).elim
    · exact hz _ _ _ he.symm
    · exact hz _ _ _ he
    · obtain ⟨a, ha'⟩ := ht (v 0)
      rw [← ha']
      exact a.map_eq_zero_of_eq _ he (fun e => hn (congrArg Fin.succ e))

omit [LieRing L] [LieAlgebra ℝ L] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
@[simp] lemma ins_add (x : L) (f g : Raw L M (n+1)) :
    ins x (f+g) = ins x f + ins x g := rfl
omit [LieRing L] [LieAlgebra ℝ L] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
@[simp] lemma ins_sub (x : L) (f g : Raw L M (n+1)) :
    ins x (f-g) = ins x f - ins x g := rfl
omit [LieRing L] [LieAlgebra ℝ L] [LieRingModule L M] [LieModule ℝ L M] in
@[simp] lemma ins_smul (x : L) (r : ℝ) (f : Raw L M (n+1)) :
    ins x (r • f) = r • ins x f := rfl
omit [LieRing L] [LieAlgebra ℝ L] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
@[simp] lemma ins_zero (x : L) : ins x (0 : Raw L M (n+1)) = 0 := rfl

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma act_add (x : L) (f g : Raw L M n) :
    act x (f+g) = act x f + act x g := by
  funext v
  simp [act, Finset.sum_add_distrib]
  abel

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma act_sub (x : L) (f g : Raw L M n) :
    act x (f-g) = act x f - act x g := by
  funext v
  simp [act, Finset.sum_sub_distrib]
  abel

lemma act_smul (x : L) (r : ℝ) (f : Raw L M n) :
    act x (r • f) = r • act x f := by
  funext v
  simp [act, smul_sub, Finset.smul_sum]

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
@[simp] lemma act_zero (x : L) : act x (0 : Raw L M n) = 0 := by
  funext v
  simp [act]

omit [LieModule ℝ L M] in
lemma add_act {f : Raw L M n} (hf : form f) (x y : L) :
    act (x+y) f = act x f + act y f := by
  obtain ⟨a, rfl⟩ := hf
  funext v
  simp [act, a.map_update_add, Finset.sum_add_distrib]
  abel

lemma smul_act {f : Raw L M n} (hf : form f) (r : ℝ) (x : L) :
    act (r • x) f = r • act x f := by
  obtain ⟨a, rfl⟩ := hf
  funext v
  simp [act, a.map_update_smul, smul_sub, Finset.smul_sum]

omit [LieAlgebra ℝ L] [Module ℝ M] [LieModule ℝ L M] in
lemma dadd (f g : Raw L M n) : d n (f+g) = d n f + d n g := by
  induction n with
  | zero => apply raw_ext; intro x; rw [ins_add, id0, id0, id0, act_add]
  | succ n ih =>
    apply raw_ext
    intro x
    rw [ins_add, idS, idS, idS, act_add, ins_add, ih]
    abel

lemma dsmul (r : ℝ) (f : Raw L M n) : d n (r • f) = r • d n f := by
  induction n with
  | zero => apply raw_ext; intro x; rw [ins_smul, id0, id0, act_smul]
  | succ n ih =>
    apply raw_ext
    intro x
    rw [ins_smul, idS, idS, act_smul, ins_smul, ih, smul_sub]

def diff (n : ℕ) : Raw L M n →ₗ[ℝ] Raw L M (n+1) where
  toFun := d n
  map_add' := dadd
  map_smul' := dsmul

lemma dsub (f g : Raw L M n) : d n (f-g) = d n f - d n g := map_sub (diff n) f g
@[simp] lemma dzero : d n (0 : Raw L M n) = 0 := map_zero (diff n)

lemma fact_form {f : Raw L M n} (hf : form f) (x : L) : form (act x f) := by
  induction n with
  | zero => exact deg_zero _
  | succ n ih =>
    have ht (y : L) : form (ins y (act x f)) := by
      rw [iAct]
      exact fsub (ih (fins hf y)) (fins hf _)
    refine make_form ?_ ?_ ht ?_
    · intro y z
      rw [iAct, iAct, iAct, iadd hf, lie_add, iadd hf, act_add]
      abel
    · intro r y
      rw [iAct, iAct, ismul hf, lie_smul, ismul hf, act_smul, smul_sub]
    · intro y v i hi
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        apply vanish (ht y) _ v i hi
        rw [iAct, ins_sub, iAct, ii hf, act_zero, zero_sub]
        have hm := ii hf (y + ⁅x,y⁆)
        rw [iadd hf, ins_add, iadd (fins hf y), iadd (fins hf _), ii hf, ii hf,
          zero_add, add_zero] at hm
        rw [neg_eq_of_add_eq_zero_right hm, sub_self]

lemma fd {f : Raw L M n} (hf : form f) : form (d n f) := by
  induction n with
  | zero =>
    apply make_form
    · intro x y; rw [id0, id0, id0, add_act hf]
    · intro r x; rw [id0, id0, smul_act hf]
    · intro x; exact deg_zero _
    · intro x v i; exact Fin.elim0 i
  | succ n ih =>
    have ht (y : L) : form (ins y (d (n+1) f)) := by
      rw [idS]
      exact fsub (fact_form hf y) (ih (fins hf y))
    refine make_form ?_ ?_ ht ?_
    · intro x y
      rw [idS, idS, idS, add_act hf, iadd hf, dadd]
      abel
    · intro r x
      rw [idS, idS, smul_act hf, ismul hf, dsmul, smul_sub]
    · intro x v i hi
      apply vanish (ht x) _ v i hi
      rw [idS, ins_sub, iAct, lie_self, izero hf, sub_zero]
      cases n with
      | zero => rw [id0, sub_self]
      | succ n => rw [idS, ii hf, dzero, sub_zero, sub_self]

/- 由 Jacobi 恒等式逐次推出对角作用的交换子公式，继而证明作用与微分交换及 d² = 0。 -/
omit [LieModule ℝ L M] in
lemma comm {f : Raw L M n} (hf : form f) (x y : L) :
    act x (act y f) = act ⁅x,y⁆ f + act y (act x f) := by
  induction n with
  | zero =>
    funext v
    simp [act]
  | succ n ih =>
    apply raw_ext
    intro z
    simp only [ins_add, iAct, act_sub, ih (fins hf z), leibniz_lie x y z,
      iadd hf]
    abel

lemma commute_d {f : Raw L M n} (hf : form f) (x : L) :
    act x (d n f) = d n (act x f) := by
  induction n with
  | zero =>
    apply raw_ext
    intro y
    rw [iAct, id0, id0, id0, comm hf, add_sub_cancel_left]
  | succ n ih =>
    apply raw_ext
    intro y
    rw [iAct, idS, idS, idS, act_sub, comm hf, ih (fins hf y), iAct, dsub]
    abel

lemma dd {f : Raw L M n} (hf : form f) : d (n+1) (d n f) = 0 := by
  induction n with
  | zero =>
    apply raw_ext
    intro x
    rw [ins_zero, idS, id0, commute_d hf, sub_self]
  | succ n ih =>
    apply raw_ext
    intro x
    rw [ins_zero, idS, idS, commute_d hf, dsub, ih (fins hf x), sub_zero, sub_self]

variable (k : LieSubalgebra ℝ L)

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma horiz_iff {f : Raw L M (n+1)} (hf : form f) :
    horizontal k f ↔ ∀ y : k, ins (y : L) f = 0 := by
  constructor
  · intro h y
    funext v
    exact h (Matrix.vecCons (y : L) v) 0 (by simp)
  · intro h v i hi
    exact vanish hf (h ⟨v i, hi⟩) v i rfl

/- 水平条件消去 Cartan 公式中的 d i 项，剩下的 i d 恰为无穷小作用。 -/
lemma cartan {f : Raw L M n} (hf : form f) (hh : horizontal k f) :
    horizontal k (d n f) ↔ ∀ y : k, act (y : L) f = 0 := by
  rw [horiz_iff k (fd hf)]
  cases n with
  | zero => simp only [id0]
  | succ n =>
    have hv := (horiz_iff k hf).mp hh
    simp only [idS, hv, dzero, sub_zero]

lemma rep_surj (v : Fin n → Q k) :
    ∃ w : Fin n → L, k.toSubmodule.mkQ ∘ w = v :=
  Function.Surjective.comp_left k.toSubmodule.mkQ_surjective v

/- 选取商映射的线性右逆。逐个替换代表元时，差值属于子代数，故上链值不变。 -/
omit [LieRingModule L M] [LieModule ℝ L M] in
lemma desc {f : Raw L M n} (hf : form f) (hh : horizontal k f) :
    ∃ a : Alt (Q k) M n, ⇑(a.compLinearMap k.toSubmodule.mkQ) = f := by
  obtain ⟨a, rfl⟩ := hf
  let p := k.toSubmodule.mkQ
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective k.toSubmodule.range_mkQ
  have hslot (v : Fin n → L) (i : Fin n) (x : L) (he : p x = p (v i)) :
      a (update v i x) = a v := by
    have hm : x - v i ∈ k := (Submodule.Quotient.eq k.toSubmodule).mp he
    have hz := hh (update v i (x - v i)) i (by simpa using hm)
    rwa [a.map_update_sub, update_eq_self, sub_eq_zero] at hz
  have heq (v : Fin n → L) (t : Finset (Fin n)) :
      a (fun i => if i ∈ t then s (p (v i)) else v i) = a v := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      let w := fun j => if j ∈ t then s (p (v j)) else v j
      have he : p (s (p (v i))) = p (w i) := by
        simpa [w, hi] using LinearMap.congr_fun hs (p (v i))
      have hu : (fun j => if j ∈ insert i t then s (p (v j)) else v j) =
          update w i (s (p (v i))) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [w, hj]
      rw [hu, hslot w i _ he]
      exact ih
  refine ⟨a.compLinearMap s, ?_⟩
  funext v
  simpa [p, AlternatingMap.compLinearMap_apply] using heq v Finset.univ

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma pull {a : Alt (Q k) M n} :
    horizontal k (⇑(a.compLinearMap k.toSubmodule.mkQ)) := by
  intro v i hi
  exact a.map_coord_zero i (by exact (Submodule.Quotient.mk_eq_zero k.toSubmodule).mpr hi)

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma unique_pull {a b : Alt (Q k) M n}
    (h : ⇑(a.compLinearMap k.toSubmodule.mkQ) = ⇑(b.compLinearMap k.toSubmodule.mkQ)) :
    a = b := by
  apply AlternatingMap.compLinearMap_injective _ k.toSubmodule.mkQ_surjective
  exact AlternatingMap.ext (congrFun h)

omit [LieModule ℝ L M] in
lemma diag_iff (b : k → Module.End ℝ (Q k))
    (hb : ∀ y x, b y (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ ⁅(y : L), x⁆)
    (a : Alt (Q k) M n) :
    diagonal k b a ↔ ∀ y : k, act (y : L) (⇑(a.compLinearMap k.toSubmodule.mkQ)) = 0 := by
  have eqn (y : k) (v : Fin n → L) :
      act (y : L) (⇑(a.compLinearMap k.toSubmodule.mkQ)) v =
        ⁅(y : L), a (k.toSubmodule.mkQ ∘ v)⁆ -
          ∑ i, a (update (k.toSubmodule.mkQ ∘ v) i (b y ((k.toSubmodule.mkQ ∘ v) i))) := by
    simp only [act, AlternatingMap.coe_compLinearMap, Function.comp_apply,
      Function.comp_update, hb]
  constructor
  · intro h y
    funext v
    rw [eqn, h y, sub_self]; rfl
  · intro h y v
    obtain ⟨w,rfl⟩ := rep_surj k v
    exact sub_eq_zero.mp ((eqn y w).symm.trans (congrFun (h y) w))

lemma buildComplex (P : ∀ q, Raw L M q → Prop)
    (hf : ∀ q f, P q f → form f)
    (hz : ∀ q, P q 0)
    (ha : ∀ q f g, P q f → P q g → P q (f + g))
    (hs : ∀ q (r : ℝ) f, P q f → P q (r • f))
    (hd : ∀ q f, P q f → P (q+1) (d q f)) :
    ∃ K : OMA.S_mo_289096_c2.Complex L M, ∀ n f, f ∈ K.C n ↔ P n f := by
  let C : ∀ q, Submodule ℝ (Raw L M q) := fun q =>
    { carrier := {f | P q f}
      zero_mem' := hz q
      add_mem' := fun {f g} => ha q f g
      smul_mem' := fun r f => hs q r f }
  let D (q : ℕ) := ((diff q).comp (C q).subtype).codRestrict (C (q+1))
    (fun f => hd q f.val f.property)
  refine ⟨⟨C, D, fun q f => rfl, ?_⟩, fun _ _ => Iff.rfl⟩
  intro q f
  exact Subtype.ext (dd (hf q f.val f.property))

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma fadd {f g : Raw L M n} (hf : form f) (hg : form g) : form (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, rfl⟩

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma fsmul {f : Raw L M n} (hf : form f) (r : ℝ) : form (r • f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨r • a, rfl⟩

omit [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
lemma hzero : horizontal k (0 : Raw L M n) := fun _ _ _ => rfl

omit [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] in
lemma hadd {f g : Raw L M n} (hf : horizontal k f) (hg : horizontal k g) :
    horizontal k (f+g) := by
  intro v i hi
  simp [hf v i hi, hg v i hi]

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma hsmul {f : Raw L M n} (hf : horizontal k f) (r : ℝ) :
    horizontal k (r • f) := by
  intro v i hi
  simp [hf v i hi]

lemma lie_complex :
    ∃ K : OMA.S_mo_289096_c2.Complex L M, ∀ q f, f ∈ K.C q ↔ basic k f := by
  apply buildComplex (fun _ f => basic k f) (fun _ _ h => h.1)
  · intro q
    exact ⟨fzero, hzero k, by rw [dzero]; exact hzero k⟩
  · rintro q f g ⟨hf,h,h'⟩ ⟨hg,t,t'⟩
    exact ⟨fadd hf hg, hadd k h t, by rw [dadd]; exact hadd k h' t'⟩
  · rintro q r f ⟨hf,h,h'⟩
    exact ⟨fsmul hf r, hsmul k h r, by rw [dsmul]; exact hsmul k h' r⟩
  · rintro q f ⟨hf,_,h'⟩
    exact ⟨fd hf, h', by rw [dd hf]; exact hzero k⟩

lemma lie_descent (b : k → Module.End ℝ (Q k))
    (hb : ∀ y x, b y (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ ⁅(y : L), x⁆)
    (f : Raw L M n) :
    basic k f ↔ ∃! a : Alt (Q k) M n,
      ⇑(a.compLinearMap k.toSubmodule.mkQ) = f ∧ diagonal k b a := by
  constructor
  · rintro ⟨hf,hh,hd⟩
    obtain ⟨a,ha⟩ := desc k hf hh
    refine ⟨a, ⟨ha, (diag_iff k b hb a).mpr ?_⟩, fun z hz =>
      unique_pull k (hz.1.trans ha.symm)⟩
    rw [ha]
    exact (cartan k hf hh).mp hd
  · rintro ⟨a,⟨rfl,ha⟩,_⟩
    have hf : form (⇑(a.compLinearMap k.toSubmodule.mkQ)) := ⟨_,rfl⟩
    exact ⟨hf, pull k, (cartan k hf (pull k)).mpr ((diag_iff k b hb a).mp ha)⟩

def quotientAd (y : k) : Module.End ℝ (Q k) :=
  k.toSubmodule.mapQ k.toSubmodule (LieAlgebra.ad ℝ L (y : L))
    (fun {_} hx => k.lie_mem y.property hx)

def quotientLie : k →ₗ⁅ℝ⁆ Module.End ℝ (Q k) where
  toFun := quotientAd k
  map_add' y z := by
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := k.toSubmodule.mkQ_surjective u
    change k.toSubmodule.mkQ ⁅(y : L) + (z : L), x⁆ =
      k.toSubmodule.mkQ ⁅(y : L), x⁆ + k.toSubmodule.mkQ ⁅(z : L), x⁆
    rw [add_lie, map_add]
  map_smul' r y := by
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := k.toSubmodule.mkQ_surjective u
    change k.toSubmodule.mkQ ⁅r • (y : L), x⁆ = r • k.toSubmodule.mkQ ⁅(y : L), x⁆
    rw [smul_lie, map_smul]
  map_lie' {y z} := by
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := k.toSubmodule.mkQ_surjective u
    change k.toSubmodule.mkQ ⁅⁅(y : L), (z : L)⁆, x⁆ =
      k.toSubmodule.mkQ ⁅(y : L), ⁅(z : L), x⁆⁆ - k.toSubmodule.mkQ ⁅(z : L), ⁅(y : L), x⁆⁆
    rw [leibniz_lie (y : L) (z : L) x, map_add, add_sub_cancel_right]

section Equivariance
variable {H : Type} [Group H] (A : H →* Module.End ℝ L) (B : H →* Module.End ℝ M)

def quotientRep (h : ∀ g, k.toSubmodule ≤ k.toSubmodule.comap (A g)) :
    H →* Module.End ℝ (Q k) where
  toFun g := k.toSubmodule.mapQ k.toSubmodule (A g) (h g)
  map_one' := by
    apply LinearMap.ext; intro z
    obtain ⟨x,rfl⟩ := k.toSubmodule.mkQ_surjective z
    change k.toSubmodule.mkQ (A 1 x) = k.toSubmodule.mkQ x
    rw [map_one]; rfl
  map_mul' g r := by
    apply LinearMap.ext; intro z
    obtain ⟨x,rfl⟩ := k.toSubmodule.mkQ_surjective z
    change k.toSubmodule.mkQ (A (g*r) x) = k.toSubmodule.mkQ (A g (A r x))
    rw [map_mul]; rfl

omit [LieRingModule L M] [LieModule ℝ L M] in
lemma equiv_pull (R : H →* Module.End ℝ (Q k))
    (hr : ∀ g x, R g (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ (A g x))
    (a : Alt (Q k) M n) :
    equivariant R B a ↔ equivariant A B (⇑(a.compLinearMap k.toSubmodule.mkQ)) := by
  have he (g : H) (v : Fin n → L) :
      R g ∘ (k.toSubmodule.mkQ ∘ v) = k.toSubmodule.mkQ ∘ (A g ∘ v) :=
    funext fun i => hr g (v i)
  constructor
  · intro h g v
    exact (congrArg a (he g v).symm).trans (h g _)
  · intro h g v
    obtain ⟨w,rfl⟩ := rep_surj k v
    rw [he]
    exact h g w

omit [LieModule ℝ L M] in
lemma natural_d (ha : ∀ g x y, A g ⁅x,y⁆ = ⁅A g x, A g y⁆)
    (hb : ∀ g x m, B g ⁅x,m⁆ = ⁅A g x, B g m⁆)
    (g : H) (f u : Raw L M n) (he : ∀ v, u (A g ∘ v) = B g (f v)) :
    ∀ v, d n u (A g ∘ v) = B g (d n f v) := by
  induction n with
  | zero =>
    intro v
    change ⁅A g (v 0), u (A g ∘ Fin.tail v)⁆ = B g ⁅v 0, f (Fin.tail v)⁆
    rw [he, hb]
  | succ n ih =>
    intro v
    have hi (w : Fin n → L) :
        ins (A g (v 0)) u (A g ∘ w) = B g (ins (v 0) f w) := by
      simpa only [Fin.comp_cons, ins, Matrix.vecCons] using he (Matrix.vecCons (v 0) w)
    have hl (w : Fin (n+1) → L) : act (A g (v 0)) u (A g ∘ w) = B g (act (v 0) f w) := by
      simp only [act, he, map_sub, hb, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Function.comp_update, ha, Function.comp_apply] using
        he (update w i ⁅v 0,w i⁆)
    change act (A g (v 0)) u (A g ∘ Fin.tail v) -
        d n (ins (A g (v 0)) u) (A g ∘ Fin.tail v) =
      B g (act (v 0) f (Fin.tail v) - d n (ins (v 0) f) (Fin.tail v))
    rw [hl, ih _ _ hi, map_sub]

end Equivariance

section GroupCase
variable {V W E H : Type} [NormedLie V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [LieRingModule V W] [LieModule ℝ V W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ⊤ H]
    {s : LieSubalgebra ℝ V} {e : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ s}
    {A : H →* Module.End ℝ V} {B : H →* Module.End ℝ W}

/- 对同一条通过单位元的曲线求导。链式法则给出逐个替换变量的和。 -/
omit [LieModule ℝ V W] in
lemma infinitesimal (h : Compatible s e A B) {f : Raw V W n} (hf : form f)
    (hc : Continuous f) (he : equivariant A B f) (y : s) : act (y : V) f = 0 := by
  obtain ⟨z,rfl⟩ := e.surjective y
  obtain ⟨c,h0,_,_,hA,hB⟩ := h.orbits z
  obtain ⟨a,rfl⟩ := hf
  let F : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) W :=
    ⟨a.toMultilinearMap, hc⟩
  funext v
  let p : ℝ → Fin n → V := fun t => A (c t) ∘ v
  have hp : HasDerivAt p (fun i => ⁅(e z : V),v i⁆) 0 :=
    hasDerivAt_pi.mpr fun i => hA (v i)
  have h0p : p 0 = v := by
    unfold p
    rw [h0,map_one]
    rfl
  have horb : F ∘ p = fun t => B (c t) (a v) := funext fun t => he (c t) v
  have hF := (F.hasFDerivAt (p 0)).comp_hasDerivAt (0 : ℝ) hp
  rw [horb, h0p, ContinuousMultilinearMap.linearDeriv_apply] at hF
  exact sub_eq_zero.mpr ((hB (a v)).unique hF)

omit [LieModule ℝ V W] in
lemma continuous_d_aux (h : Compatible s e A B) {T : Type} [TopologicalSpace T]
    (f : T → Raw V W n)
    (hf : ∀ w : T → Fin n → V, Continuous w → Continuous fun t => f t (w t))
    (v : T → Fin (n+1) → V) (hv : Continuous v) :
    Continuous fun t => d n (f t) (v t) := by
  induction n with
  | zero =>
    have ht : Continuous (fun t => Fin.tail (v t)) :=
      continuous_pi fun i => (continuous_apply i.succ).comp hv
    exact h.continuousAction.comp (((continuous_apply 0).comp hv).prodMk (hf _ ht))
  | succ n ih =>
    let x := fun t => v t 0
    let w : T → Fin (n+1) → V := fun t => Fin.tail (v t)
    have hx : Continuous x := (continuous_apply 0).comp hv
    have hw : Continuous w := continuous_pi fun i => (continuous_apply i.succ).comp hv
    change Continuous fun t => (⁅x t, f t (w t)⁆ -
      ∑ i, f t (update (w t) i ⁅x t,w t i⁆)) - d n (ins (x t) (f t)) (w t)
    apply Continuous.sub
    · apply Continuous.sub
      · exact h.continuousAction.comp (hx.prodMk (hf _ hw))
      · apply continuous_finsetSum
        intro i _
        apply hf
        apply continuous_pi
        intro j
        by_cases hj : j = i
        · subst j
          simp only [update_self]
          exact h.continuousBracket.comp (hx.prodMk ((continuous_apply i).comp hw))
        · simp only [update_of_ne hj]
          exact (continuous_apply j).comp hw
    · refine ih (fun t => ins (x t) (f t)) ?_ w hw
      intro u hu
      apply hf (fun t => Matrix.vecCons (x t) (u t))
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i =>
        simp only [Matrix.vecCons, Fin.cons_succ]
        exact (continuous_apply i).comp hu

lemma group_basic_lie (h : Compatible s e A B) (f : Raw V W n)
    (hf : groupBasic s A B f) : basic s f :=
  ⟨hf.1, hf.2.2.1, (cartan s hf.1 hf.2.2.1).mpr
    (infinitesimal h hf.1 hf.2.1 hf.2.2.2)⟩

lemma group_complex (h : Compatible s e A B) :
    ∃ K : OMA.S_mo_289096_c2.Complex V W, ∀ q f, f ∈ K.C q ↔ groupBasic s A B f := by
  apply buildComplex (fun _ f => groupBasic s A B f) (fun _ _ t => t.1)
  · intro q
    exact ⟨fzero, continuous_const, hzero s, by intro g v; simp⟩
  · rintro q f u ⟨hf,hc,hh,he⟩ ⟨hu,tc,th,te⟩
    refine ⟨fadd hf hu, hc.add tc, hadd s hh th, ?_⟩
    intro g v
    simp only [Pi.add_apply, he g v, te g v, map_add]
  · rintro q r f ⟨hf,hc,hh,he⟩
    refine ⟨fsmul hf r, continuous_const.smul hc, hsmul s hh r, ?_⟩
    intro g v
    simp only [Pi.smul_apply, he g v, map_smul]
  · intro q f hf
    refine ⟨fd hf.1, ?_, (group_basic_lie h f hf).2.2, ?_⟩
    · exact continuous_d_aux h (fun _ => f) (fun w hw => hf.2.1.comp hw) id continuous_id
    · exact fun g => natural_d A B h.bracket h.intertwine g f f (hf.2.2.2 g)

omit [LieModule ℝ V W] in
lemma stable (h : Compatible s e A B) (g : H) :
    s.toSubmodule ≤ s.toSubmodule.comap (A g) := by
  intro x hx
  obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
  change A g x ∈ s
  have hy' : (e y : V) = x := congrArg Subtype.val hy
  rw [← hy', h.adjoint]
  exact Subtype.property _

omit [TopologicalSpace H] [LieRingModule V W] [LieModule ℝ V W] in
lemma group_descent (R : H →* Module.End ℝ (Q s))
    (hr : ∀ g x, R g (s.toSubmodule.mkQ x) = s.toSubmodule.mkQ (A g x))
    (f : Raw V W n) :
    groupBasic s A B f ↔ Continuous f ∧ ∃! a : Alt (Q s) W n,
      ⇑(a.compLinearMap s.toSubmodule.mkQ) = f ∧ equivariant R B a := by
  constructor
  · rintro ⟨hf,hc,hh,he⟩
    obtain ⟨a,ha⟩ := desc s hf hh
    refine ⟨hc, a, ⟨ha, (equiv_pull s A B R hr a).mpr ?_⟩,
      fun z hz => unique_pull s (hz.1.trans ha.symm)⟩
    rw [ha]
    exact he
  · rintro ⟨hc,a,⟨rfl,ha⟩,_⟩
    exact ⟨⟨_,rfl⟩, hc, pull s, (equiv_pull s A B R hr a).mp ha⟩

lemma coordinates_continuous (r : Fin n → ℕ)
    (F : MultilinearMap ℝ (fun i => Fin (r i) → ℝ) ℝ) : Continuous F := by
  let b (i : Fin n) (j : Fin (r i)) : Fin (r i) → ℝ := Pi.single j 1
  have expn (x : ∀ i, Fin (r i) → ℝ) :
      F x = ∑ j : ∀ i, Fin (r i), (∏ i, x i (j i)) • F (fun i => b i (j i)) := by
    have hx : x = fun i => ∑ j, x i j • b i j := by
      funext i k
      simp [b, Finset.sum_apply, Pi.single_apply]
    calc
      F x = F (fun i => ∑ j, x i j • b i j) := congrArg F hx
      _ = _ := by
        rw [F.map_sum (fun i j => x i j • b i j)]
        exact Finset.sum_congr rfl fun j _ => F.map_smul_univ _ _
  rw [show ⇑F = _ from funext expn]
  apply continuous_finsetSum
  intro j _
  have hp : Continuous (fun x : ∀ i, Fin (r i) → ℝ => ∏ i, x i (j i)) := by
    apply continuous_finsetProd
    intro i _
    exact (continuous_apply (j i)).comp (continuous_apply i)
  exact hp.smul (continuous_const (y := F (fun i => b i (j i))))

variable {k' : LieSubalgebra ℝ L} {e' : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ k'}
    {A' : H →* Module.End ℝ L} {B' : H →* Module.End ℝ M}

/- 将每个自变量的轨道分别提升到有限维坐标中。用代数对偶分离系数向量。 -/
omit [LieModule ℝ L M] in
lemma algebraic_deriv (h : AlgebraicActions k' e' A' B') {f : Raw L M n}
    (hf : form f) (he : equivariant A' B' f) (y : k') : act (y : L) f = 0 := by
  obtain ⟨z,rfl⟩ := e'.surjective y
  obtain ⟨c,h0,_,_,hA,hB⟩ := h.orbits z
  obtain ⟨a,rfl⟩ := hf
  funext v
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro ℓ
  choose r u p w hp hu hw using fun i => hA (v i)
  let G := (ℓ.compAlternatingMap a).toMultilinearMap.compLinearMap u
  let F : ContinuousMultilinearMap ℝ (fun i => Fin (r i) → ℝ) ℝ :=
    ⟨G, coordinates_continuous r G⟩
  let P : ℝ → ∀ i, Fin (r i) → ℝ := fun t i => p i t
  have hP : HasDerivAt P w 0 := hasDerivAt_pi.mpr hp
  have horb : F ∘ P = fun t => ℓ (B' (c t) (a v)) := by
    funext t
    change ℓ (a fun i => u i (p i t)) = _
    simp only [hu]
    exact congrArg ℓ (he (c t) v)
  have hF := (F.hasFDerivAt (P 0)).comp_hasDerivAt (0 : ℝ) hP
  rw [horb, ContinuousMultilinearMap.linearDeriv_apply] at hF
  have hi (i : Fin n) : F (update (P 0) i (w i)) =
      ℓ (a (update v i ⁅(e' z : L), v i⁆)) := by
    change ℓ (a fun j => u j (update (P 0) i (w i) j)) = _
    congr 2
    funext j
    by_cases hj : j = i
    · subst j; simp only [update_self, hw]
    · simp only [update_of_ne hj, P, hu, h0, map_one]; rfl
  change ℓ (⁅(e' z : L), a v⁆ - ∑ i, a (update v i ⁅(e' z : L),v i⁆)) = 0
  rw [map_sub, map_sum, sub_eq_zero]
  exact ((hB (a v) ℓ).unique hF).trans (Finset.sum_congr rfl fun i _ => hi i)

lemma algebraic_lie (h : AlgebraicActions k' e' A' B') (f : Raw L M n)
    (hf : algebraicBasic k' A' B' f) : basic k' f :=
  ⟨hf.1, hf.2.1, (cartan k' hf.1 hf.2.1).mpr (algebraic_deriv h hf.1 hf.2.2)⟩

lemma algebraic_complex (h : AlgebraicActions k' e' A' B') :
    ∃ K : OMA.S_mo_289096_c2.Complex L M, ∀ q f, f ∈ K.C q ↔ algebraicBasic k' A' B' f := by
  apply buildComplex (fun _ f => algebraicBasic k' A' B' f) (fun _ _ t => t.1)
  · intro q
    exact ⟨fzero, hzero k', by intro g v; simp⟩
  · rintro q f u ⟨hf,hh,he⟩ ⟨hu,th,te⟩
    refine ⟨fadd hf hu, hadd k' hh th, ?_⟩
    intro g v
    simp only [Pi.add_apply, he g v, te g v, map_add]
  · rintro q r f ⟨hf,hh,he⟩
    refine ⟨fsmul hf r, hsmul k' hh r, ?_⟩
    intro g v
    simp only [Pi.smul_apply, he g v, map_smul]
  · intro q f hf
    exact ⟨fd hf.1, (algebraic_lie h f hf).2.2,
      fun g => natural_d A' B' h.bracket h.intertwine g f f (hf.2.2 g)⟩

omit [LieModule ℝ L M] in
lemma algebraic_stable (h : AlgebraicActions k' e' A' B') (g : H) :
    k'.toSubmodule ≤ k'.toSubmodule.comap (A' g) := by
  intro x hx
  obtain ⟨y,hy⟩ := e'.surjective ⟨x,hx⟩
  change A' g x ∈ k'
  have hy' : (e' y : L) = x := congrArg Subtype.val hy
  rw [← hy', h.adjoint]
  exact Subtype.property _

omit [TopologicalSpace H] [LieRingModule L M] [LieModule ℝ L M] in
lemma algebraic_descent (R : H →* Module.End ℝ (Q k'))
    (hr : ∀ g x, R g (k'.toSubmodule.mkQ x) = k'.toSubmodule.mkQ (A' g x))
    (f : Raw L M n) :
    algebraicBasic k' A' B' f ↔ ∃! a : Alt (Q k') M n,
      ⇑(a.compLinearMap k'.toSubmodule.mkQ) = f ∧ equivariant R B' a := by
  constructor
  · rintro ⟨hf,hh,he⟩
    obtain ⟨a,ha⟩ := desc k' hf hh
    refine ⟨a, ⟨ha, (equiv_pull k' A' B' R hr a).mpr ?_⟩,
      fun z hz => unique_pull k' (hz.1.trans ha.symm)⟩
    rw [ha]
    exact he
  · rintro ⟨a,⟨rfl,ha⟩,_⟩
    exact ⟨⟨_,rfl⟩, pull k', (equiv_pull k' A' B' R hr a).mp ha⟩

end GroupCase

section BracketExample
open scoped Matrix.Norms.Operator
open Matrix

def row (a : MatrixLie) : Prop := ∀ i j, (i ≠ 0 ∨ j = 0) → a i j = 0

lemma row_mul {a b : MatrixLie} (ha : row a) (hb : row b) : a * b = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : r = 0
  · rw [ha i r (.inr h), zero_mul]
  · rw [hb r j (.inl h), mul_zero]

def rows : LieSubalgebra ℝ MatrixLie where
  carrier := {a | row a}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    rw [Matrix.add_apply, show a i j = 0 from ha i j hij, show b i j = 0 from hb i j hij, add_zero]
  smul_mem' := by
    intro r a ha i j hij
    rw [Matrix.smul_apply, show a i j = 0 from ha i j hij, smul_zero]
  lie_mem' := by
    intro a b ha hb
    rw [LieRing.of_associative_ring_bracket, row_mul ha hb, row_mul hb ha, sub_self]
    exact fun _ _ _ => rfl

lemma nil (a b : rows) : (a : MatrixLie) * (b : MatrixLie) = 0 :=
  row_mul a.property b.property

lemma entry (a : rows) (z : MatrixLie) (i j : Fin 5) (hi : i ≠ 0) :
    ⁅(a : MatrixLie), z⁆ i j = -(z i 0 * (a : MatrixLie) 0 j) := by
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have ha : row (a : MatrixLie) := a.property
  rw [Finset.sum_eq_zero (fun r _ => by rw [ha i r (.inl hi),zero_mul]), zero_sub]
  congr 1
  exact Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun b _ hb => by
    rw [ha b j (.inl hb), mul_zero]

def unitRow (j : Fin 5) (hj : j ≠ 0) : rows :=
  ⟨Matrix.single 0 j 1, by
    intro i r hir
    rcases hir with hi | hr
    · simp [Ne.symm hi]
    · subst r; simp [hj]⟩

/- 单个括号在第 3、4 行和第 1、2 列上的子式为零，两个括号的和可以破坏此性质。 -/
lemma nontrans : ¬ IsTrans MatrixLie (fun x y => ∃ a : rows, ∃ z : MatrixLie,
    x-y = ⁅(a : MatrixLie), z⁆) := by
  let a := unitRow 1 (by decide)
  let b := unitRow 2 (by decide)
  let z : MatrixLie := Matrix.single 3 0 1
  let w : MatrixLie := Matrix.single 4 0 1
  let x := ⁅(a : MatrixLie), z⁆
  let y := ⁅(b : MatrixLie), w⁆
  intro ht
  obtain ⟨u,t,hu⟩ := ht.trans (x+y) y 0 ⟨a,z,add_sub_cancel_right x y⟩ ⟨b,w,sub_zero y⟩
  rw [sub_zero] at hu
  have hdet : (x+y) 3 1 * (x+y) 4 2 = (x+y) 3 2 * (x+y) 4 1 := by
    rw [hu, entry u t 3 1 (by decide), entry u t 4 2 (by decide),
      entry u t 3 2 (by decide), entry u t 4 1 (by decide)]
    ring
  unfold x y at hdet
  simp only [Matrix.add_apply, entry _ _ 3 _ (by decide), entry _ _ 4 _ (by decide)] at hdet
  norm_num [a,b,z,w,unitRow,Matrix.single_apply,
    show (2 : Fin 5) ≠ 1 by decide, show (1 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 3 by decide, show (3 : Fin 5) ≠ 4 by decide] at hdet

def conjugate (a : rows) (x : MatrixLie) :=
  (1 + (a : MatrixLie)) * x * (1 - (a : MatrixLie))

lemma conj_zero (x : MatrixLie) : conjugate 0 x = x := by
  simp [conjugate]

lemma conj_add (a b : rows) (x : MatrixLie) :
    conjugate (a+b) x = conjugate a (conjugate b x) := by
  have hp : (1+(a : MatrixLie)) * (1+(b : MatrixLie)) = 1+((a+b : rows) : MatrixLie) := by
    rw [add_mul, one_mul, mul_add, mul_one, nil]
    change _ = 1 + ((a : MatrixLie) + (b : MatrixLie))
    abel
  have hm : (1-(b : MatrixLie)) * (1-(a : MatrixLie)) = 1-((a+b : rows) : MatrixLie) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, nil]
    change _ = 1 - ((a : MatrixLie) + (b : MatrixLie))
    abel
  unfold conjugate
  rw [← hp, ← hm]
  simp only [mul_assoc]

lemma conj_mul (a : rows) (x y : MatrixLie) :
    conjugate a (x*y) = conjugate a x * conjugate a y := by
  have h : (1-(a : MatrixLie)) * (1+(a : MatrixLie)) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, nil, add_zero, add_sub_cancel_right]
  simp only [conjugate, mul_assoc]
  rw [← mul_assoc (1-(a : MatrixLie)) (1+(a : MatrixLie)), h, one_mul]

def conjEquiv (a : rows) : MatrixLie ≃ₗ⁅ℝ⁆ MatrixLie where
  toFun := conjugate a
  invFun := conjugate (-a)
  left_inv x := by rw [← conj_add, neg_add_cancel, conj_zero]
  right_inv x := by rw [← conj_add, add_neg_cancel, conj_zero]
  map_add' x y := by simp [conjugate, mul_add, add_mul]
  map_smul' r x := by simp [conjugate]
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      ← conj_mul, ← conj_mul]
    simp [conjugate, mul_sub, sub_mul]
    abel

lemma conj_fix (a b : rows) : conjEquiv a (b : MatrixLie) = (b : MatrixLie) := by
  change conjugate a (b : MatrixLie) = _
  rw [conjugate, add_mul, one_mul, nil, add_zero, mul_sub, mul_one, nil, sub_zero]

open VectorField

lemma tangent_zero {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v w : AddGroupLieAlgebra 𝓘(ℝ, U) U) : ⁅v,w⁆ = 0 := by
  have hc (u : AddGroupLieAlgebra 𝓘(ℝ, U) U) :
      (show U → U from addInvariantVectorField u) = Function.const U (show U from u) := by
    funext x
    simp only [addInvariantVectorField, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) (0 : U)).const_add x).fderiv
      (show U from u)
  rw [AddGroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ,
    mlieBracketWithin_eq_lieBracketWithin]
  have hz (f g : U → U) (a b : U) (h : f = Function.const U a) (t : g = Function.const U b) :
      lieBracketWithin ℝ f g Set.univ 0 = 0 := by
    simp [h, t, lieBracketWithin]
  exact hz _ _ _ _ (hc v) (hc w)

def tangentEquiv : AddGroupLieAlgebra 𝓘(ℝ, rows) rows ≃ₗ⁅ℝ⁆ rows where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' {x y} := by
    rw [tangent_zero]
    have hz (a b : rows) : ⁅a,b⁆ = 0 := by
      apply Subtype.ext
      change ⁅(a : MatrixLie), (b : MatrixLie)⁆ = (0 : MatrixLie)
      rw [LieRing.of_associative_ring_bracket, nil, nil, sub_self]
    exact (hz x y).symm

def rowIncl : rows →L[ℝ] MatrixLie := rows.toSubmodule.subtypeL

lemma conj_smooth : ContDiff ℝ ⊤ (fun p : rows × MatrixLie => conjEquiv p.1 p.2) := by
  change ContDiff ℝ ⊤ (fun p : rows × MatrixLie =>
    (1 + rowIncl p.1) * p.2 * (1 - rowIncl p.1))
  fun_prop

lemma conj_deriv (x : MatrixLie) (v : AddGroupLieAlgebra 𝓘(ℝ, rows) rows) :
    mfderiv 𝓘(ℝ, rows) 𝓘(ℝ, MatrixLie) (fun a => conjEquiv a x) 0 v =
      ⁅(tangentEquiv v : MatrixLie), x⁆ := by
  rw [mfderiv_eq_fderiv]
  have h1 := hasFDerivAt_const (𝕜 := ℝ) (1 : MatrixLie) (0 : rows)
  have ha := rowIncl.hasFDerivAt (x := 0)
  have hd := ((h1.add ha).mul_const' x).mul' (h1.sub ha)
  have ht := DFunLike.congr_fun hd.fderiv (v : rows)
  change fderiv ℝ (fun a : rows => (1 + rowIncl a) * x * (1 - rowIncl a)) 0 (v : rows) =
    rowIncl (v : rows) * x - x * rowIncl (v : rows)
  refine ht.trans ?_
  change (1 + rowIncl 0) * x * (0 - rowIncl v) + (0 + rowIncl v) * x * (1 - rowIncl 0) =
    rowIncl v * x - x * rowIncl v
  simp [sub_eq_add_neg, add_comm]

end BracketExample

end RelativeCE
open RelativeCE

theorem OMA.solution : type_of% @OMA.S_mo_289096_c2.main := by
  constructor
  · intro L M _ _ _ _ _ _ k
    refine ⟨fun _ _ => Submodule.Quotient.eq k.toSubmodule,
      ⟨quotientLie k, fun _ _ => rfl, ?_⟩, lie_complex k⟩
    exact fun _ f => lie_descent k (quotientAd k) (fun _ _ => rfl) f
  constructor
  · intro L M E H _ _ _ _ _ _ _ _ _ _ _ _ _ k e A B h
    let R := quotientRep k A (algebraic_stable h)
    refine ⟨⟨R, fun _ _ => rfl, ?_⟩, fun _ f => algebraic_lie h f, algebraic_complex h⟩
    exact fun _ f => algebraic_descent R (fun _ _ => rfl) f
  constructor
  · intro V W E H _ _ _ _ _ _ _ _ _ _ _ _ k e A B h
    let R := quotientRep k A (stable h)
    refine ⟨⟨R, fun _ _ => rfl, ?_⟩, fun _ f => group_basic_lie h f, group_complex h⟩
    exact fun _ f => group_descent R (fun _ _ => rfl) f
  · exact ⟨rows, conjEquiv, tangentEquiv, inferInstance, fun _ => rfl, conj_zero,
      conj_add, conj_fix, conj_smooth, conj_deriv, nontrans⟩

end

