import OMAStatements.S_mo_108588_c2

namespace OMA.S_mo_108588_c2
open Line Form

section Cartesian
variable {K : Type} [Field K]

def slope : Line K → Option K
  | vert _ => none
  | graph m _ => some m

theorem lineEq {k l : Line K} {p} (h : slope k = slope l) (hk : (cart K).inc p k)
    (hl : (cart K).inc p l) : k = l := by
  rcases k with x | ⟨m,b⟩ <;> rcases l with y | ⟨n,c⟩ <;> cases h
  · exact congrArg vert (hk.symm.trans hl)
  · exact congrArg _ (add_left_cancel (hk.symm.trans hl))

theorem par_iff (k l : Line K) : parallel (cart K) k l ↔ slope k = slope l := by
  refine ⟨?_, fun h => or_iff_not_imp_left.2 fun n ⟨_, hk, hl⟩ => n (lineEq h hk hl)⟩
  rintro (rfl | h)
  · rfl
  by_contra n
  apply h
  rcases k with x | ⟨m,b⟩ <;> rcases l with y | ⟨m',c⟩
  · exact (n rfl).elim
  · exact ⟨(x,m'*x+c), rfl, rfl⟩
  · exact ⟨(y,m*y+b), rfl, rfl⟩
  · obtain ⟨x,hx⟩ : ∃ x, x*(m-m') = c-b :=
      ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 (mt (congrArg some) n))⟩
    exact ⟨(x,m*x+b), rfl, show _ = _ by linear_combination hx⟩

theorem affineCart (K : Type) [Field K] : Affine (cart K) := by
  refine ⟨?_, ?_, ⟨vert 0, (1,0), one_ne_zero⟩, ?_⟩
  · rintro ⟨x,y⟩ ⟨u,v⟩ hne
    by_cases h : x = u
    · subst u
      refine ⟨vert x, ⟨rfl, rfl⟩, ?_⟩
      rintro (z | ⟨m,b⟩) ⟨h₁,h₂⟩
      · exact congrArg vert h₁.symm
      · exact (hne (Prod.ext rfl (h₁.trans h₂.symm))).elim
    · have h' := sub_ne_zero.2 h
      refine ⟨graph ((y-v)/(x-u)) (y-(y-v)/(x-u)*x), ⟨(add_sub_cancel ..).symm, ?_⟩, ?_⟩
      · show _ = _
        field_simp
        ring
      rintro (z | ⟨n,c⟩) ⟨h₁ : _ = _, h₂ : _ = _⟩
      · exact (h (h₁.trans h₂.symm)).elim
      · exact lineEq (congrArg some ((eq_div_iff h').2 (by linear_combination h₂ - h₁))) h₁
          (add_sub_cancel ..).symm
  · rintro (x | ⟨m,b⟩)
    exacts [⟨(x,0), (x,1), rfl, rfl, mt (congrArg Prod.snd) zero_ne_one⟩,
      ⟨(0,m*0+b), (1,m*1+b), rfl, rfl, mt (congrArg Prod.fst) zero_ne_one⟩]
  · intro l p
    obtain ⟨m, hp, h⟩ : ∃ m, (cart K).inc p m ∧ slope l = slope m := by
      rcases l with z | ⟨m,b⟩
      exacts [⟨vert p.1, rfl, rfl⟩, ⟨graph m (p.2-m*p.1), (add_sub_cancel ..).symm, rfl⟩]
    exact ⟨m, ⟨hp, (par_iff ..).2 h⟩,
      fun k hk => lineEq (((par_iff ..).1 hk.2).symm.trans h) hk.1 hp⟩

end Cartesian


theorem realOrder : OrderPart E euclid := by
  refine ⟨fun a c h => ⟨midpoint (P := ℝ × ℝ) ℝ a c, ⟨2⁻¹, by norm_num, by norm_num, add_comm .., add_comm ..⟩,
    mt (midpoint_eq_left_iff ℝ (P := ℝ × ℝ)).1 h,
    mt (midpoint_eq_right_iff ℝ (P := ℝ × ℝ)).1 h⟩, ?_⟩
  rintro a b c (z | ⟨m,d⟩) ⟨k,-,-,hs,ht⟩ (h₁ : _ = _) (h₂ : _ = _) <;> show _ = _
  · rw [hs,h₁,h₂]; ring
  · rw [hs,ht,h₁,h₂]; ring

def three : Sentence false :=
  .exL (.exP (.exP (.exP (
    .both (.onLine none none) (
    .both (.onLine (some none) none) (
    .both (.onLine (some (some none)) none) (
    .both (.neg (.eqP none (some none))) (
    .both (.neg (.eqP none (some (some none)))) (
    .neg (.eqP (some none) (some (some none))))))))))))

theorem fromOrder (M : Plane) (D : Extra M) (ha : Affine M) (ho : OrderPart M D) :
    models M three := by
  obtain ⟨l,-⟩ := ha.2.2.1
  obtain ⟨a,c,hl,hr,hne⟩ := ha.2.1 l
  obtain ⟨b,hb,h₁,h₂⟩ := ho.1 a c hne
  exact ⟨l,a,b,c,hr,ho.2 a b c l hb hl hr,hl,h₂.symm,hne.symm,h₁⟩


theorem fourPoints : ¬ models (cart (ZMod 2)) three := by
  rintro ⟨l,a,b,c,hc,hb,ha,hcb,hca,hba⟩
  obtain ⟨f,hf⟩ : ∃ f : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ p q, (cart _).inc p l → (cart _).inc q l → f p = f q → p = q := by
    rcases l with w | ⟨m,k⟩
    exacts [⟨Prod.snd, fun p q hp hq => Prod.ext (hp.trans hq.symm)⟩,
      ⟨Prod.fst, fun p q hp hq e => Prod.ext e (hp.trans (e ▸ hq.symm))⟩]
  have key : ∀ x y z : ZMod 2, z = y ∨ z = x ∨ y = x := by decide
  rcases key (f a) (f b) (f c) with e | e | e
  exacts [hcb (hf _ _ hc hb e), hca (hf _ _ hc ha e), hba (hf _ _ hb ha e)]


section Translation
variable {X Y U V : Type}

theorem push_map {A B C : Type} (p : B → C) (u : A → B) (x : C) :
    (fun i => push p x (Option.map u i)) = push (fun j => p (u j)) x := by
  funext i
  cases i <;> rfl

theorem rename_ok {M : Plane} (D : Extra M) {r : Bool}
    (p : U → M.P) (l : V → M.L) (u : X → U) (v : Y → V) (s : Form false X Y) :
    eval D p l (renamePure (r := r) u v s) ↔
      eval (blank M) (fun i => p (u i)) (fun j => l (v j)) s := by
  induction s generalizing U V <;> first | contradiction | simp_all [renamePure, eval, push_map]

theorem map_args {A B : Type} (p : A → B) (a b c d : A) :
    (fun i => p (args a b c d i)) = args (p a) (p b) (p c) (p d) := by
  funext i
  cases i <;> rfl

theorem translate_ok (T : Templates) (M : Plane) (p : U → M.P) (l : V → M.L)
    (u : X → U) (v : Y → V) (f : Arg → V) (s : Form true X Y) :
    eval (blank M) p l (translate T u v f s) ↔
    eval (interpret T M (fun i => l (f i))) (fun i => p (u i)) (fun j => l (v j)) s := by
  induction s generalizing U V <;>
    simp_all [translate, eval, rename_ok, map_args, interpret, push_map] <;> rfl

theorem bundle_ok (T : Templates) (M : Plane) (l : Four → M.L) (Γ : List (Sentence true)) :
    eval (blank M) Empty.elim l (bundle T Γ) ↔
      ∀ s ∈ Γ, holds (interpret T M (fun i => l (names i))) s := by
  have he : (fun i => l (Empty.elim i)) = Empty.elim := Subsingleton.elim ..
  induction Γ <;> simp [bundle, eval, translate_ok, holds, he, *]

theorem compile_ok (T : Templates) (M : Plane) (Γ : List (Sentence true)) :
    models M (compileList T Γ) ↔ ∃ f : Arg → M.L, ∀ s ∈ Γ, holds (interpret T M f) s := by
  simp only [models, holds, compileList, eval, bundle_ok]
  refine ⟨fun ⟨_,_,_,_,h⟩ => ⟨_,h⟩, fun ⟨f,h⟩ => ⟨f .d, f .c, f .b, f .a, ?_⟩⟩
  convert h
  cases ‹Arg› <;> rfl

end Translation


theorem transfer (T : Templates) (hT : ∃ f, interpret T E f = euclid)
    (A : Set (Sentence true)) (hA : PresentsEuclid A) (s : Sentence false) :
    entails (scheme T A) s ↔ models E s := by
  obtain ⟨f,hf⟩ := hT
  constructor
  · rintro ⟨Δ,hΔ,h⟩
    refine h E fun a ha => ?_
    obtain ⟨Γ,hΓ,rfl⟩ := hΔ a ha
    exact (compile_ok ..).2 ⟨f, hf ▸ fun b hb => hA.1 b (hΓ b hb)⟩
  · intro hs
    obtain ⟨Γ,hΓ,h⟩ := hA.2 (renamePure id id s) ((rename_ok ..).2 hs)
    refine ⟨[compileList T Γ], List.forall_mem_singleton.2 ⟨Γ,hΓ,rfl⟩, fun M hM => ?_⟩
    obtain ⟨g,hg⟩ := (compile_ok ..).1 (hM _ (List.mem_singleton_self _))
    exact (rename_ok ..).1 (h M _ hg)


/- 四条参数线依次是 x = 0、y = 0、x+y = 0、x = 1。
   用任意点的横坐标表示一个数。平行线可比较横坐标、纵坐标及坐标和。 -/
noncomputable def axes : Arg → E.L :=
  args (vert 0) (graph 0 0) (graph (-1) 0) (vert 1)

abbrev Pt := E.P
abbrev Test (X : Type) := Form false X Arg

section Geometry
variable {X : Type}
def direction (k : Arg) (a b : X) : Test X :=
  .exL (.both (.onLine a none) (.both (.onLine b none)
    (.neg (.both (.neg (.eqL (some k) none))
      (.exP (.both (.onLine none (some k)) (.onLine none none)))))))

theorem dir_ok (p : X → Pt) (k : Arg) (a b : X) :
    eval (blank E) p axes (direction k a b) ↔
      ∃ l : E.L, E.inc (p a) l ∧ E.inc (p b) l ∧ parallel E (axes k) l := by
  simp only [direction, eval, push, parallel, not_and_or, not_not]

theorem sameX (p : X → Pt) (a b : X) :
    eval (blank E) p axes (direction .a a b) ↔ (p a).1 = (p b).1 := by
  rw [dir_ok]
  refine ⟨?_, fun h => ⟨vert (p b).1,h,rfl,(par_iff ..).2 rfl⟩⟩
  rintro ⟨x | ⟨m,c⟩,h₁,h₂,h⟩
  · exact Eq.trans h₁ (Eq.symm h₂)
  · cases (par_iff ..).1 h

theorem sameSlope (p : X → Pt) (k : Arg) (a b : X) (m : ℝ) (hk : axes k = graph m 0) :
    eval (blank E) p axes (direction k a b) ↔ (p a).2 - m*(p a).1 = (p b).2 - m*(p b).1 := by
  rw [dir_ok,hk]
  constructor
  · rintro ⟨x | ⟨n,c⟩,h₁ : _ = _,h₂ : _ = _,h⟩ <;> cases (par_iff ..).1 h
    rw [h₁,h₂]
    ring
  · exact fun h => ⟨graph m ((p b).2 - m*(p b).1), show _ = _ by linear_combination h,
      (add_sub_cancel ..).symm, (par_iff ..).2 rfl⟩

theorem sameY (p : X → Pt) (a b : X) :
    eval (blank E) p axes (direction .b a b) ↔ (p a).2 = (p b).2 := by
  simpa using sameSlope p .b a b 0 rfl

theorem sameSum (p : X → Pt) (a b : X) :
    eval (blank E) p axes (direction .c a b) ↔ (p a).1 + (p a).2 = (p b).1 + (p b).2 := by
  simpa [add_comm] using sameSlope p .c a b (-1) rfl


def swapCoord (a b : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .a) (
    .both (.onLine (some none) .b) (
    .both (direction .b none (some (some a))) (
    .both (direction .a (some none) (some (some b)))
          (direction .c none (some none)))))))

theorem swap_ok (p : X → Pt) (a b : X) :
    eval (blank E) p axes (swapCoord a b) ↔ (p a).2 = (p b).1 := by
  simp only [swapCoord, eval, sameX, sameY, sameSum, push]
  constructor
  · rintro ⟨q,r,h₁ : _ = _,h₂ : _ = _,h₃,h₄,h₅⟩
    linarith
  · exact fun h => ⟨((p b).1,0),(0,(p a).2),rfl,show _ = _ by simp,rfl,rfl,by simpa using h⟩

def plus (a b c : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .b) (
    .both (direction .a none (some (some c))) (
    .both (direction .a (some none) (some (some a))) (
    .both (swapCoord (some none) (some (some b)))
          (direction .c none (some none)))))))

theorem plus_ok (p : X → Pt) (a b c : X) :
    eval (blank E) p axes (plus a b c) ↔ (p c).1 = (p a).1 + (p b).1 := by
  simp only [plus, eval, sameX, swap_ok, sameSum, push]
  constructor
  · rintro ⟨q,r,h₁ : _ = _,h₂,h₃,h₄,h₅⟩
    linarith
  · exact fun h => ⟨((p a).1,(p b).1),((p c).1,0),show _ = _ by simp,rfl,rfl,rfl,by simpa using h⟩


def radial (a b : X) : Test X :=
  .exP (.both (.onLine none .a) (.both (.onLine none .b)
    (.exL (.both (.onLine none none) (.both (.onLine (some a) none)
      (.onLine (some b) none))))))

theorem radial_ok (p : X → Pt) (a b : X) (ha : (p a).1 = 1) :
    eval (blank E) p axes (radial a b) ↔ (p b).2 = (p a).2 * (p b).1 := by
  simp only [radial, eval, push]
  constructor
  · rintro ⟨o,hx : _ = _,hy : _ = _,x | ⟨m,c⟩,ho : _ = _,h₁ : _ = _,h₂ : _ = _⟩ <;> simp_all
  · exact fun h => ⟨(0,0),rfl,show _ = _ by simp,graph (p a).2 0,
      show _ = _ by simp,show _ = _ by simp [ha],show _ = _ by simp [h]⟩

def times (a b c : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .d) (
    .both (swapCoord none (some (some a))) (
    .both (direction .a (some none) (some (some b))) (
    .both (swapCoord (some none) (some (some c)))
          (radial none (some none)))))))

theorem times_ok (p : X → Pt) (a b c : X) :
    eval (blank E) p axes (times a b c) ↔ (p c).1 = (p a).1 * (p b).1 := by
  simp only [times, eval, sameX, swap_ok, push]
  constructor
  · rintro ⟨q,r,h₁,h₂,h₃,h₄,h₅⟩
    have h : q.2 = r.2*q.1 := (radial_ok (push (push p q) r) none _ h₁).1 h₅
    rwa [h₂,h₃,h₄] at h
  · exact fun h => ⟨((p b).1,(p c).1),(1,(p a).1),rfl,rfl,rfl,rfl,(radial_ok _ _ _ rfl).2 h⟩

end Geometry


inductive Op where
  | add | sub | mul

def opVal : Op → ℝ → ℝ → ℝ
  | .add => fun x y => x+y
  | .sub => fun x y => x-y
  | .mul => fun x y => x*y

def relation {X : Type} (o : Op) (a b c : X) : Test X :=
  match o with
  | .add => plus a b c
  | .sub => plus c b a
  | .mul => times a b c

theorem relation_ok {X : Type} (p : X → Pt) (o : Op) (a b c : X) :
    eval (blank E) p axes (relation o a b c) ↔ (p c).1 = opVal o (p a).1 (p b).1 := by
  cases o <;> simp [relation, plus_ok, times_ok, opVal, eq_sub_iff_add_eq, eq_comm]

inductive Expr2 (A : Type) where
  | x : A → Expr2 A
  | y : A → Expr2 A
  | one : Expr2 A
  | bin : Op → Expr2 A → Expr2 A → Expr2 A

def value {A : Type} (p : A → Pt) : Expr2 A → ℝ
  | .x i => (p i).1
  | .y i => (p i).2
  | .one => 1
  | .bin o s t => opVal o (value p s) (value p t)

def represents {A X : Type} (u : A → X) (z : X) : Expr2 A → Test X
  | .x i => direction .a z (u i)
  | .y i => swapCoord (u i) z
  | .one => .onLine z .d
  | .bin o s t =>
    .exP (.exP (.both (represents (fun i => some (some (u i))) (some none) s)
      (.both (represents (fun i => some (some (u i))) none t)
        (relation o (some none) none (some (some z))))))

theorem represents_ok {A X : Type} (p : X → Pt) (u : A → X) (z : X) (t : Expr2 A) :
    eval (blank E) p axes (represents u z t) ↔ (p z).1 = value (fun i => p (u i)) t := by
  induction t generalizing X with
  | x i => exact sameX ..
  | y i => exact (swap_ok p (u i) z).trans eq_comm
  | one => rfl
  | bin o a b ih ig =>
    simp only [represents, eval, ih, ig, relation_ok, push, value]
    refine ⟨fun ⟨s,t,hs,ht,h⟩ => ?_, fun h => ⟨(_,0),(_,0),rfl,rfl,h⟩⟩
    rwa [hs,ht] at h

def equation {A : Type} (s t : Expr2 A) : Test A :=
  .exP (.both (represents some none s) (represents some none t))

theorem equation_ok {A : Type} (p : A → Pt) (s t : Expr2 A) :
    eval (blank E) p axes (equation s t) ↔ value p s = value p t := by
  simp only [equation, eval, represents_ok, push]
  exact ⟨fun ⟨_,h,k⟩ => h.symm.trans k, fun h => ⟨(_,0),rfl,h⟩⟩


def squared {A : Type} (t : Expr2 A) : Expr2 A := .bin .mul t t

def distExpr (i j : Arg) : Expr2 Arg :=
  .bin .add (squared (.bin .sub (.x i) (.x j))) (squared (.bin .sub (.y i) (.y j)))

def congTest : Test Arg := equation (distExpr .a .b) (distExpr .c .d)

theorem cong_ok (a b c d : Pt) :
    eval (blank E) (args a b c d) axes congTest ↔ sqDist a b = sqDist c d := by
  simp only [congTest, equation_ok, distExpr, squared, value, opVal, args, sqDist, pow_two]

abbrev BVar := Option (Option Arg)

def affineExpr (coord : BVar → Expr2 BVar) : Test BVar :=
  let a := coord (some (some .a))
  let b := coord (some (some .b))
  let c := coord (some (some .c))
  equation b (.bin .add a (.bin .mul (squared (.x none)) (.bin .sub c a)))

def betTest : Test Arg :=
  .exP (.exP (.both
    (equation (.bin .add (squared (.x none)) (squared (.x (some none)))) .one)
    (.both (affineExpr .x) (affineExpr .y))))

theorem bet_ok (a b c : Pt) :
    eval (blank E) (args a b c c) axes betTest ↔ euclid.bet a b c := by
  simp only [betTest, eval, affineExpr, equation_ok, squared, value, opVal, push, args]
  constructor
  · rintro ⟨v,u,h,hx,hy⟩
    exact ⟨u.1*u.1,mul_self_nonneg _,by nlinarith [mul_self_nonneg v.1],hx,hy⟩
  · rintro ⟨t,ht,ht',hx,hy⟩
    refine ⟨(Real.sqrt (1-t),0),(Real.sqrt t,0),?_⟩
    simp only [Real.mul_self_sqrt ht, Real.mul_self_sqrt (sub_nonneg.2 ht')]
    exact ⟨by ring,hx,hy⟩


def rules : Templates := ⟨betTest,congTest⟩

theorem standard : interpret rules E axes = euclid :=
  congrArg₂ (@Extra.mk E) (funext₃ fun a b c => propext (bet_ok a b c))
    (funext fun a => funext₃ fun b c d => propext (cong_ok a b c d))


/- 把第一问的两组公理分别写成闭句，逐一核对其语义。 -/
section Fragments
variable {r : Bool} {X Y : Type}

def everyP (s : Form r (Option X) Y) : Form r X Y := .neg (.exP (.neg s))
def everyL (s : Form r X (Option Y)) : Form r X Y := .neg (.exL (.neg s))
def impF (s t : Form r X Y) : Form r X Y := .neg (.both s (.neg t))
def parF (l m : Y) : Form false X Y :=
  impF (.neg (.eqL l m)) (.neg (.exP (.both (.onLine none l) (.onLine none m))))

def joinF {X Y : Type} (a b : X) (k : Y) : Form false X Y :=
  .both (.onLine a k) (.onLine b k)

def incidencePart : Sentence false :=
  .both
    (everyP (everyP (impF (.neg (.eqP (some none) none))
      (.exL (.both (joinF (some none) none none)
        (everyL (impF (joinF (some none) none none) (.eqL none (some none)))))))))
    (.both
      (everyL (.exP (.exP (.both (.onLine (some none) none)
        (.both (.onLine none none) (.neg (.eqP (some none) none)))))))
      (.both
        (.exL (.exP (.neg (.onLine none none))))
        (everyL (everyP (.exL (.both
          (.both (.onLine none none) (parF (some none) none))
          (everyL (impF (.both (.onLine none none) (parF (some (some none)) none))
            (.eqL none (some none))))))))))

def orderSentence : Sentence true :=
  .both
    (everyP (everyP (impF (.neg (.eqP (some none) none))
      (.exP (.both (.between rfl (some (some none)) none (some none))
        (.both (.neg (.eqP none (some (some none)))) (.neg (.eqP none (some none)))))))))
    (everyP (everyP (everyP (everyL
      (impF (.between rfl (some (some none)) (some none) none)
        (impF (.onLine (some (some none)) none)
          (impF (.onLine none none) (.onLine (some none) none))))))))

theorem incidence_ok (M : Plane) : models M incidencePart ↔ Affine M := by
  simp only [models, holds, incidencePart, joinF, everyP, everyL, impF, parF, eval, push,
    Affine, parallel, ExistsUnique, ne_eq, not_exists, not_forall, not_and, exists_prop,
    not_not, or_iff_not_imp_left]

theorem order_ok (M : Plane) (D : Extra M) : holds D orderSentence ↔ OrderPart M D := by
  simp only [holds, orderSentence, everyP, everyL, impF, eval, push, OrderPart, ne_eq,
    not_exists, not_forall, not_and, exists_prop, not_not]

theorem independent : ¬ entails {incidencePart} three :=
  fun ⟨_,hΔ,h⟩ => fourPoints (h _ fun a ha => hΔ a ha ▸ (incidence_ok _).2 (affineCart _))

end Fragments

end OMA.S_mo_108588_c2

open OMA.S_mo_108588_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108588_c2.main := by
  have h : ∃ f, interpret rules E f = euclid := ⟨axes,standard⟩
  exact ⟨⟨affineCart ℝ,realOrder,incidencePart,orderSentence,three,incidence_ok,order_ok,
    fromOrder E euclid (affineCart ℝ) realOrder,
    fun M D hi ho => fromOrder M D ((incidence_ok M).1 hi) ((order_ok M D).1 ho),independent⟩,
    rules,h,compile_ok rules,transfer rules h⟩
