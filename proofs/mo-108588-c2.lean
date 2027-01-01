import OMAStatements.S_mo_108588_c2

open OMA.S_mo_108588_c2
namespace IncidenceProof
open Line Form

section Cartesian
variable {K : Type} [Field K]

theorem parVV (u v : K) : parallel (cart K) (vert u) (vert v) := by
  by_cases h : u = v
  · exact Or.inl (congrArg vert h)
  · right
    rintro ⟨p, hp, hq⟩
    exact h (Eq.trans (Eq.symm hp) hq)

theorem notVG (x m b : K) : ¬ parallel (cart K) (vert x) (graph m b) := by
  rintro (h | h)
  · cases h
  · exact h ⟨(x, m*x+b), rfl, rfl⟩

theorem notGV (m b x : K) : ¬ parallel (cart K) (graph m b) (vert x) := by
  rintro (h | h)
  · cases h
  · exact h ⟨(x, m*x+b), rfl, rfl⟩

theorem parGG (m b n c : K) :
    parallel (cart K) (graph m b) (graph n c) ↔ m = n := by
  constructor
  · rintro (h | h)
    · cases h
      rfl
    · by_contra he
      let x := (c - b) / (m - n)
      have hx : x * (m - n) = c - b := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
      refine h ⟨(x, m*x+b), rfl, ?_⟩
      change m*x+b = n*x+c
      linear_combination hx
  · rintro rfl
    by_cases h : b = c
    · subst c
      exact Or.inl rfl
    · right
      rintro ⟨⟨x,y⟩, h₁, h₂⟩
      change y = m*x+b at h₁
      change y = m*x+c at h₂
      exact h (add_left_cancel (h₁.symm.trans h₂))

theorem affineCart (K : Type) [Field K] : Affine (cart K) := by
  refine ⟨?_, ?_, ⟨vert 0, (1,0), one_ne_zero⟩, ?_⟩
  · rintro ⟨x,y⟩ ⟨u,v⟩ hne
    by_cases h : x = u
    · subst u
      refine ⟨vert x, ⟨rfl, rfl⟩, ?_⟩
      rintro (z | ⟨m,b⟩) ⟨h₁,h₂⟩
      · exact congrArg vert (Eq.symm h₁)
      · change y = m*x+b at h₁
        change v = m*x+b at h₂
        exact (hne (Prod.ext rfl (h₁.trans h₂.symm))).elim
    · let m := (y-v)/(x-u)
      have hm : m*(x-u) = y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
      refine ⟨graph m (y-m*x), ⟨?_, ?_⟩, ?_⟩
      · change y = m*x+(y-m*x)
        ring
      · change v = m*u+(y-m*x)
        linear_combination hm
      · rintro (z | ⟨n,c⟩) ⟨h₁,h₂⟩
        · exact (h (Eq.trans h₁ (Eq.symm h₂))).elim
        · change y = n*x+c at h₁
          change v = n*u+c at h₂
          have hn : n = m := by
            apply mul_right_cancel₀ (sub_ne_zero.mpr h)
            linear_combination -h₁ + h₂ - hm
          subst n
          have hc : c = y-m*x := by linear_combination -h₁
          rw [hc]
  · intro l
    cases l with
    | vert x => exact ⟨(x,0), (x,1), rfl, rfl, fun h => zero_ne_one (congrArg Prod.snd h)⟩
    | graph m b =>
      exact ⟨(0,m*0+b), (1,m*1+b), rfl, rfl, fun h => zero_ne_one (congrArg Prod.fst h)⟩
  · rintro l ⟨x,y⟩
    cases l with
    | vert z =>
      refine ⟨vert x, ⟨rfl, parVV _ _⟩, ?_⟩
      intro k hk
      cases k with
      | vert w => exact congrArg vert (Eq.symm hk.1)
      | graph m b => exact (notVG _ _ _ hk.2).elim
    | graph m b =>
      refine ⟨graph m (y-m*x), ⟨?_, (parGG ..).mpr rfl⟩, ?_⟩
      · change y = m*x+(y-m*x)
        ring
      intro k hk
      cases k with
      | vert z => exact (notGV _ _ _ hk.2).elim
      | graph n c =>
        obtain rfl := (parGG ..).mp hk.2
        have he : y = m*x+c := hk.1
        have hc : c = y-m*x := by linear_combination -he
        rw [hc]

end Cartesian


theorem realOrder : OrderPart E euclid := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    refine ⟨((x+u)/2, (y+v)/2), ⟨1/2, by norm_num, by norm_num, ?_, ?_⟩, ?_, ?_⟩
    · change (x+u)/2 = x + 1/2*(u-x)
      ring
    · change (y+v)/2 = y + 1/2*(v-y)
      ring
    · intro he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact h (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
    · intro he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact h (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  · rintro ⟨x,y⟩ ⟨s,t⟩ ⟨u,v⟩ l ⟨k,_,_,hs,ht⟩ h₁ h₂
    change s = x+k*(u-x) at hs
    change t = y+k*(v-y) at ht
    cases l with
    | vert z =>
      change x = z at h₁
      change u = z at h₂
      change s = z
      rw [hs,h₁,h₂]
      ring
    | graph m b =>
      change y = m*x+b at h₁
      change v = m*u+b at h₂
      change t = m*s+b
      rw [hs,ht,h₁,h₂]
      ring

def three : Sentence false :=
  .exL (.exP (.exP (.exP (
    .both (.onLine none none) (
    .both (.onLine (some none) none) (
    .both (.onLine (some (some none)) none) (
    .both (.neg (.eqP none (some none))) (
    .both (.neg (.eqP none (some (some none)))) (
    .neg (.eqP (some none) (some (some none))))))))))))

theorem three_iff (M : Plane) : models M three ↔
    ∃ (l : M.L) (a b c : M.P), M.inc c l ∧ M.inc b l ∧ M.inc a l ∧
      c ≠ b ∧ c ≠ a ∧ b ≠ a := by
  simp only [models, holds, three, eval, push, ne_eq]

theorem fromOrder (M : Plane) (D : Extra M) (ha : Affine M) (ho : OrderPart M D) :
    models M three := by
  obtain ⟨l,_,_⟩ := ha.2.2.1
  obtain ⟨a,c,hl,hr,hne⟩ := ha.2.1 l
  obtain ⟨b,hb,h₁,h₂⟩ := ho.1 a c hne
  exact (three_iff M).mpr ⟨l,a,b,c,hr,ho.2 a b c l hb hl hr,hl,h₂.symm,hne.symm,h₁⟩


theorem fourPoints : ¬ models (cart (ZMod 2)) three := by
  intro h
  have pigeon : ∀ x y z : ZMod 2, z = y ∨ z = x ∨ y = x := by decide
  obtain ⟨l,⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,hc,hb,ha,hcb,hca,hba⟩ := (three_iff _).mp h
  cases l with
  | vert w =>
    change z = w at hc
    change y = w at hb
    change x = w at ha
    subst z y x
    rcases pigeon a b c with e | e | e
    · exact hcb (Prod.ext rfl e)
    · exact hca (Prod.ext rfl e)
    · exact hba (Prod.ext rfl e)
  | graph m k =>
    change c = m*z+k at hc
    change b = m*y+k at hb
    change a = m*x+k at ha
    subst c b a
    rcases pigeon x y z with e | e | e
    · subst z; exact hcb rfl
    · subst z; exact hca rfl
    · subst y; exact hba rfl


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
  induction s generalizing U V with
  | between h | congruent h => cases h
  | neg f ih => simp only [renamePure, eval, ih]
  | both f g ih ig => simp only [renamePure, eval, ih, ig]
  | exP f ih | exL f ih => simp only [renamePure, eval, ih, push_map]
  | _ => rfl

theorem map_args {A B : Type} (p : A → B) (a b c d : A) :
    (fun i => p (args a b c d i)) = args (p a) (p b) (p c) (p d) := by
  funext i
  cases i <;> rfl

theorem translate_ok (T : Templates) (M : Plane) (p : U → M.P) (l : V → M.L)
    (u : X → U) (v : Y → V) (f : Arg → V) (s : Form true X Y) :
    eval (blank M) p l (translate T u v f s) ↔
    eval (interpret T M (fun i => l (f i))) (fun i => p (u i)) (fun j => l (v j)) s := by
  induction s generalizing U V with
  | between | congruent => simp only [OMA.S_mo_108588_c2.translate, eval, rename_ok, map_args, interpret]
  | neg s ih => simp only [OMA.S_mo_108588_c2.translate, eval, ih]
  | both s t ih ig => simp only [OMA.S_mo_108588_c2.translate, eval, ih, ig]
  | exP s ih | exL s ih => simp only [OMA.S_mo_108588_c2.translate, eval, ih, push_map] <;> try rfl
  | _ => rfl

theorem bundle_ok (T : Templates) (M : Plane) (l : Four → M.L) (Γ : List (Sentence true)) :
    eval (blank M) Empty.elim l (bundle T Γ) ↔
      ∀ s ∈ Γ, holds (interpret T M (fun i => l (names i))) s := by
  induction Γ with
  | nil => simp [bundle, eval]
  | cons s Γ ih =>
    have he : (fun i : Empty => l (Empty.elim i)) = Empty.elim := funext fun i => nomatch i
    simp only [bundle, eval, translate_ok, he, id_eq, ih, List.forall_mem_cons, holds]

theorem compile_ok (T : Templates) (M : Plane) (Γ : List (Sentence true)) :
    models M (compileList T Γ) ↔ ∃ f : Arg → M.L, ∀ s ∈ Γ, holds (interpret T M f) s := by
  simp only [models, holds, compileList, eval, bundle_ok]
  constructor
  · rintro ⟨d,c,b,a,h⟩
    exact ⟨_, h⟩
  · rintro ⟨f,h⟩
    refine ⟨f .d, f .c, f .b, f .a, ?_⟩
    have he : (fun i => push (push (push (push Empty.elim (f .d)) (f .c)) (f .b)) (f .a)
        (names i)) = f := by funext i; cases i <;> rfl
    rw [he]
    exact h

end Translation


theorem transfer (T : Templates) (hT : ∃ f, interpret T E f = euclid)
    (A : Set (Sentence true)) (hA : PresentsEuclid A) (s : Sentence false) :
    entails (scheme T A) s ↔ models E s := by
  obtain ⟨f,hf⟩ := hT
  constructor
  · rintro ⟨Δ,hΔ,h⟩
    apply h E
    intro a ha
    obtain ⟨Γ,hΓ,rfl⟩ := hΔ a ha
    apply (compile_ok ..).mpr
    refine ⟨f,?_⟩
    rw [hf]
    exact fun b hb => hA.1 b (hΓ b hb)
  · intro hs
    have pureEquiv : ∀ (M : Plane) (D : Extra M),
        holds D (renamePure (r := true) id id s) ↔ models M s :=
      fun _ D => rename_ok D Empty.elim Empty.elim id id s
    obtain ⟨Γ,hΓ,h⟩ := hA.2 _ ((pureEquiv E euclid).mpr hs)
    refine ⟨[compileList T Γ], ?_, ?_⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨Γ,hΓ,rfl⟩
    · intro M hM
      obtain ⟨g,hg⟩ := (compile_ok T M Γ).mp (hM _ (List.mem_singleton_self _))
      exact (pureEquiv M _).mp (h M _ hg)


/- 四条参数线依次是 x = 0、y = 0、x+y = 0、x = 1。
   用任意点的横坐标表示一个数。平行线可比较横坐标、纵坐标及坐标和。 -/
noncomputable def axes : Arg → E.L :=
  args (vert 0) (graph 0 0) (graph (-1) 0) (vert 1)

abbrev Pt := ℝ × ℝ
abbrev Test (X : Type) := Form false X Arg
def sat {X : Type} (p : X → Pt) (s : Test X) := eval (blank E) p axes s

section Geometry
variable {X : Type}
def direction (k : Arg) (a b : X) : Test X :=
  .exL (.both (.onLine a none) (.both (.onLine b none)
    (.neg (.both (.neg (.eqL (some k) none))
      (.exP (.both (.onLine none (some k)) (.onLine none none)))))))

theorem dir_ok (p : X → Pt) (k : Arg) (a b : X) :
    sat p (direction k a b) ↔
      ∃ l : E.L, E.inc (p a) l ∧ E.inc (p b) l ∧ parallel E (axes k) l := by
  simp only [sat, direction, eval, push, parallel, not_and_or, not_not]

theorem sameX (p : X → Pt) (a b : X) :
    sat p (direction .a a b) ↔ (p a).1 = (p b).1 := by
  rw [dir_ok]
  constructor
  · rintro ⟨l,h₁,h₂,h⟩
    cases l with
    | vert x => exact Eq.trans h₁ (Eq.symm h₂)
    | graph m c => exact (notVG _ _ _ h).elim
  · intro h
    exact ⟨vert (p b).1,h,rfl,parVV ..⟩

theorem sameSlope (p : X → Pt) (k : Arg) (a b : X) (m : ℝ) (hk : axes k = graph m 0) :
    sat p (direction k a b) ↔ (p a).2 - m*(p a).1 = (p b).2 - m*(p b).1 := by
  rw [dir_ok,hk]
  constructor
  · rintro ⟨l,h₁,h₂,h⟩
    cases l with
    | vert x => exact (notGV _ _ _ h).elim
    | graph n c =>
      obtain rfl := (parGG ..).mp h
      change (p a).2 = m*(p a).1+c at h₁
      change (p b).2 = m*(p b).1+c at h₂
      rw [h₁,h₂]
      ring
  · intro h
    refine ⟨graph m ((p b).2 - m*(p b).1), ?_, ?_, (parGG ..).mpr rfl⟩
    · change (p a).2 = m*(p a).1 + ((p b).2 - m*(p b).1)
      linear_combination h
    · change (p b).2 = m*(p b).1 + ((p b).2 - m*(p b).1)
      ring

theorem sameY (p : X → Pt) (a b : X) :
    sat p (direction .b a b) ↔ (p a).2 = (p b).2 := by
  simpa using sameSlope p .b a b 0 rfl

theorem sameSum (p : X → Pt) (a b : X) :
    sat p (direction .c a b) ↔ (p a).1 + (p a).2 = (p b).1 + (p b).2 := by
  simpa [add_comm] using sameSlope p .c a b (-1) rfl


theorem sat_ex (p : X → Pt) (f : Test (Option X)) :
    sat p (.exP f) ↔ ∃ x : Pt, sat (push p x) f := Iff.rfl
theorem sat_and (p : X → Pt) (f g : Test X) :
    sat p (.both f g) ↔ sat p f ∧ sat p g := Iff.rfl
theorem axisX (p : X → Pt) (a : X) :
    sat p (.onLine a .a) ↔ (p a).1 = 0 := Iff.rfl
theorem axisY (p : X → Pt) (a : X) :
    sat p (.onLine a .b) ↔ (p a).2 = 0 := by
  change (p a).2 = 0 * (p a).1 + 0 ↔ _
  simp
theorem axisOne (p : X → Pt) (a : X) :
    sat p (.onLine a .d) ↔ (p a).1 = 1 := Iff.rfl

def swapCoord (a b : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .a) (
    .both (.onLine (some none) .b) (
    .both (direction .b none (some (some a))) (
    .both (direction .a (some none) (some (some b)))
          (direction .c none (some none)))))))

theorem swap_ok (p : X → Pt) (a b : X) :
    sat p (swapCoord a b) ↔ (p a).2 = (p b).1 := by
  simp only [swapCoord, sat_ex, sat_and, axisX, axisY, sameX, sameY, sameSum, push]
  constructor
  · rintro ⟨q,r,h₁,h₂,h₃,h₄,h₅⟩
    linarith
  · intro h
    exact ⟨((p b).1,0),(0,(p a).2),rfl,rfl,rfl,rfl,by dsimp; simpa using h⟩

def plus (a b c : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .b) (
    .both (direction .a none (some (some c))) (
    .both (direction .a (some none) (some (some a))) (
    .both (swapCoord (some none) (some (some b)))
          (direction .c none (some none)))))))

theorem plus_ok (p : X → Pt) (a b c : X) :
    sat p (plus a b c) ↔ (p c).1 = (p a).1 + (p b).1 := by
  simp only [plus, sat_ex, sat_and, axisY, sameX, swap_ok, sameSum, push]
  constructor
  · rintro ⟨q,r,h₁,h₂,h₃,h₄,h₅⟩
    linarith
  · intro h
    exact ⟨((p a).1,(p b).1),((p c).1,0),rfl,rfl,rfl,rfl,by dsimp; simpa using h⟩


def radial (a b : X) : Test X :=
  .exP (.both (.onLine none .a) (.both (.onLine none .b)
    (.exL (.both (.onLine none none) (.both (.onLine (some a) none)
      (.onLine (some b) none))))))

theorem radial_ok (p : X → Pt) (a b : X) (ha : (p a).1 = 1) :
    sat p (radial a b) ↔ (p b).2 = (p a).2 * (p b).1 := by
  simp only [radial, sat_ex, sat_and, axisX, axisY, push]
  change (∃ o : Pt, o.1 = 0 ∧ o.2 = 0 ∧
    ∃ l : E.L, E.inc o l ∧ E.inc (p a) l ∧ E.inc (p b) l) ↔ _
  constructor
  · rintro ⟨o,hx,hy,l,ho,h₁,h₂⟩
    cases l with
    | vert x =>
      change o.1 = x at ho
      change (p a).1 = x at h₁
      linarith
    | graph m c =>
      change o.2 = m*o.1+c at ho
      change (p a).2 = m*(p a).1+c at h₁
      change (p b).2 = m*(p b).1+c at h₂
      rw [hx,hy] at ho
      have hc : c = 0 := by simpa using ho.symm
      rw [h₂,h₁,ha,hc]
      ring
  · intro h
    refine ⟨(0,0),rfl,rfl,graph (p a).2 0,?_,?_,?_⟩
    · change (0 : ℝ) = (p a).2*0+0
      ring
    · change (p a).2 = (p a).2*(p a).1+0
      rw [ha]; ring
    · change (p b).2 = (p a).2*(p b).1+0
      rw [h,add_zero]

def times (a b c : X) : Test X :=
  .exP (.exP (
    .both (.onLine none .d) (
    .both (swapCoord none (some (some a))) (
    .both (direction .a (some none) (some (some b))) (
    .both (swapCoord (some none) (some (some c)))
          (radial none (some none)))))))

theorem times_ok (p : X → Pt) (a b c : X) :
    sat p (times a b c) ↔ (p c).1 = (p a).1 * (p b).1 := by
  simp only [times, sat_ex, sat_and, axisOne, sameX, swap_ok, push]
  constructor
  · rintro ⟨q,r,h₁,h₂,h₃,h₄,h₅⟩
    have h : q.2 = r.2*q.1 := (radial_ok _ _ _ h₁).mp h₅
    rw [h₂,h₃,h₄] at h
    exact h
  · intro h
    refine ⟨((p b).1,(p c).1),(1,(p a).1),rfl,rfl,rfl,rfl,?_⟩
    exact (radial_ok _ _ _ rfl).mpr h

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
    sat p (relation o a b c) ↔ (p c).1 = opVal o (p a).1 (p b).1 := by
  cases o with
  | add => exact plus_ok ..
  | sub => rw [relation, plus_ok, opVal]; constructor <;> intro h <;> linarith
  | mul => exact times_ok ..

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
    sat p (represents u z t) ↔ (p z).1 = value (fun i => p (u i)) t := by
  induction t generalizing X with
  | x i => exact sameX ..
  | y i => exact (swap_ok p (u i) z).trans eq_comm
  | one => exact axisOne ..
  | bin o a b ih ig =>
    simp only [represents, sat_ex, sat_and, ih, ig, relation_ok, push, value]
    constructor
    · rintro ⟨s,t,hs,ht,h⟩
      rw [hs,ht] at h
      exact h
    · intro h
      exact ⟨(value (fun i => p (u i)) a,0), (value (fun i => p (u i)) b,0),
        rfl,rfl,h⟩

def equation {A : Type} (s t : Expr2 A) : Test A :=
  .exP (.both (represents some none s) (represents some none t))

theorem equation_ok {A : Type} (p : A → Pt) (s t : Expr2 A) :
    sat p (equation s t) ↔ value p s = value p t := by
  simp only [equation, sat_ex, sat_and, represents_ok, push]
  constructor
  · rintro ⟨q,h,k⟩
    exact h.symm.trans k
  · exact fun h => ⟨(value p s,0),rfl,h⟩


def squared {A : Type} (t : Expr2 A) : Expr2 A := .bin .mul t t

def distExpr (i j : Arg) : Expr2 Arg :=
  .bin .add (squared (.bin .sub (.x i) (.x j))) (squared (.bin .sub (.y i) (.y j)))

def congTest : Test Arg := equation (distExpr .a .b) (distExpr .c .d)

theorem cong_ok (a b c d : Pt) :
    sat (args a b c d) congTest ↔ sqDist a b = sqDist c d := by
  rw [congTest,equation_ok]
  simp only [distExpr, squared, value, opVal, args, sqDist, pow_two]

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
    sat (args a b c c) betTest ↔ euclid.bet a b c := by
  simp only [betTest, sat_ex, sat_and, affineExpr, equation_ok, squared, value, opVal, push, args]
  constructor
  · rintro ⟨v,u,h,hx,hy⟩
    exact ⟨u.1*u.1,mul_self_nonneg _,by nlinarith [mul_self_nonneg v.1],hx,hy⟩
  · rintro ⟨t,ht,ht',hx,hy⟩
    refine ⟨(Real.sqrt (1-t),0),(Real.sqrt t,0),?_⟩
    simp only [Real.mul_self_sqrt ht, Real.mul_self_sqrt (sub_nonneg.mpr ht')]
    exact ⟨by ring,hx,hy⟩


def rules : Templates := ⟨betTest,congTest⟩

theorem standard : interpret rules E axes = euclid := by
  have hB : (interpret rules E axes).bet = euclid.bet :=
    funext fun a => funext fun b => funext fun c => propext (bet_ok a b c)
  have hC : (interpret rules E axes).cong = euclid.cong :=
    funext fun a => funext fun b => funext fun c => funext fun d => propext (cong_ok a b c d)
  exact congrArg₂ (@Extra.mk E) hB hC


/- 把第一问的两组公理分别写成闭句，逐一核对其语义。 -/
section Fragments
variable {r : Bool} {X Y : Type}

def everyP (s : Form r (Option X) Y) : Form r X Y := .neg (.exP (.neg s))
def everyL (s : Form r X (Option Y)) : Form r X Y := .neg (.exL (.neg s))
def impF (s t : Form r X Y) : Form r X Y := .neg (.both s (.neg t))
def parF (l m : Y) : Form false X Y :=
  impF (.neg (.eqL l m)) (.neg (.exP (.both (.onLine none l) (.onLine none m))))

theorem everyP_ok {M : Plane} (D : Extra M) (p : X → M.P) (l : Y → M.L)
    (s : Form r (Option X) Y) :
    eval D p l (everyP s) ↔ ∀ x, eval D (push p x) l s := by
  simp only [everyP, eval, not_exists, not_not]
theorem everyL_ok {M : Plane} (D : Extra M) (p : X → M.P) (l : Y → M.L)
    (s : Form r X (Option Y)) :
    eval D p l (everyL s) ↔ ∀ y, eval D p (push l y) s := by
  simp only [everyL, eval, not_exists, not_not]
theorem impF_ok {M : Plane} (D : Extra M) (p : X → M.P) (l : Y → M.L)
    (s t : Form r X Y) : eval D p l (impF s t) ↔ (eval D p l s → eval D p l t) := by
  simp only [impF, eval, not_and, not_not]
theorem parF_ok {M : Plane} (D : Extra M) (p : X → M.P) (l : Y → M.L)
    (a b : Y) : eval D p l (parF a b) ↔ parallel M (l a) (l b) := by
  simp only [parF, impF_ok, eval, push, parallel, imp_iff_not_or, not_not]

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
  simp only [models, holds, incidencePart, joinF, everyP_ok, everyL_ok, impF_ok, parF_ok,
    eval, push, Affine, ExistsUnique, ne_eq]

theorem order_ok (M : Plane) (D : Extra M) : holds D orderSentence ↔ OrderPart M D := by
  simp only [holds, orderSentence, everyP_ok, everyL_ok, impF_ok, eval, push, OrderPart, ne_eq]

theorem independent : ¬ entails {incidencePart} three := by
  rintro ⟨Δ,hΔ,h⟩
  apply fourPoints
  apply h
  intro a ha
  have he : a = incidencePart := hΔ a ha
  rw [he,incidence_ok]
  exact affineCart _

end Fragments

end IncidenceProof

open IncidenceProof

theorem OMA.solution : type_of% @OMA.S_mo_108588_c2.main := by
  have h : ∃ f, interpret rules E f = euclid := ⟨axes,standard⟩
  refine ⟨⟨affineCart ℝ,realOrder,incidencePart,orderSentence,three,incidence_ok,order_ok,
    fromOrder E euclid (affineCart ℝ) realOrder,?_,independent⟩,
    rules,h,compile_ok rules,transfer rules h⟩
  exact fun M D hi ho => fromOrder M D ((incidence_ok M).mp hi) ((order_ok M D).mp ho)

