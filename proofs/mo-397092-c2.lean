import OMAStatements.S_mo_397092_c2

namespace OMA.S_mo_397092_c2

variable {L K : Sig} {X Y : Type} {A B : Alg L}

lemma map_eval {f : A.T → B.T} (hf : Hom A B f) (x : X → A.T) (t : Term L X) :
    f (eval A x t) = eval B (f ∘ x) t := by
  induction t with
  | var => rfl
  | app s t ih =>
    simp only [eval]
    exact (hf s _).trans (congrArg (B.op s) (funext ih))

lemma modelsS {E : Theory L} (h : Models E B) {f : A.T → B.T}
    (hf : Hom A B f) (hi : Function.Injective f) : Models E A := by
  intro n t u e x
  apply hi
  rw [map_eval hf, map_eval hf, h n t u e]

lemma modelsH {E : Theory L} (h : Models E A) {f : A.T → B.T}
    (hf : Hom A B f) (hs : Function.Surjective f) : Models E B := by
  intro n t u e y
  let x := Function.surjInv hs ∘ y
  have hx : f ∘ x = y := funext fun i => Function.surjInv_eq hs (y i)
  rw [← hx, ← map_eval hf, ← map_eval hf, h n t u e]

lemma modelsP (E : Theory L) : ClosedP (Models E) := by
  intro I F h n t u e x
  funext i
  have hf : Hom (productAlg F) (F i) (fun a => a i) := by intro n s y; rfl
  exact (map_eval hf x t).trans ((h i n t u e _).trans (map_eval hf x u).symm)


def SubClosed (C : Alg L → Prop) : Prop :=
  ∀ A B, C B → ∀ f : A.T → B.T, Hom A B f → Function.Injective f → C A

lemma subModels (E : Theory L) : SubClosed (Models E) :=
  fun _ _ h _ hf hi => modelsS h hf hi

/-- 取项求值的像作为生成子代数。这也适用于无生成元、无常量的情形。 -/
lemma generated (C : Alg L → Prop) (hS : SubClosed C) (hA : C A) (x : X → A.T) :
    ∃ B, C B ∧ ∃ y : X → B.T, Function.Surjective (eval B y) ∧
      ∀ t u, eval B y t = eval B y u ↔ eval A x t = eval A x u := by
  let R := Set.range (eval A x)
  have closed : ∀ {n} (s : L n) (z : Fin n → R),
      A.op s (fun i => (z i).val) ∈ R := by
    intro n s z
    choose t ht using fun i => (z i).property
    refine ⟨.app s t, ?_⟩
    exact congrArg (A.op s) (funext ht)
  let B : Alg L := ⟨R, fun s z => ⟨_, closed s z⟩⟩
  let f : B.T → A.T := Subtype.val
  let y : X → B.T := fun i => ⟨x i, .var i, rfl⟩
  have hi : Function.Injective f := Subtype.val_injective
  have hf : Hom B A f := by intro n s z; rfl
  have he (t : Term L X) : f (eval B y t) = eval A x t := map_eval hf y t
  refine ⟨B, hS B A hA f hf hi, y, ?_, ?_⟩
  · intro b
    obtain ⟨t, ht⟩ := b.property
    exact ⟨t, hi ((he t).trans ht)⟩
  · intro t u
    rw [← he, ← he, hi.eq_iff]

/-- 每对可分的项只需一个见证，因此即使 C 是大类，所取的积仍是小积。 -/
lemma present (C : Alg L → Prop) (hP : ClosedP C) (hS : SubClosed C)
    (D : ∀ A : Alg L, (X → A.T) → Prop) :
    ∃ B, C B ∧ ∃ y : X → B.T, Function.Surjective (eval B y) ∧
      ∀ t u, eval B y t = eval B y u ↔
        ∀ A, C A → ∀ x, D A x → eval A x t = eval A x u := by
  classical
  let I := {p : Term L X × Term L X //
    ∃ A, C A ∧ ∃ x, D A x ∧ eval A x p.1 ≠ eval A x p.2}
  choose F hF z hz hn using fun i : I => i.property
  let P := productAlg F
  let v : X → P.T := fun a i => z i a
  have coord (t : Term L X) (i : I) : eval P v t i = eval (F i) (z i) t := by
    have hf : Hom P (F i) (fun a => a i) := by intro n s w; rfl
    exact map_eval hf v t
  obtain ⟨B, hB, y, hs, he⟩ := generated C hS (hP I F hF) v
  refine ⟨B, hB, y, hs, ?_⟩
  intro t u
  rw [he]
  constructor
  · intro h A hA x hx
    by_contra hne
    let i : I := ⟨(t,u), A, hA, x, hx, hne⟩
    exact hn i ((coord t i).symm.trans ((congrFun h i).trans (coord u i)))
  · intro h
    funext i
    exact (coord t i).trans ((h _ (hF i) _ (hz i)).trans (coord u i).symm)

/-- 生成元上的赋值只要保持生成代数的项关系，就唯一延拓为同态。 -/
lemma extend {x : X → A.T} (hs : Function.Surjective (eval A x)) (y : X → B.T)
    (h : ∀ t u, eval A x t = eval A x u → eval B y t = eval B y u) :
    ∃! f : A.T → B.T, Hom A B f ∧ f ∘ x = y := by
  let r := Function.surjInv hs
  let f := eval B y ∘ r
  have he (t : Term L X) : f (eval A x t) = eval B y t :=
    h _ _ (Function.surjInv_eq hs _)
  refine ⟨f, ⟨?_, funext fun i => he (.var i)⟩, ?_⟩
  · intro n s a
    let t := r ∘ a
    have ht : (fun i => eval A x (t i)) = a := funext fun i => Function.surjInv_eq hs _
    have e := he (.app s t)
    simp only [eval, ht] at e
    refine e.trans (congrArg (B.op s) (funext fun i => ?_))
    exact (he (t i)).symm.trans (congrArg f (congrFun ht i))
  · rintro g ⟨hg, gx⟩
    funext a
    obtain ⟨t, rfl⟩ := hs a
    rw [map_eval hg, gx, he]


def renameTerm (f : X → Y) : Term L X → Term L Y
  | .var i => .var (f i)
  | .app s t => .app s (fun i => renameTerm f (t i))

lemma eval_rename (f : X → Y) (x : Y → A.T) (t : Term L X) :
    eval A x (renameTerm f t) = eval A (x ∘ f) t := by
  induction t with
  | var => rfl
  | app s t ih => exact congrArg (A.op s) (funext ih)

lemma support (A : Alg L) (t : Term L X) :
    ∃ d : Finset X, ∀ x y : X → A.T, (∀ i ∈ d, x i = y i) → eval A x t = eval A y t := by
  classical
  induction t with
  | var i => exact ⟨{i}, fun _ _ h => h i (Finset.mem_singleton_self _)⟩
  | app s t ih =>
    choose d hd using ih
    refine ⟨Finset.univ.biUnion d, fun x y h => congrArg (A.op s) (funext fun i => ?_)⟩
    exact hd i x y fun j hj => h j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)

lemma finiteRetraction (d : Finset X) :
    ∃ (n : ℕ) (r : X → Fin n) (j : Fin n → X), ∀ i ∈ d, j (r i) = i := by
  classical
  by_cases h : Nonempty X
  · obtain ⟨a⟩ := h
    let b := insert a d
    let e := Fintype.equivFin (↥b)
    let g : X → ↥b := fun i => if hi : i ∈ b then ⟨i, hi⟩ else ⟨a, Finset.mem_insert_self _ _⟩
    refine ⟨_, e ∘ g, Subtype.val ∘ e.symm, ?_⟩
    intro i hi
    have hib : i ∈ b := Finset.mem_insert_of_mem hi
    simp [g, hib]
  · exact ⟨0, fun i => (h ⟨i⟩).elim, Fin.elim0, fun i => (h ⟨i⟩).elim⟩

def laws (C : Alg L → Prop) : Theory L :=
  fun _ t u => ∀ A, C A → ∀ x, eval A x t = eval A x u

lemma allLaws {C : Alg L → Prop} (h : Models (laws C) A) (v : X → A.T)
    (t u : Term L X) (e : ∀ B, C B → ∀ x, eval B x t = eval B x u) :
    eval A v t = eval A v u := by
  classical
  obtain ⟨d, hd⟩ := support A t
  obtain ⟨b, hb⟩ := support A u
  obtain ⟨n, r, j, hr⟩ := finiteRetraction (d ∪ b)
  have eq : laws C n (renameTerm r t) (renameTerm r u) := by
    intro B hB x
    rw [eval_rename, eval_rename, e B hB]
  have a := h _ _ _ eq (v ∘ j)
  rw [eval_rename, eval_rename] at a
  exact (hd _ v (fun i hi => congrArg v (hr i (Finset.mem_union_left _ hi)))).symm.trans
    (a.trans (hb _ v (fun i hi => congrArg v (hr i (Finset.mem_union_right _ hi)))))

/-- 由普通 HSP 闭包重建一套有限变量等式。 -/
lemma birkhoff (C : Alg L → Prop) (hP : ClosedP C) (hS : SubClosed C)
    (hH : ∀ A B, C A → ∀ f : A.T → B.T, Hom A B f → Function.Surjective f → C B)
    (A : Alg L) : C A ↔ Models (laws C) A := by
  refine ⟨fun h _ _ _ e x => e A h x, fun h => ?_⟩
  obtain ⟨B, hB, y, hs, he⟩ := present C hP hS (X := A.T) (fun _ _ => True)
  obtain ⟨f, ⟨hf, hy⟩, _⟩ := extend (B := A) hs id
    (fun t u e => allLaws h id t u fun D hD x => (he t u).mp e D hD x trivial)
  exact hH B A hB f hf fun a => ⟨y a, congrFun hy a⟩

variable {W : Alg L → Prop}

/-- 有限自由代数经反射后，在其生成元上求值可区分任意两个自然运算。 -/
lemma small_of_reflection {E : Theory L} (incl : ∀ A, W A → Models E A)
    (hr : Reflective (Models E) W) : SmallOps W := by
  intro n
  obtain ⟨F, hF, x, hs, he⟩ := present (Models E) (modelsP E) (subModels E)
    (X := Fin n) (fun _ _ => True)
  obtain ⟨G, hG, η, _, fac⟩ := hr F hF
  let z := η ∘ x
  apply small_of_injective (f := fun p : NatOp W n => p.act G hG z)
  intro p q hpq
  have heq : p.act = q.act := by
    funext A hA a
    obtain ⟨f, ⟨hf, fx⟩, _⟩ := extend (B := A) hs a
      (fun t u e => (he t u).mp e A (incl A hA) a trivial)
    obtain ⟨g, ⟨hg, gy⟩, _⟩ := fac A hA f hf
    have gz : g ∘ z = a := by rw [show g ∘ z = (g ∘ η) ∘ x from rfl, gy, fx]
    have hp := p.natural G A hG hA g hg z
    have hq := q.natural G A hG hA g hg z
    rw [gz] at hp hq
    exact hp.symm.trans ((congrArg g hpq).trans hq)
  cases p
  cases q
  congr


abbrev Extra (K : Sig) (T : Type) := ∀ n, K n → (Fin n → T) → T

def enrich (A : Alg L) (q : Extra K A.T) : Alg (joinSig L K) :=
  ⟨A.T, fun {n} s => Sum.elim (fun t => A.op t) (q n) s⟩

def extra (B : Alg (joinSig L K)) : Extra K B.T := fun _ s => B.op (.inr s)

lemma reconstruct (B : Alg (joinSig L K)) : enrich (red B) (extra B) = B := by
  cases B with
  | mk T op =>
    unfold enrich
    congr
    funext n s
    cases s <;> rfl

lemma forget {P Q : Alg (joinSig L K)} {f : P.T → Q.T} (h : Hom P Q f) :
    Hom (red P) (red Q) f := by
  intro n s x
  exact h (.inl s) x

structure Realizes (W : Alg L → Prop) (E : Theory (joinSig L K)) : Prop where
  image : ∀ A, W A ↔ ∃ B, Models E B ∧ red B = A
  full : ∀ B C, Models E B → Models E C →
      ∀ f : B.T → C.T, Hom (red B) (red C) f → Hom B C f

variable {E : Theory (joinSig L K)}

lemma Realizes.mem (R : Realizes W E) {B} (h : Models E B) : W (red B) :=
  (R.image _).mpr ⟨B, h, rfl⟩

lemma Realizes.exists_extra (R : Realizes W E) (A) (hA : W A) :
    ∃ q : Extra K A.T, Models E (enrich A q) := by
  obtain ⟨B,hB,rfl⟩ := (R.image A).mp hA
  exact ⟨extra B, (reconstruct B).symm ▸ hB⟩

/-- 施加 A 的原运算表作为关系。满性保证扩张中的唯一延拓也是原语言中的唯一延拓。 -/
lemma Realizes.reflect (R : Realizes W E) (V : Alg L → Prop) : Reflective V W := by
  intro A _
  obtain ⟨B,hB,η,hs,he⟩ := present (Models E) (modelsP E) (subModels E)
    (X := A.T) (fun D x => Hom A (red D) x)
  refine ⟨red B, R.mem hB, η, ?_, ?_⟩
  · intro n s x
    apply (he (.var (A.op s x)) (.app (.inl s) (fun i => .var (x i)))).mpr
    intro D _ f hf
    exact hf s x
  · intro C hC f hf
    obtain ⟨D, hD, rfl⟩ := (R.image C).mp hC
    obtain ⟨g, ⟨hg, hgη⟩, hu⟩ := extend (B := D) hs f
      (fun t u e => (he t u).mp e D hD f hf)
    exact ⟨g, ⟨forget hg, hgη⟩, fun k hk => hu k ⟨R.full B D hB hD k hk.1, hk.2⟩⟩

lemma Realizes.products (R : Realizes W E) : ClosedP W := by
  intro I F h
  choose q hq using fun i => R.exists_extra (F i) (h i)
  exact R.mem (modelsP E I (fun i => enrich (F i) (q i)) hq)

/-- 满性使每个新符号在 W 上给出一个自然运算。 -/
lemma Realizes.closure (R : Realizes W E) : Closure W := by
  choose q hq using R.exists_extra
  let p (n : ℕ) (s : K n) : NatOp W n :=
    { act := fun A hA => q A hA n s
      natural := fun A B hA hB f hf x =>
        R.full _ _ (hq A hA) (hq B hB) f hf (.inr s) x }
  refine ⟨?_, ?_, R.products⟩
  · intro A B hA f hf hs stable
    let r := Function.surjInv hs
    let b : Extra K B.T := fun n s x => f (q A hA n s (r ∘ x))
    have hg : Hom (enrich A (q A hA)) (enrich B b) f := by
      intro n s x
      cases s with
      | inl t => exact hf t x
      | inr t =>
        exact stable n (p n t) x (r ∘ (f ∘ x))
          (funext fun i => (Function.surjInv_eq hs (f (x i))).symm)
    exact R.mem (modelsH (hq A hA) hg hs)
  · intro A B hB f hf hi stable
    choose a ha using fun n s => stable n (p n s)
    have hg : Hom (enrich A a) (enrich B (q B hB)) f := by
      intro n s x
      cases s with
      | inl t => exact hf t x
      | inr t => exact ha n t x
    exact R.mem (modelsS (hq B hB) hg hi)


section Canonical

variable (p : ∀ n, K n → NatOp W n)

/-- 用自然运算在每个对象上的取值给出规范扩张。 -/
def Canonical (B : Alg (joinSig L K)) : Prop :=
  ∃ h : W (red B), ∀ n (s : K n) x, B.op (.inr s) x = (p n s).act (red B) h x

lemma canonical_full {B C : Alg (joinSig L K)} (hB : Canonical p B) (hC : Canonical p C)
    (f : B.T → C.T) (hf : Hom (red B) (red C) f) : Hom B C f := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  intro n s x
  cases s with
  | inl t => exact hf t x
  | inr t =>
    rw [hb, hc]
    exact (p n t).natural _ _ b c f hf x

lemma canonicalP (hP : ClosedP W) : ClosedP (Canonical p) := by
  intro I F h
  have w : W (red (productAlg F)) := hP I (fun i => red (F i)) (fun i => (h i).choose)
  refine ⟨w, ?_⟩
  intro n s x
  funext i
  let π : (productAlg F).T → (F i).T := fun a => a i
  have hf : Hom (red (productAlg F)) (red (F i)) π := by intro m t y; rfl
  exact ((h i).choose_spec n s (π ∘ x)).trans
    ((p n s).natural _ _ w (h i).choose π hf x).symm

variable (onto : ∀ n, Function.Surjective (p n))
include onto

lemma canonicalS (hS : ClosedS W) : SubClosed (Canonical p) := by
  rintro A B ⟨b, hb⟩ f hf hi
  have a : W (red A) := by
    apply hS _ _ b f (forget hf) hi
    intro n t x
    obtain ⟨s,rfl⟩ := onto n t
    exact ⟨A.op (.inr s) x, (hf _ x).trans (hb n s _)⟩
  refine ⟨a, ?_⟩
  intro n s x
  apply hi
  exact (hf _ x).trans ((hb n s _).trans ((p n s).natural _ _ a b f (forget hf) x).symm)

lemma canonicalH (hH : ClosedH W) (A B) (ha : Canonical p A)
    (f : A.T → B.T) (hf : Hom A B f) (hs : Function.Surjective f) : Canonical p B := by
  obtain ⟨a, ha⟩ := ha
  have b : W (red B) := by
    apply hH (red A) (red B) a f (forget hf) hs
    intro n t x y e
    obtain ⟨s,rfl⟩ := onto n t
    have eq (v : Fin n → A.T) : f ((p n s).act (red A) a v) = B.op (.inr s) (f ∘ v) :=
      (congrArg f (ha n s v).symm).trans (hf (.inr s) v)
    exact (eq x).trans ((congrArg (B.op (.inr s)) e).trans (eq y).symm)
  refine ⟨b, ?_⟩
  intro n s y
  let x := Function.surjInv hs ∘ y
  have hx : f ∘ x = y := funext fun i => Function.surjInv_eq hs _
  rw [← hx]
  exact (hf (.inr s) x).symm.trans ((congrArg f (ha n s x)).trans
    ((p n s).natural _ _ a b f (forget hf) x))

lemma canonicalExpansion (hc : Closure W) : FullExpansion W := by
  have e := birkhoff (Canonical p) (canonicalP p hc.2.2) (canonicalS p onto hc.2.1)
    (canonicalH p onto hc.1)
  refine ⟨K, laws (Canonical p), ?_, ?_⟩
  · intro A
    constructor
    · intro h
      let q : Extra K A.T := fun n s => (p n s).act A h
      exact ⟨enrich A q, (e _).mp ⟨h, fun _ _ _ => rfl⟩, rfl⟩
    · rintro ⟨B,hB,rfl⟩
      exact ((e B).mpr hB).choose
  · intro B C hB hC
    exact canonical_full p ((e B).mpr hB) ((e C).mpr hC)

end Canonical

lemma sufficient (h : SmallOps W) (hc : Closure W) : FullExpansion W := by
  let _ : ∀ n, Small.{0} (NatOp W n) := h
  exact canonicalExpansion (K := fun n => Shrink.{0} (NatOp W n))
    (fun n => (equivShrink.{0} (NatOp W n)).symm)
    (fun n => (equivShrink.{0} (NatOp W n)).symm.surjective) hc


lemma characterization (E₀ : Theory L) (incl : ∀ A, W A → Models E₀ A) :
    (FullExpansion W ↔ Reflective (Models E₀) W ∧ Closure W) ∧
    (FullExpansion W ↔ SmallOps W ∧ Closure W) := by
  have necessity : FullExpansion W → Reflective (Models E₀) W ∧ Closure W := by
    rintro ⟨K,E,h,f⟩
    have R : Realizes W E := ⟨h,f⟩
    exact ⟨R.reflect _, R.closure⟩
  exact ⟨⟨necessity, fun h => sufficient (small_of_reflection incl h.1) h.2⟩,
    ⟨fun h => ⟨small_of_reflection incl (necessity h).1, (necessity h).2⟩,
      fun h => sufficient h.1 h.2⟩⟩


section Example

variable {I : Type}

abbrev Both (I : Type) := joinSig (Unary I) (Unary I)

def letter (s : Both I 1) (t : Term (Both I) (Fin 1)) : Term (Both I) (Fin 1) :=
  .app s (fun _ => t)

inductive InverseLaw (I : Type) :
    ∀ n, Term (Both I) (Fin n) → Term (Both I) (Fin n) → Prop where
  | left (i : I) : InverseLaw I 1
      (letter (.inr (.gen i)) (letter (.inl (.gen i)) (.var 0))) (.var 0)
  | right (i : I) : InverseLaw I 1
      (letter (.inl (.gen i)) (letter (.inr (.gen i)) (.var 0))) (.var 0)

def forward (B : Alg (Both I)) (i : I) (x : B.T) : B.T :=
  B.op (.inl (.gen i)) (fun _ => x)

def backward (B : Alg (Both I)) (i : I) (x : B.T) : B.T :=
  B.op (.inr (.gen i)) (fun _ => x)

lemma bij {B : Alg (Both I)} (h : Models (InverseLaw I) B) (i : I) :
    Function.Bijective (forward B i) := by
  have hl : Function.LeftInverse (backward B i) (forward B i) :=
    fun x => h _ _ _ (.left i) (fun _ => x)
  have hr : Function.RightInverse (backward B i) (forward B i) :=
    fun x => h _ _ _ (.right i) (fun _ => x)
  exact ⟨hl.injective, hr.surjective⟩

def unaryOps (g : I → X → X) : Extra (Unary I) X
  | _, .gen i, x => g i (x 0)

lemma permutationExpansion (I : Type) : FullExpansion (Permutations (I := I)) := by
  refine ⟨Unary I, InverseLaw I, ?_, ?_⟩
  · intro A
    constructor
    · intro h
      let e (i : I) := Equiv.ofBijective _ (h i)
      let q := unaryOps (fun i => (e i).symm)
      refine ⟨enrich A q, ?_, rfl⟩
      intro n t u law x
      cases law with
      | left i => exact (e i).symm_apply_apply (x 0)
      | right i => exact (e i).apply_symm_apply (x 0)
    · rintro ⟨B,hB,rfl⟩
      exact bij hB
  · intro B C hB hC f hf n s x
    cases s with
    | inl t => exact hf t x
    | inr t =>
      cases t with
      | gen i =>
        have eq : x = fun _ => x 0 := funext fun j => congrArg x (Subsingleton.elim j 0)
        have h (a : B.T) : f (backward B i a) = backward C i (f a) := by
          apply (bij hC i).1
          have comm : f (forward B i (backward B i a)) = forward C i (f (backward B i a)) :=
            hf (.gen i) (fun _ => backward B i a)
          exact comm.symm.trans ((congrArg f (hB _ _ _ (.right i) (fun _ => a))).trans
            (hC _ _ _ (.right i) (fun _ => f a)).symm)
        rw [eq]
        exact h (x 0)

/-- 整数上的平移为双射，而它限制到自然数后不满。 -/
lemma notEquational (I : Type) [Nonempty I] :
    ¬ ∃ E : Theory (Unary I), ∀ A, Permutations A ↔ Models E A := by
  rintro ⟨E,he⟩
  let N : Alg (Unary I) := ⟨ℕ, fun {n} => unaryOps (fun _ x => x + 1) n⟩
  let Z : Alg (Unary I) := ⟨ℤ, fun {n} => unaryOps (fun _ x => x + 1) n⟩
  have pz : Permutations Z := by
    intro i
    change Function.Bijective (fun a : ℤ => a + 1)
    exact ⟨fun a b h => add_right_cancel h, fun a => ⟨a - 1, sub_add_cancel a 1⟩⟩
  let f : N.T → Z.T := fun n : ℕ => (n : ℤ)
  have hf : Hom N Z f := by
    intro n s x
    cases s with
    | gen i => exact Nat.cast_add_one (x 0)
  have hi : Function.Injective f := Nat.cast_injective
  have pn := (he N).mpr (modelsS ((he Z).mp pz) hf hi)
  obtain ⟨a,ha⟩ := (pn (Classical.arbitrary I)).2 (0 : ℕ)
  exact Nat.succ_ne_zero a ha

end Example

end OMA.S_mo_397092_c2

open OMA.S_mo_397092_c2

theorem OMA.solution : type_of% @OMA.S_mo_397092_c2.main := by
  exact ⟨fun _ E _ h => characterization E h,
    fun I _ => ⟨permutationExpansion I, notEquational I⟩⟩

