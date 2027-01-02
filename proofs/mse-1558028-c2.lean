import OMAStatements.S_mse_1558028_c2

open OMA.S_mse_1558028_c2
open scoped unitInterval

noncomputable section
namespace PinObstruction

/-- 离散二阶群。 -/
def Two := Bool

instance : TopologicalSpace Two := ⊥
instance : DiscreteTopology Two := ⟨rfl⟩

instance : Group Two where
  one := (false : Bool)
  mul := fun (x y : Bool) => xor x y
  inv := id
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl

instance : IsTopologicalGroup Two where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

def s : Two := (true : Bool)

/-- 圆上的半周旋转。 -/
def k := Circle.exp Real.pi

lemma kk : k * k = 1 := by
  rw [k, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

lemma kinv : k⁻¹ = k := inv_eq_of_mul_eq_one_right kk

/-- Pin(2) 的元素写作 z j^a，其中 j² = k，j z = z⁻¹ j。 -/
def Pin := Bool × Circle

instance : TopologicalSpace Pin := inferInstanceAs (TopologicalSpace (Bool × Circle))

def bit (p : Pin) : Bool := (show Bool × Circle from p).1
def phase (p : Pin) : Circle := (show Bool × Circle from p).2

lemma bit_cont : Continuous bit := continuous_fst (X := Bool) (Y := Circle)
lemma phase_cont : Continuous phase := continuous_snd (X := Bool) (Y := Circle)

def mix (a b : Bool) (z w : Circle) : Circle :=
  z * (if a then w⁻¹ else w) * (if a && b then k else 1)

def pmul (p q : Pin) : Pin :=
  (xor (bit p) (bit q), mix (bit p) (bit q) (phase p) (phase q))

def pinv (p : Pin) : Pin :=
  (bit p, if bit p then phase p * k else (phase p)⁻¹)

def unitPin : Pin := (false, (1 : Circle))

lemma assoc (p q r : Pin) : pmul (pmul p q) r = pmul p (pmul q r) := by
  obtain ⟨a,z⟩ := p
  obtain ⟨b,w⟩ := q
  obtain ⟨c,v⟩ := r
  cases a <;> cases b <;> cases c <;>
    simp [pmul, bit, phase, mix, mul_inv_rev, kinv] <;> ac_rfl

instance : Group Pin where
  one := unitPin
  mul := pmul
  inv := pinv
  mul_assoc := assoc
  one_mul := by
    change ∀ x : Pin, pmul unitPin x = x
    rintro ⟨a,z⟩
    cases a <;> simp [pmul, unitPin, bit, phase, mix] <;> rfl
  mul_one := by
    change ∀ x : Pin, pmul x unitPin = x
    rintro ⟨a,z⟩
    cases a <;> simp [pmul, unitPin, bit, phase, mix] <;> rfl
  inv_mul_cancel := by
    change ∀ x : Pin, pmul (pinv x) x = unitPin
    rintro ⟨a,z⟩
    cases a <;> simp [pmul, pinv, unitPin, bit, phase, mix, mul_right_comm z k, kk] <;> rfl

instance : IsTopologicalGroup Pin where
  continuous_mul := by
    let m : (Bool × Bool) × (Circle × Circle) → Bool × Circle :=
      fun x => (xor x.1.1 x.1.2, mix x.1.1 x.1.2 x.2.1 x.2.2)
    have hm : Continuous m := by
      apply continuous_prod_of_discrete_left.mpr
      rintro ⟨a,b⟩
      cases a <;> cases b <;> simp only [m, mix, Bool.and_true, Bool.false_and,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    exact hm.comp (((bit_cont.comp continuous_fst).prodMk (bit_cont.comp continuous_snd)).prodMk
      ((phase_cont.comp continuous_fst).prodMk (phase_cont.comp continuous_snd)))
  continuous_inv := by
    change Continuous (fun x : Bool × Circle =>
      (x.1, if x.1 then x.2 * k else x.2⁻¹))
    apply continuous_prod_of_discrete_left.mpr
    intro a
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

def f : C(Two, Pin) :=
  ⟨fun a => (show Bool × Circle from (a, 1)), continuous_of_discreteTopology⟩

/-- 两种乘积落在同一分支。离散定义域上可以逐点选路径。 -/
lemma hmul : HomotopyMultiplicative f := by
  let L (z : Two × Two) := f (z.1 * z.2)
  let R (z : Two × Two) := f z.1 * f z.2
  let γ (z : Two × Two) := PathConnectedSpace.somePath (phase (L z)) (phase (R z))
  let K : I × (Two × Two) → Bool × Circle := fun y => (bit (L y.2), γ y.2 y.1)
  have hc : Continuous K := by
    apply continuous_prod_of_discrete_right.mpr
    intro z
    exact (show Continuous (fun _ : I => bit (L z)) from continuous_const).prodMk (γ z).continuous
  refine ⟨⟨⟨K, hc⟩, ?_, ?_⟩⟩
  · intro z
    change (bit (L z), γ z 0) = (show Bool × Circle from L z)
    rw [(γ z).source]
    rfl
  · intro z
    change (bit (L z), γ z 1) = (show Bool × Circle from R z)
    rw [(γ z).target]
    rfl

/-- 可缩空间上的圆值函数有连续辐角。用同伦提升，无需局部道路连通性。 -/
lemma argument {X : Type} [TopologicalSpace X] [ContractibleSpace X] (v : C(X, Circle)) :
    ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = v x := by
  obtain ⟨z, hz⟩ := (id_nullhomotopic X).comp_right v
  obtain ⟨H⟩ := hz.symm
  let c := ContinuousMap.const X (Complex.arg z)
  have h0 : ∀ x, H (0, x) = Circle.exp (c x) := by
    intro x
    exact (H.apply_zero x).trans (Circle.exp_arg z).symm
  let A := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap c h0
  refine ⟨⟨fun x => A (1, x), A.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x
  exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap c h0)
    (1, x)).trans (H.apply_one x)

/-- 对合的一条轨道上，圆值函数在两个点取相同的值。 -/
lemma coincidence {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (T : X → X) (hT : Continuous T) (h2 : ∀ x, T (T x) = x) (v : C(X, Circle)) :
    ∃ x, v x = v (T x) := by
  obtain ⟨θ, hθ⟩ := argument v
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have he : ∃ x, θ x = θ (T x) := by
    rcases le_total (θ a) (θ (T a)) with h | h
    · exact intermediate_value_univ₂ (a := a) (b := T a) θ.continuous
        (θ.continuous.comp hT) h (by simpa [Function.comp, h2])
    · exact intermediate_value_univ₂ (a := T a) (b := a) θ.continuous
        (θ.continuous.comp hT) (by simpa [Function.comp, h2]) h
  obtain ⟨x,hx⟩ := he
  exact ⟨x, (hθ x).symm.trans ((congrArg Circle.exp hx).trans (hθ (T x)))⟩

lemma odd_product (p q : Pin) (hp : bit p = true) (hq : bit q = true)
    (he : phase p = phase q) (hm : p * q = 1) : False := by
  have h := congrArg phase hm
  change mix (bit p) (bit q) (phase p) (phase q) = 1 at h
  apply Circle.exp_pi_ne_one
  change k = 1
  simpa [mix, hp, hq, he] using h

/-- 任取一对模型。若 b 能诱导 f，比较 F(x) 与 F(xs) 即得到连续的群值
函数 a。它必须满足 a(x) a(xs) = 1，且始终位于 Pin(2) 的非单位分支。 -/
theorem noDelooping (P : Classifying Two) (Q : Classifying Pin) (b : C(P.B, Q.B)) :
    ¬ Deloops P Q f b := by
  rintro ⟨F, x₀, u, cover, fiber, ⟨K⟩⟩
  let _ : ContractibleSpace P.E := P.contractible
  let T : P.E → P.E := fun x => P.act x s
  have hT : Continuous T :=
    P.contAct.comp (continuous_id.prodMk (show Continuous (fun _ : P.E => s) from continuous_const))
  have h2 : ∀ x, T (T x) = x := by
    intro x
    exact (P.actMul x s s).trans (P.actOne x)
  have same : ∀ x, Q.p (F x) = Q.p (F (T x)) := by
    intro x
    rw [cover, cover]
    exact congrArg b (P.projAct x s).symm
  let a : P.E → Pin := fun x => Q.diff (F x) (F (T x))
  have ha : Continuous a :=
    Q.contDiff.comp_continuous (F.continuous.prodMk (F.continuous.comp hT)) same
  have move : ∀ x, Q.act (F x) (a x) = F (T x) :=
    fun x => Q.actDiff _ _ (same x)
  have cancel : ∀ x, a x * a (T x) = 1 := by
    intro x
    calc
      a x * a (T x) = Q.diff (F x) (Q.act (F x) (a x * a (T x))) :=
        (Q.diffAct _ _).symm
      _ = Q.diff (F x) (F x) := by rw [← Q.actMul, move, move, h2]
      _ = 1 := by simpa only [Q.actOne] using Q.diffAct (F x) 1
  have atBase : a x₀ = u s := by
    change Q.diff (F x₀) (F (P.act x₀ s)) = u s
    rw [fiber, Q.diffAct]
  have along : Continuous (fun t : I => bit (K (t, s))) :=
    bit_cont.comp (K.continuous.comp (continuous_id.prodMk continuous_const))
  have odd : ∀ x, bit (a x) = true := by
    intro x
    calc
      bit (a x) = bit (a x₀) := PreconnectedSpace.constant inferInstance (bit_cont.comp ha)
      _ = bit (K (0, s)) := by rw [K.apply_zero, atBase]
      _ = bit (K (1, s)) := PreconnectedSpace.constant inferInstance along
      _ = true := by rw [K.apply_one]; rfl
  obtain ⟨x,hx⟩ := coincidence T hT h2 ⟨phase ∘ a, phase_cont.comp ha⟩
  exact odd_product (a x) (a (T x)) (odd x) (odd (T x)) hx (cancel x)

end PinObstruction

open PinObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1558028_c2.main) := by
  intro h
  obtain ⟨P, Q, b, hb, _⟩ := h Two Pin f hmul
  exact noDelooping P Q b hb
