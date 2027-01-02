import OMAStatements.S_mo_323880_c2

open scoped ContDiff
open Real
namespace Wave323880

private theorem prim (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ ∀ t, HasDerivAt G (g t) t := by
  let G := fun t => ∫ s in (0 : ℝ)..t, g s
  have D (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  refine ⟨G, contDiff_infty_iff_deriv.mpr ⟨fun t => (D t).differentiableAt, ?_⟩,
    by simp [G], D⟩
  rwa [show deriv G = g from funext fun t => (D t).deriv]

private def Wave (ρ E : ℝ) (p q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (u : ℝ × ℝ → ℝ) (v w b d : ℝ → ℝ → ℝ),
    ContDiff ℝ ∞ u ∧
    (∀ a : ℝ, a = 0 ∨ a = 1 → ∀ t, u (a,t) = 0) ∧
    (∀ x, u (x,0) = p x ∧ v x 0 = q x) ∧
    ∀ x t, HasDerivAt (fun r => u (x,r)) (v x t) t ∧
      HasDerivAt (v x) (b x t) t ∧
      HasDerivAt (fun y => u (y,t)) (w x t) x ∧
      HasDerivAt (fun y => w y t) (d x t) x ∧
      ρ * b x t - E * d x t = f x t

private theorem osc (r : ℝ) (hr : r ≠ 0) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ y v : ℝ → ℝ, ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ v 0 = 0 ∧
      ∀ t, HasDerivAt y (v t) t ∧ HasDerivAt v (g t - r^2 * y t) t := by
  obtain ⟨A,hA,A0,DA⟩ := prim (fun t => cos (r*t) * g t) (by fun_prop)
  obtain ⟨B,hB,B0,DB⟩ := prim (fun t => sin (r*t) * g t) (by fun_prop)
  refine ⟨fun t => (sin (r*t)*A t - cos (r*t)*B t)/r,
    fun t => cos (r*t)*A t + sin (r*t)*B t, by fun_prop,
    by simp [A0,B0], by simp [A0,B0], fun t => ?_⟩
  have h := (hasDerivAt_id' t).const_mul r
  constructor
  · convert (((h.sin.mul (DA t)).sub (h.cos.mul (DB t))).div_const r) using 1
    all_goals try rfl
    field_simp
    ring
  · convert ((h.cos.mul (DA t)).add (h.sin.mul (DB t))) using 1
    all_goals try rfl
    field_simp
    linear_combination -g t * (Real.sin_sq_add_cos_sq (r*t))

private theorem mode {ρ E c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (he : E = ρ*c^2)
    (n : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    Wave ρ E (fun _ => 0) (fun _ => 0)
      (fun x t => sin (((n : ℝ)+1)*π*x)*g t) := by
  let k := ((n : ℝ)+1)*π
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨y,v,hy,y0,v0,D⟩ := osc (c*k) (by positivity) (fun t => g t / ρ) (by fun_prop)
  refine ⟨fun z => sin (k*z.1)*y z.2, fun x t => sin (k*x)*v t,
    fun x t => cos (k*x)*k*y t, fun x t => sin (k*x)*(g t/ρ - (c*k)^2*y t),
    fun x t => -sin (k*x)*k*k*y t, by fun_prop, ?_, ?_, fun x t => ?_⟩
  · rintro a (rfl|rfl) t
    · simp
    · have h : sin k = 0 := by simpa [k] using Real.sin_nat_mul_pi (n+1)
      simp [h]
  · intro x
    simp [y0,v0]
  · have hx : HasDerivAt (fun z => k*z) k x := by
      simpa using (hasDerivAt_id' x).const_mul k
    refine ⟨(D t).1.const_mul (sin (k*x)), (D t).2.const_mul (sin (k*x)), hx.sin.mul_const (y t),
      (hx.cos.mul_const k).mul_const (y t), ?_⟩
    change ρ * (sin (k*x)*(g t/ρ - (c*k)^2*y t)) -
      E * (-sin (k*x)*k*k*y t) = sin (k*x)*g t
    rw [he]
    field_simp
    ring

private theorem addMode {ρ E : ℝ} {p q : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (h : Wave ρ E p q f) (j : Wave ρ E (fun _ => 0) (fun _ => 0) g) :
    Wave ρ E p q (fun x t => g x t + f x t) := by
  obtain ⟨u,v,w,b,d,hu,bu,iu,Du⟩ := h
  obtain ⟨U,V,W,B,D,hU,bU,iU,DU⟩ := j
  refine ⟨U+u,V+v,W+w,B+b,D+d,hU.add hu, ?_, ?_, fun x t => ?_⟩
  · intro a ha t
    simp [bu a ha t,bU a ha t]
  · intro x
    simp [(iu x).1,(iu x).2,(iU x).1,(iU x).2]
  · obtain ⟨l,m,r,s,e⟩ := Du x t
    obtain ⟨L,M,R,S,F⟩ := DU x t
    refine ⟨L.add l,M.add m,R.add r,S.add s,?_⟩
    simp only [Pi.add_apply]
    rw [← e, ← F]
    ring


private theorem profiles {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (ho : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y : ℝ,
      p (a-y) = -p (a+y) ∧ q (a-y) = -q (a+y))
    {c : ℝ} (hc : 0 < c) :
    ∃ A B : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y, A (a+y) + B (a-y) = 0) ∧
      ∀ x, A x + B x = p x ∧ deriv A x * c + deriv B x * (-c) = q x := by
  obtain ⟨Q,hQ,_,D⟩ := prim q hq
  refine ⟨fun x => p x / 2 + Q x / (2*c), fun x => p x / 2 - Q x / (2*c),
    by fun_prop, by fun_prop, ?_, fun x => ?_⟩
  · intro a ha y
    let H := fun z => Q (a+z) - Q (a-z)
    have h (z : ℝ) : HasDerivAt H 0 z := by
      have l := (D (a+z)).comp z ((hasDerivAt_id' z).const_add a)
      have r := (D (a-z)).comp z ((hasDerivAt_id' z).const_sub a)
      convert l.sub r using 1
      <;> first | rfl | simp [(ho a ha z).2]
    have e := is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
      (fun z => (h z).deriv) y 0
    simp only [H,add_zero,sub_zero,sub_self] at e
    dsimp only
    rw [(ho a ha y).1, sub_eq_zero.mp e]
    ring
  · have l := ((contDiff_infty_iff_deriv.mp hp).1 x).hasDerivAt.div_const 2
    have r := (D x).div_const (2*c)
    constructor
    · ring
    · erw [(l.add r).deriv, (l.sub r).deriv]
      field_simp
      ring


private theorem free {ρ E c : ℝ} (he : E = ρ*c^2)
    {p q A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (bd : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y, A (a+y) + B (a-y) = 0)
    (ic : ∀ x, A x + B x = p x ∧ deriv A x * c + deriv B x * (-c) = q x) :
    Wave ρ E p q (fun _ _ => 0) := by
  obtain ⟨da,ha⟩ := contDiff_infty_iff_deriv.mp hA
  obtain ⟨db,hb⟩ := contDiff_infty_iff_deriv.mp hB
  have dda := (contDiff_infty_iff_deriv.mp ha).1
  have ddb := (contDiff_infty_iff_deriv.mp hb).1
  refine ⟨fun z => A (z.1+c*z.2) + B (z.1-c*z.2),
    fun x t => deriv A (x+c*t)*c + deriv B (x-c*t)*(-c),
    fun x t => deriv A (x+c*t) + deriv B (x-c*t),
    fun x t => deriv (deriv A) (x+c*t)*c*c + deriv (deriv B) (x-c*t)*(-c)*(-c),
    fun x t => deriv (deriv A) (x+c*t) + deriv (deriv B) (x-c*t),
    by fun_prop, fun a ha' t => bd a ha' (c*t), fun x => by simpa using ic x,
    fun x t => ?_⟩
  have l : HasDerivAt (fun r => x+c*r) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add x
  have r : HasDerivAt (fun r => x-c*r) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
  have L := (hasDerivAt_id' x).add_const (c*t)
  have R := (hasDerivAt_id' x).sub_const (c*t)
  refine ⟨((da _).hasDerivAt.comp t l).add ((db _).hasDerivAt.comp t r),
    (((dda _).hasDerivAt.comp t l).mul_const c).add
      (((ddb _).hasDerivAt.comp t r).mul_const (-c)), ?_, ?_, ?_⟩
  · simpa only [Function.comp_def,mul_one] using!
      ((da _).hasDerivAt.comp x L).add ((db _).hasDerivAt.comp x R)
  · simpa only [Function.comp_def,mul_one] using!
      ((dda _).hasDerivAt.comp x L).add ((ddb _).hasDerivAt.comp x R)
  · rw [he]
    ring


private theorem combine {ρ E c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (he : E = ρ*c^2)
    {p q : ℝ → ℝ} (base : Wave ρ E p q (fun _ _ => 0))
    (s : Finset ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ n ∈ s, ContDiff ℝ ∞ (g n)) :
    Wave ρ E p q (fun x t => ∑ n ∈ s, sin (((n : ℝ)+1)*π*x)*g n t) := by
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact addMode (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (mode hρ hc he n (g n) (hg n (Finset.mem_insert_self _ _)))

end Wave323880

open Wave323880 in
theorem OMA.solution : type_of% @OMA.S_mo_323880_c2.main := by
  intro ρ E T hρ hE _ p q f hp hq _ _ _ ho s g hg hf
  let c := Real.sqrt (E/ρ)
  have hc : 0 < c := by unfold c; positivity
  have he : E = ρ*c^2 := by
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨A,B,hA,hB,bd,ic⟩ := profiles hp hq ho hc
  obtain ⟨u,v,w,b,d,hu,bu,iu,D⟩ := combine hρ hc he (free he hA hB bd ic) s g hg
  refine ⟨u,(hu.of_le (WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top))).contDiffOn,
    fun t _ => ⟨bu 0 (.inl rfl) t,bu 1 (.inr rfl) t⟩, ?_, ?_⟩
  · intro x _
    exact ⟨(iu x).1,(D x 0).1.deriv.trans (iu x).2⟩
  · intro x hx t ht
    have dt : deriv (fun r => u (x,r)) = v x := funext fun r => (D x r).1.deriv
    have dx : deriv (fun y => u (y,t)) = fun y => w y t :=
      funext fun y => (D y t).2.2.1.deriv
    obtain ⟨_,tv,_,xw,e⟩ := D x t
    rw [dt, dx, tv.deriv, xw.deriv, e, hf x ⟨hx.1.le,hx.2.le⟩ t ⟨ht.1.le,ht.2⟩]

