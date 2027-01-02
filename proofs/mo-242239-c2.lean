import OMAStatements.S_mo_242239_c2
import Mathlib

namespace W242239
open OMA.S_mo_242239_c2

lemma step' {f : ℝ → ℝ} {U : Set Pt} {p q : Pt} {a : Real.Angle} (h : Travel f U p q a)
    (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (beg : (x 0, y 0) = q) (inside : ∀ t ∈ Set.Icc (0:ℝ) 1, (x t, y t) ∈ U)
    {r : Pt} {b : ℝ} (hr : (x 1, y 1) = r)
    (hb : (∫ t in (0:ℝ)..1, deriv f (x t) * deriv y t) = b) :
    Travel f U p r (a + (b : Real.Angle)) := by
  subst hr; rw [← hb]; exact Travel.step h x y hx hy beg inside

lemma mono {f : ℝ → ℝ} {U V : Set Pt} (hUV : U ⊆ V) {p q : Pt} {a : Real.Angle} (h : Travel f U p q a) :
    Travel f V p q a := by
  induction h with
  | start hp => exact Travel.start (hUV hp)
  | step prev x y hx hy beg inside ih => exact Travel.step ih x y hx hy beg (fun t ht => hUV (inside t ht))

lemma zeroHol {f : ℝ → ℝ} (hd : ∀ x, deriv f x = 0) {U : Set Pt} {p q : Pt} {a : Real.Angle}
    (h : Travel f U p q a) : a = 0 := by
  induction h with
  | start hp => rfl
  | step prev x y hx hy beg inside ih => rw [ih]; simp [hd]

lemma build (f : ℝ → ℝ) (p c : Pt) (M s ξ η : ℝ) (hp : p ≠ c)
    (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, (p.1, p.2 + (M - p.2) * t) ≠ c) (h2 : M ≠ c.2)
    (h3 : ∀ t ∈ Set.Icc (0:ℝ) 1, M + s * t ≠ c.2) :
    Travel f {z | z ≠ c} p p (((deriv f η - deriv f ξ) * s : ℝ) : Real.Angle) := by
  have h3' : ∀ t ∈ Set.Icc (0:ℝ) 1, M + s + -s * t ≠ c.2 := by
    intro t ht
    have := h3 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    convert this using 1; ring
  have h31 : M + s ≠ c.2 := by simpa using h3 1 ⟨zero_le_one, le_rfl⟩
  have T0 : Travel f {z | z ≠ c} p p 0 := Travel.start hp
  have T1 := step' T0 (fun _ => p.1) (fun t => p.2 + (M - p.2) * t) (by fun_prop) (by fun_prop)
    (by simp) (fun t ht => h1 t ht) (r := (p.1, M)) (b := deriv f p.1 * (M - p.2)) (by simp) (by simp)
  have T2 := step' T1 (fun t => p.1 + (η - p.1) * t) (fun _ => M) (by fun_prop) (by fun_prop)
    (by simp) (fun t _ h => h2 (congrArg Prod.snd h)) (r := (η, M)) (b := 0) (by simp) (by simp)
  have T3 := step' T2 (fun _ => η) (fun t => M + s * t) (by fun_prop) (by fun_prop)
    (by simp) (fun t ht h => h3 t ht (congrArg Prod.snd h)) (r := (η, M + s)) (b := deriv f η * s)
    (by simp) (by simp)
  have T4 := step' T3 (fun t => η + (ξ - η) * t) (fun _ => M + s) (by fun_prop) (by fun_prop)
    (by simp) (fun t _ h => h31 (congrArg Prod.snd h)) (r := (ξ, M + s)) (b := 0) (by simp) (by simp)
  have T5 := step' T4 (fun _ => ξ) (fun t => M + s + -s * t) (by fun_prop) (by fun_prop)
    (by simp) (fun t ht h => h3' t ht (congrArg Prod.snd h)) (r := (ξ, M)) (b := deriv f ξ * -s)
    (by simp) (by simp)
  have T6 := step' T5 (fun t => ξ + (p.1 - ξ) * t) (fun _ => M) (by fun_prop) (by fun_prop)
    (by simp) (fun t _ h => h2 (congrArg Prod.snd h)) (r := (p.1, M)) (b := 0) (by simp) (by simp)
  have T7 := step' T6 (fun _ => p.1) (fun t => M + (p.2 - M) * t) (by fun_prop) (by fun_prop)
    (by simp) (fun t ht h => h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by rw [← h]; exact Prod.ext rfl (by ring)))
    (r := p) (b := deriv f p.1 * (p.2 - M)) (by simp) (by simp)
  convert T7 using 1
  rw [← Real.Angle.coe_zero]
  simp only [← Real.Angle.coe_add]
  congr 1
  ring

lemma affine {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x) (a : ℝ) (hd : ∀ x, deriv f x = a) :
    ∀ x y, f x = f y := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : ∀ x, f x - a * x = f 0 - a * 0 := by
    intro x
    apply is_const_of_deriv_eq_zero (f := fun x => f x - a * x) (by fun_prop)
    intro y
    rw [deriv_fun_sub (hdf y) (by fun_prop), hd]
    simp
  have ha : a = 0 := by
    by_contra ha
    have := hg (-(f 0 + 1) / a)
    have h2 := hpos (-(f 0 + 1) / a)
    have e : a * (-(f 0 + 1) / a) = -(f 0 + 1) := by field_simp
    rw [e] at this
    linarith
  intro x y
  have := hg x; have := hg y
  simp only [ha, zero_mul, sub_zero] at *
  linarith

lemma full (f : ℝ → ℝ) (c p : Pt) (hp : p ≠ c) (ξ η : ℝ) (hne : deriv f η - deriv f ξ ≠ 0) :
    hol f {z | z ≠ c} p = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro θ
  induction θ using Real.Angle.induction_on with
  | h r =>
  set s := r / (deriv f η - deriv f ξ)
  have hs : (deriv f η - deriv f ξ) * s = r := by simp only [s]; field_simp
  rw [← hs]
  have hst : ∀ t ∈ Set.Icc (0:ℝ) 1, -|s| ≤ s * t ∧ s * t ≤ |s| := by
    intro t ht
    have := neg_abs_le s; have := le_abs_self s
    constructor <;> nlinarith [abs_nonneg s, ht.1, ht.2]
  by_cases hup : c.1 = p.1 ∧ p.2 < c.2
  · set M := min p.2 c.2 - |s| - 1
    have hM1 : M ≤ p.2 := by simp only [M]; linarith [min_le_left p.2 c.2, abs_nonneg s]
    have hM2 : M + |s| < c.2 := by simp only [M]; linarith [min_le_right p.2 c.2]
    refine build f p c M s ξ η hp (fun t ht h => ?_) (by linarith [abs_nonneg s]) (fun t ht => by
      linarith [(hst t ht).2])
    have := congrArg Prod.snd h
    simp only at this
    nlinarith [ht.1, hup.2]
  · set M := max p.2 c.2 + |s| + 1
    have hM1 : p.2 ≤ M := by simp only [M]; linarith [le_max_left p.2 c.2, abs_nonneg s]
    have hM2 : c.2 < M - |s| := by simp only [M]; linarith [le_max_right p.2 c.2]
    refine build f p c M s ξ η hp (fun t ht h => ?_) (by linarith [abs_nonneg s]) (fun t ht => by
      linarith [(hst t ht).1])
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only at e1 e2
    have hc : c.2 < p.2 := by
      rcases lt_trichotomy c.2 p.2 with h' | h' | h'
      · exact h'
      · exact absurd (Prod.ext e1.symm h') hp.symm
      · exact absurd ⟨e1.symm, h'⟩ hup
    nlinarith [ht.1]

end W242239

open W242239 OMA.S_mo_242239_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_242239_c2.main := by
  intro f hf hpos c p hp
  by_cases hd : ∃ ξ η, deriv f η - deriv f ξ ≠ 0
  · obtain ⟨ξ, η, hne⟩ := hd
    have h1 := full f c p hp ξ η hne
    have h2 : hol f Set.univ p = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro θ
      have : θ ∈ hol f {z | z ≠ c} p := by rw [h1]; trivial
      exact mono (Set.subset_univ _) this
    have hnc : ∃ x y, f x ≠ f y := by
      by_contra hc
      push Not at hc
      apply hne
      have : ∀ x, deriv f x = 0 := fun x => by
        have : f = fun _ => f 0 := funext fun y => hc y 0
        rw [this]; simp
      rw [this, this, sub_zero]
    refine ⟨h1.trans h2.symm, ⟨fun _ => hnc, fun _ => h2⟩, fun hc => absurd hnc (by push Not; exact hc)⟩
  · push Not at hd
    have hc := affine hf hpos (deriv f 0) (fun x => by linarith [hd 0 x])
    have h0 : ∀ x, deriv f x = 0 := fun x => by
      have : f = fun _ => f 0 := funext fun y => hc y 0
      rw [this]; simp
    have key : ∀ U : Set Pt, p ∈ U → hol f U p = {0} := by
      intro U hU
      ext a
      exact ⟨fun h => zeroHol h0 h, fun h => by rw [h]; exact Travel.start hU⟩
    refine ⟨by rw [key _ hp, key Set.univ (Set.mem_univ p)], ⟨fun h => ?_, fun ⟨x, y, hxy⟩ => absurd (hc x y) hxy⟩,
      fun _ => key Set.univ (Set.mem_univ p)⟩
    exfalso
    rw [key Set.univ (Set.mem_univ p)] at h
    have : (Real.pi : Real.Angle) ∈ ({0} : Set Real.Angle) := by rw [h]; trivial
    exact Real.Angle.pi_ne_zero this
