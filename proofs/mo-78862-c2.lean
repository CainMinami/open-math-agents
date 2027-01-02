import OMAStatements.S_mo_78862_c2

open OMA.S_mo_78862_c2 Complex Filter
open scoped Topology
namespace EulerProof

lemma germ {f g : Fn} {q : ℂ} (h : f =ᶠ[𝓝 q] g) :
    euler f =ᶠ[𝓝 q] euler g := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact congrArg (z * ·) hz.deriv_eq

lemma ez (n : ℕ) : (euler^[n]) (fun _ => 0) = (fun _ => 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    simp [euler]

lemma general (n : ℕ) (a : Fin n → Fn) (b : ℂ) (γ : Path b b) :
    (∀ f g, Monodromy γ (equation a ∘ euler) f g →
      Monodromy γ (equation a) (euler f) (euler g)) ∧
    (∀ c : ℂ, Monodromy γ (equation a ∘ euler) (fun _ => c) (fun _ => c)) := by
  constructor
  · rintro f g ⟨F, h, k, sol, cont⟩
    refine ⟨fun t => euler (F t), germ h, germ k, ?_, ?_⟩
    · intro t
      exact ⟨analyticAt_id.mul (sol t).1.deriv, (sol t).2⟩
    · intro t
      filter_upwards [cont t] with s hs using germ hs
  · intro c
    refine ⟨fun _ _ => c, .rfl, .rfl, ?_, fun _ => Eventually.of_forall fun _ => .rfl⟩
    intro t
    refine ⟨analyticAt_const, Eventually.of_forall fun q => ?_⟩
    have h : euler (fun _ => c) = (fun _ => 0) := by funext z; simp [euler]
    simp [Function.comp_apply, h, equation, ez]

lemma constancy {f : Fn} (h : Factor 0 f) (z : ℂ) : f z = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv, zero_mul]) z 0

lemma periodic {f : Fn} (h : Factor 1 f) {w : ℂ} (hw : exp w = 1) : f w = f 0 := by
  have k : Factor 0 (fun z => f z / exp z) := by
    intro z
    have d := (h z).div (Complex.hasDerivAt_exp z) (exp_ne_zero z)
    rw [one_mul, sub_self, zero_div] at d
    rw [zero_mul]
    exact d
  simpa [hw] using constancy k w


lemma factors (w : ℂ) (hw : exp w = 1) (x y : ℂ) :
    (factorMonodromy 0 w x y ↔ y = x) ∧ (factorMonodromy 1 w x y ↔ y = x) := by
  constructor
  · constructor
    · rintro ⟨f, h, rfl, rfl⟩
      exact constancy h w
    · intro hy
      subst y
      exact ⟨fun _ => x, fun z => by simpa using hasDerivAt_const z x, rfl, rfl⟩
  · constructor
    · rintro ⟨f, h, rfl, rfl⟩
      exact periodic h hw
    · intro hy
      subst y
      refine ⟨fun z => x * exp z, ?_, by simp, by simp [hw]⟩
      intro z
      simpa using (Complex.hasDerivAt_exp z).const_mul x

lemma composites (w : ℂ) (hw : exp w = 1) (x y : ℂ × ℂ) :
    (compositeMonodromy 0 w x y ↔ y = (x.1 + w * x.2, x.2)) ∧
    (compositeMonodromy 1 w x y ↔ y = x) := by
  constructor
  · constructor
    · rintro ⟨f, ⟨hf, h⟩, rfl, rfl⟩
      have k : Factor 0 (fun z => f z - z * deriv f 0) := by
        intro z
        have d := (hf z).hasDerivAt.sub ((hasDerivAt_id' z).mul_const (deriv f 0))
        rw [one_mul, constancy h z, sub_self] at d
        rw [zero_mul]
        exact d
      have e := constancy k w
      simp only [zero_mul, sub_zero] at e
      exact Prod.ext (by dsimp; linear_combination e) (constancy h w)
    · intro hy
      subst y
      let f : Fn := fun z => x.1 + z * x.2
      have d (z : ℂ) : HasDerivAt f x.2 z := by
        simpa [f] using ((hasDerivAt_id' z).mul_const x.2).const_add x.1
      have hd : deriv f = fun _ => x.2 := funext fun z => (d z).deriv
      refine ⟨f, ⟨fun z => (d z).differentiableAt, ?_⟩, by simp [f], by simp [f]⟩
      rw [hd]
      intro z
      simpa using hasDerivAt_const z x.2
  · constructor
    · rintro ⟨f, ⟨hf, h⟩, rfl, rfl⟩
      have k : Factor 0 (fun z => f z - deriv f z) := by
        intro z
        have d := (hf z).hasDerivAt.sub (h z)
        rw [one_mul, sub_self] at d
        rw [zero_mul]
        exact d
      have e := constancy k w
      rw [periodic h hw] at e
      exact Prod.ext (sub_left_inj.mp e) (periodic h hw)
    · intro hy
      subst y
      let f : Fn := fun z => (x.1 - x.2) + x.2 * exp z
      have d (z : ℂ) : HasDerivAt f (x.2 * exp z) z :=
        ((Complex.hasDerivAt_exp z).const_mul x.2).const_add (x.1 - x.2)
      have hd : deriv f = fun z => x.2 * exp z := funext fun z => (d z).deriv
      refine ⟨f, ⟨fun z => (d z).differentiableAt, ?_⟩, by simp [f], by simp [f, hw]⟩
      rw [hd]
      intro z
      simpa using (Complex.hasDerivAt_exp z).const_mul x.2

end EulerProof
open EulerProof

theorem OMA.solution : type_of% @OMA.S_mo_78862_c2.main := by
  refine ⟨fun n _ a b γ _ => general n a b γ, ?_, fun w hw =>
    ⟨factors w hw, composites w hw⟩, ?_⟩
  · intro f z hf
    simpa only [euler, mul_comm] using hf.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  · let w : ℂ := 2 * Real.pi * I
    have hw : exp w = 1 := exp_two_pi_mul_I
    refine ⟨w, hw, (0, 1), (w, 1), (composites w hw _ _).1.mpr (by simp), ?_⟩
    rw [(composites w hw _ _).2]
    simp [w]
