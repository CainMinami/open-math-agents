import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R4.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R4.H1
-- Credit: @vince-gonzalez

/-!
# Lattice decay from an inequality about boxes of one fixed size

The step asks for a hierarchy whose finite lattice two-point means have exponentially small steps in time. This
split replaces that decay by an inequality about boxes of one fixed physical size R.

H1 (open): there is a hierarchy as in the step for which, with one size R and one constant K, at infinitely many
whole n, on infinitely many lattices and for infinitely many meshes in each:
(1) for a function F of the links in one box of size n, the variance is at most K times the sum, over the boxes of
size R around the grid points, of the squared distance of F from functions that do not see that box;
(2) the insertions are square integrable once the links of the box of size R around them are averaged: their pairing
with a function F that does not see this box is at most K^(1/2) times the norm of F;
(3) the one-point means at n and n + 1 agree up to exp(-k n), which holds if the law of the insertions does not
depend on the site. No decay of correlations is asked. (1) is asked only for functions of the links of one box, so
global sectors of the torus do not enter.

H2: this gives the decay. Averaging over the links of a box is a projection, and boxes without a common plaquette
commute. By (1) one pass through all boxes shrinks the variance by a fixed factor: what is still uneven after a pass
is bounded by what the pass took away. This is the argument of the detectability lemma (Aharonov, Arad, Landau,
Vazirani; short proof by Anshu, Arad, Vidick). The boxes are passed in a fixed number of groups, so one pass moves the
support by a fixed distance. Hence about n passes fit between the two insertions, and each gains a factor.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory Filter

/-- A hierarchy with the box inequality for the lattice fields of dimension 4. -/
def H1 : Prop := ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
    ∀ c S : T.Tag, S.1 = 4 → T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
    let F := fun s (t : ℝ) => T.correlation s ![c, S]
      (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
    (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ A * ‖F none n - F none (n + 1)‖) ∧
    ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ (R : ℕ) (K κ : ℝ), 0 < K ∧ 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
      ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      let D := (C.denominator N).val
      let l := C.period (order k) * C.denominator N
      let μ := wilsonLaw g l (C.beta N (order k)) C.haar
      let A := fun i => C.insertion N (order k) (v i)
      let B := fun (m : ℕ) (w : Axis → ZMod (C.period (order k)).val) (s : Site l) => ∀ a, ∃ j : ℤ, |j| ≤ (m * D : ℕ) ∧
        s a = (((w a).val * D : ℕ) : ZMod l.val) + (j : ZMod l.val)
      let On := fun (S : Site l → Prop) (F : C(Configuration g l, ℂ)) => ∀ U V, (∀ e, S e.1 → U e = V e) → F U = F V
      (∀ w' F (F' : _ → C(Configuration g l, ℂ)), On (B n w') F → (∀ w, On (fun s => ¬ B R w s) (F' w)) →
        ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂μ) ∧
      (∀ i w x, B 1 w x → ∀ F, On (fun s => ¬ B R w s) F → ‖∫ U, A i x U * F U ∂μ‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂μ) ∧
      ∀ x y, ‖C.place N (order k) x‖ < r → ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖∫ U, A 0 x U ∂μ‖ * ‖∫ U, A 1 y U ∂μ - ∫ U, A 1 (y + Pi.single timeAxis (D : ZMod l.val)) U ∂μ‖ ≤ Real.exp (-(κ * n))

/-- The box inequality gives small steps of the smeared lattice means. -/
def H2 : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ), WilsonRegularity C → StrictMono order →
    ∀ v : Fin 2 → C.Token,
    (∃ (R : ℕ) (K κ : ℝ), 0 < K ∧ 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
      ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      let D := (C.denominator N).val
      let l := C.period (order k) * C.denominator N
      let μ := wilsonLaw g l (C.beta N (order k)) C.haar
      let A := fun i => C.insertion N (order k) (v i)
      let B := fun (m : ℕ) (w : Axis → ZMod (C.period (order k)).val) (s : Site l) => ∀ a, ∃ j : ℤ, |j| ≤ (m * D : ℕ) ∧
        s a = (((w a).val * D : ℕ) : ZMod l.val) + (j : ZMod l.val)
      let On := fun (S : Site l → Prop) (F : C(Configuration g l, ℂ)) => ∀ U V, (∀ e, S e.1 → U e = V e) → F U = F V
      (∀ w' F (F' : _ → C(Configuration g l, ℂ)), On (B n w') F → (∀ w, On (fun s => ¬ B R w s) (F' w)) →
        ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂μ) ∧
      (∀ i w x, B 1 w x → ∀ F, On (fun s => ¬ B R w s) F → ‖∫ U, A i x U * F U ∂μ‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂μ) ∧
      ∀ x y, ‖C.place N (order k) x‖ < r → ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖∫ U, A 0 x U ∂μ‖ * ‖∫ U, A 1 y U ∂μ - ∫ U, A 1 (y + Pi.single timeAxis (D : ZMod l.val)) U ∂μ‖ ≤ Real.exp (-(κ * n))) →
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4.H1 := by
  intro h1 h2 g hn hs
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, hG, h⟩ := h1 g hn hs
  refine ⟨C, hr, o, ho, T, hp, hc, hw, hG, fun c S hS hc' => ⟨(h c S hS hc').1, ?_⟩⟩
  obtain ⟨v, hv, hb⟩ := (h c S hS hc').2
  exact ⟨v, hv, h2 g C o hr ho v hb⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4_H1_R1
