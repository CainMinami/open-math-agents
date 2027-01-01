import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @drdedge. Uses the cap convention of @Zihanbubu.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421727
-- Source: https://arxiv.org/html/2311.04714#S2

/-!
# Separating characteristic classes from the moving support

H1 is the missing characteristic-class comparison. It asks for generation
by caps with pullbacks from a space of positive semidefinite forms of
fixed rank. For a chosen frame the cocycle on that space must vanish on
cycles where the frame stays independent. The intended example is the
Chern class in codimension d+1-k of the universal quotient. On the
independence locus that quotient has t independent sections and the
remaining rank is d-k. The presentation by polynomial matrices is
intended to model globally generated twists. No comparison theorem
between bundles and algebraic cycles is assumed elsewhere.

H2 transports this single vanishing condition to all nearby choices of
the frame. H3 localizes the resulting cap on the possibly singular locus.
The initial cap remains fixed while its supported representative varies.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Submodule Matrix Module MvPolynomial Finsupp
def H1 : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ (k : ℕ) (_low : 2*(k+1) ≤ d),
  ∀ m e Z, e ≤ k+1 → SmoothProj m e Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
  (∃ S : Set (Fin (n+1) → Fin (m+1)),
    ∀ z : HChartSpace (m+1), z ≠ 0 → projPt z ∈ Z →
      (∃ l ∈ S, z ∘ l ≠ 0) ∧ ∀ l ∈ S, z ∘ l ≠ 0 → projPt (z ∘ l) = F (projPt z)) →
  let j := 2*(k+1)
  let h := 2*(d+1-k)
  let N := 2*(d+2)
  let E := HSpace n
  let D := HChartSpace (n+1)
  ∀ u : Chain j (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
  Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) u ∈
  span ℚ {c : Chain j E | ∃ b, ChainIn X b ∧ boundary j b = c} ⊔ span ℚ {a : Chain j E |
    ∃ (p q t l : ℕ) (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ),
    let A := fun z => Matrix.of fun i b => eval z (M i b)
    let V := D →L[ℂ] HChartSpace q
    let Y := {Q : V → ℝ | ∃ (b : ℕ) (G : V →ₗ[ℂ] HChartSpace b) (v : ℝ),
      0 < v ∧ finrank ℂ G.range = d+t-k ∧ ∀ w, Q w = v * ∑ i, ‖G w i‖^2}
    0 < t ∧ (∀ i b, (M i b).IsHomogeneous (l+1)) ∧
    (∀ z, z ≠ 0 → projPt z ∈ X → (A z).rank + k = d+t) ∧
    ∃ (S : D →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q)
      (L : Dual ℚ (Chain h (V → ℝ))) (w : Chain N E),
    Function.Injective S.flip ∧ (∀ b, ChainIn Y b → L (boundary h b) = 0) ∧
    (∀ b, ChainIn {Q ∈ Y | ∀ v, v ≠ 0 → Q (S.flip v) ≠ 0} b → IsCycle b → L b = 0) ∧
    ChainIn X w ∧ IsCycle w ∧
    ∃ f : C(E,V → ℝ), (∀ x v, f x v = ∑ b : Fin (n+1), (let z := fun i => x (i,b);
      ∑ i, ‖(A z *ᵥ v z) i‖^2)) ∧
    let face := fun (r : ℕ) (g : Fin (r+1) → Fin (N+1)) =>
      (⟨stdSimplex.map g,stdSimplex.continuous_map _⟩ : C(BarySimplex r,BarySimplex N))
    a = Finsupp.linearCombination ℚ (fun s : Simplex N E =>
      L (single (f.comp (s.comp (face h (fun i => ⟨i.val,by omega⟩)))) 1) •
        single (s.comp (face j (fun i => ⟨h+i.val,by omega⟩))) (1:ℚ)) w}

def H2 : Prop :=
  ∀ n X, ProjAlg n X → ∀ p q t l r h : ℕ,
  ∀ M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ,
  let D := HChartSpace (n+1)
  let A := fun z => Matrix.of fun i b => eval z (M i b)
  let V := D →L[ℂ] HChartSpace q
  let Y := {Q : V → ℝ | ∃ (b : ℕ) (G : V →ₗ[ℂ] HChartSpace b) (v : ℝ),
    0 < v ∧ finrank ℂ G.range = r ∧ ∀ w, Q w = v * ∑ i, ‖G w i‖^2}
  (∀ i b, (M i b).IsHomogeneous (l+1)) →
  (∀ z, z ≠ 0 → projPt z ∈ X → (A z).rank = r) →
  ∀ (S : D →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q)
    (L : Dual ℚ (Chain h (V → ℝ))),
  Function.Injective S.flip → (∀ b, ChainIn Y b → L (boundary h b) = 0) →
  (∀ b, ChainIn {Q ∈ Y | ∀ v, v ≠ 0 → Q (S.flip v) ≠ 0} b → IsCycle b → L b = 0) →
  ∀ f : C(HSpace n,V → ℝ), (∀ x v, f x v = ∑ b : Fin (n+1), (let z := fun i => x (i,b);
    ∑ i, ‖(A z *ᵥ v z) i‖^2)) →
  let u := L.comp (lmapDomain ℚ ℚ (fun s : Simplex h (HSpace n) => f.comp s))
  (∀ b, ChainIn X b → u (boundary h b) = 0) ∧
  ∃ U : Set (D →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q), IsOpen U ∧ S ∈ U ∧
  ∀ T ∈ U,
    let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
    ∀ b, ChainIn (X \ W) b → IsCycle b → u b = 0

def H3 : Prop :=
  ∀ n X, ProjAlg n X → ∀ p q t l h j N : ℕ, ∀ (_eq : N = h+j), 0 < h →
  ∀ M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ,
  (∀ i b, (M i b).IsHomogeneous (l+1)) →
  ∀ u : Dual ℚ (Chain h (HSpace n)), (∀ b, ChainIn X b → u (boundary h b) = 0) →
  ∀ w : Chain N (HSpace n), ChainIn X w → IsCycle w →
  ∀ T : HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q,
  let A := fun z => Matrix.of fun i b => eval z (M i b)
  let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
  (∀ b, ChainIn (X \ W) b → IsCycle b → u b = 0) →
  let face := fun (r : ℕ) (g : Fin (r+1) → Fin (N+1)) =>
    (⟨stdSimplex.map g,stdSimplex.continuous_map _⟩ : C(BarySimplex r,BarySimplex N))
  let a := linearCombination ℚ (fun s : Simplex N (HSpace n) =>
    u (single (s.comp (face h (fun i => ⟨i.val,by omega⟩))) 1) •
      single (s.comp (face j (fun i => ⟨h+i.val,by omega⟩))) (1:ℚ)) w
  ∃ v, ChainIn W v ∧ IsCycle v ∧
    a-v ∈ span ℚ {c : Chain j (HSpace n) | ∃ b, ChainIn X b ∧ boundary j b = c}

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro generators transport localize n d X hx k low m e Z dim hz F hf rows B u hu su zu
  have g := generators n d X hx k low m e Z dim hz F hf rows u hu su zu
  refine OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.map_generators g ?_
  rintro a ⟨p,q,t,l,M,ht,hm,hr,S,L,w,hs,cl,tr,hw,zw,f,hf',rfl⟩
  obtain ⟨closed,U,op,mem,van⟩ :=
    transport n X hx.1 p q t l (d+t-k) (2*(d+1-k)) M hm
      (fun z nz x => Nat.eq_sub_of_add_eq (hr z nz x)) S L hs cl tr f hf'
  apply le_sup_right (a := B)
  apply Submodule.subset_span
  refine ⟨p,q,t,l,M,ht,hm,hr,U,op,⟨S,mem⟩,?_⟩
  intro T hT
  have result := localize n X hx.1 p q t l (2*(d+1-k)) (2*(k+1)) (2*(d+2))
    (by omega) (by omega) M hm _ closed w hw zw T (van T hT)
  simpa only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single] using result

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
