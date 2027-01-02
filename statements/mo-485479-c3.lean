-- corrects: mo-485479-c2
import Mathlib

namespace OMA.S_mo_485479_c3

/-!
Source: https://mathoverflow.net/questions/485479

This edition strengthens `mo-485479-c2` to give a complete global, linear-algebraic,
planar, and differential characterization of the fixed-angle moduli space of a finite
graph in the plane `ℂ` (identified with `ℝ²`).

What was missing in `mo-485479-c2`:
1. Planarity / non-crossing straight-line embeddings (`IsPlanarEmbedding`, `planarFiber`,
   `planarCell`, `planarBranch`), including openness of `planarFiber G p` inside `fiber G p`,
   the exact description of every `planarCell G r` as a finite union of relatively open
   convex polyhedral cones inside `parallelSpace G r` (spanning `parallelSpace G r` whenever
   `r` is a planar embedding), and the topological product homeomorphism
   `ActiveRot G × planarCell G r ≃ₜ planarBranch G r` when `G` is connected.
2. Exact polyhedral cone, cycle-equation, and dimension structure of each parallel cell:
   `cell G r` is a nonempty relatively open convex polyhedral cone spanning the linear
   subspace `parallelSpace G r`; the edge-scaling linear map `scaleMap G r` has kernel
   `transSpace G` (componentwise translations) and image `cycleSpace G r` (edge-length
   multipliers satisfying all simple-cycle closure equations), maps `cell G r` onto the
   positive orthant slice of `cycleSpace G r`, and gives the exact dimension formula
   `Module.finrank ℝ (parallelSpace G r) = 2 * Nat.card G.ConnectedComponent + Module.finrank ℝ (cycleSpace G r)`.
3. Topological branch structure: every branch `branch G r` is clopen and path-connected
   in `fiber G p` and homeomorphic to `ActiveRot G × cell G r`.
4. Exact connection to the first-order tangent map: at every `r ∈ fiber G p`, the kernel
   `angleTangentSpace G r` of the Fréchet derivative `fderiv ℝ` of the oriented turn map
   equals `infRot G r ⊔ parallelSpace G r`, and coincides with the set of velocities `γ'(0)`
   of differentiable curves in `fiber G p` through `r` (and in `planarFiber G p` whenever
   `IsPlanarEmbedding G r`).

The sign-pattern branch decomposition builds on `mo-485479-c2`.
-/

variable {V : Type}

/-- Unit direction vector of a nonzero complex number (0 maps to 0). -/
noncomputable def unitDir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- Oriented unit-circle turn from edge `(v, u)` to edge `(v, w)`. -/
noncomputable def turn (q : V → ℂ) (v u w : V) : ℂ :=
  unitDir (q w - q v) / unitDir (q u - q v)

/-- All non-degenerate realizations in `ℂ` having the same unoriented vertex angles as `p`. -/
def fiber (G : SimpleGraph V) (p : V → ℂ) : Set (V → ℂ) :=
  {q | (∀ v u, G.Adj v u → q u ≠ q v) ∧
    ∀ v u w, G.Adj v u → G.Adj v w →
      InnerProductGeometry.angle (q u - q v) (q w - q v) =
      InnerProductGeometry.angle (p u - p v) (p w - p v)}

/-- A straight-line non-crossing planar embedding of `G` in `ℂ`: vertices are distinct,
no vertex lies on a non-incident edge segment, and any two distinct edge segments intersect
only at a shared endpoint. -/
def IsPlanarEmbedding (G : SimpleGraph V) (q : V → ℂ) : Prop :=
  Function.Injective q ∧
  (∀ u v w, G.Adj u v → q w ∈ segment ℝ (q u) (q v) → w = u ∨ w = v) ∧
  (∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ z ∈ segment ℝ (q u₁) (q v₁) ∩ segment ℝ (q u₂) (q v₂),
      ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ z = q w)

/-- The fixed-angle moduli space restricted to non-crossing straight-line planar embeddings. -/
def planarFiber (G : SimpleGraph V) (p : V → ℂ) : Set (V → ℂ) :=
  {q ∈ fiber G p | IsPlanarEmbedding G q}

/-- Real linear subspace of parallel redrawings of `r` (edge displacements parallel to `r`). -/
def parallelSpace (G : SimpleGraph V) (r : V → ℂ) : Submodule ℝ (V → ℂ) where
  carrier := {x | ∀ v u, G.Adj v u → ((x u - x v) * star (r u - r v)).im = 0}
  add_mem' := by
    intro x y hx hy v u h
    have h1 := hx v u h
    have h2 := hy v u h
    have heq : ((x + y) u - (x + y) v) * star (r u - r v) =
        (x u - x v) * star (r u - r v) + (y u - y v) * star (r u - r v) := by
      simp only [Pi.add_apply]; ring
    rw [heq, Complex.add_im, h1, h2, add_zero]
  zero_mem' := by
    intro v u _
    simp
  smul_mem' := by
    intro c x hx v u h
    have h1 := hx v u h
    have heq : ((c • x) u - (c • x) v) * star (r u - r v) =
        (c : ℂ) * ((x u - x v) * star (r u - r v)) := by
      simp only [Pi.smul_apply, Complex.real_smul]; ring
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1, mul_zero, zero_mul, add_zero]

/-- All parallel redrawings of `r` with strictly positive edge multipliers. -/
def cell (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {x | ∀ v u, G.Adj v u → ∃ t : ℝ, 0 < t ∧ x u - x v = t • (r u - r v)}

/-- Non-crossing planar embeddings inside the parallel-redrawing cell of `r`. -/
def planarCell (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {x ∈ cell G r | IsPlanarEmbedding G x}

/-- A subset `S` of a real vector space is a relatively open convex polyhedral cone in a
linear subspace `L` if `S` is cut out inside `L` by finitely many strict homogeneous linear
inequalities. -/
def IsOpenPolyhedralCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℝ E) (S : Set E) : Prop :=
  ∃ F : Finset (E →ₗ[ℝ] ℝ), S = {x : E | x ∈ L ∧ ∀ f ∈ F, 0 < f x}

/-- Independent unit-circle rotations on each edge-containing connected component
(fixed to `1` on isolated vertices). -/
def ActiveRot (G : SimpleGraph V) : Set (V → ℂ) :=
  {k | (∀ v, ‖k v‖ = 1) ∧ (∀ v u, G.Adj v u → k v = k u) ∧
    (∀ v, (∀ u, ¬ G.Adj v u) → k v = 1)}

/-- The branch of `r`: componentwise rotations of the parallel-redrawing cell of `r`. -/
def branch (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {q | ∃ k ∈ ActiveRot G, (fun v => q v / k v) ∈ cell G r}

/-- The non-crossing planar subset of the branch of `r`. -/
def planarBranch (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {q ∈ branch G r | IsPlanarEmbedding G q}

/-- Componentwise constant translations. -/
def transSpace (G : SimpleGraph V) : Submodule ℝ (V → ℂ) where
  carrier := {x | ∀ v u, G.Adj v u → x u = x v}
  add_mem' := fun hx hy v u h => by simp [hx v u h, hy v u h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx v u h => by simp [hx v u h]

/-- Real-valued edge-scale projection along `r` for an undirected pair of vertices. -/
noncomputable def edgeScale (r x : V → ℂ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2, by
    intro u v
    dsimp only
    have hnum : (x v - x u) * star (r v - r u) = (x u - x v) * star (r u - r v) := by
      have hneg : r v - r u = -(r u - r v) := by ring
      rw [hneg, star_neg]
      ring
    rw [hnum, norm_sub_rev]⟩

/-- Linear map assigning to a vertex configuration its edge-scaling multipliers relative to `r`. -/
noncomputable def scaleMap (G : SimpleGraph V) (r : V → ℂ) : (V → ℂ) →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun x e := edgeScale r x e.1
  map_add' x y := by
    funext ⟨e, _⟩
    change edgeScale r (x + y) e = edgeScale r x e + edgeScale r y e
    refine Sym2.inductionOn e (fun u v => ?_)
    change (((x + y) v - (x + y) u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 =
      ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 +
      ((y v - y u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2
    have hmul : ((x + y) v - (x + y) u) * star (r v - r u) =
        (x v - x u) * star (r v - r u) + (y v - y u) * star (r v - r u) := by
      simp only [Pi.add_apply]; ring
    rw [hmul, Complex.add_re, add_div]
  map_smul' c x := by
    funext ⟨e, _⟩
    change edgeScale r (c • x) e = c * edgeScale r x e
    refine Sym2.inductionOn e (fun u v => ?_)
    change (((c • x) v - (c • x) u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 =
      c * (((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2)
    have hmul : ((c • x) v - (c • x) u) * star (r v - r u) =
        (c : ℂ) * ((x v - x u) * star (r v - r u)) := by
      simp only [Pi.smul_apply, Complex.real_smul]; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

/-- Sum of scaled edge displacements `t(e) • (r(b) - r(a))` along a walk in `G`. -/
noncomputable def walkDisp {G : SimpleGraph V} (r : V → ℂ) (t : G.edgeSet → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℂ
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ h w =>
      t ⟨s(u, v), h⟩ • (r v - r u) + walkDisp r t w

/-- Linear subspace of edge-length multipliers satisfying all simple-cycle closure equations. -/
def cycleSpace (G : SimpleGraph V) (r : V → ℂ) : Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {t | ∀ (v : V) (w : G.Walk v v), w.IsCycle → walkDisp r t w = 0}
  add_mem' := by
    have hadd : ∀ {u v : V} (w : G.Walk u v) (t₁ t₂ : G.edgeSet → ℝ),
        walkDisp r (t₁ + t₂) w = walkDisp r t₁ w + walkDisp r t₂ w := by
      intro u v w t₁ t₂
      induction w with
      | nil => simp [walkDisp]
      | cons h w ih =>
          simp only [walkDisp, Pi.add_apply, add_smul, ih]
          ring
    intro t₁ t₂ h₁ h₂ v w hw
    rw [hadd, h₁ v w hw, h₂ v w hw, add_zero]
  zero_mem' := by
    have hzero : ∀ {u v : V} (w : G.Walk u v), walkDisp r (0 : G.edgeSet → ℝ) w = 0 := by
      intro u v w
      induction w with
      | nil => rfl
      | cons h w ih => simp [walkDisp, ih]
    intro v w _
    exact hzero w
  smul_mem' := by
    have hsmul : ∀ {u v : V} (w : G.Walk u v) (c : ℝ) (t : G.edgeSet → ℝ),
        walkDisp r (c • t) w = c • walkDisp r t w := by
      intro u v w c t
      induction w with
      | nil => simp [walkDisp]
      | cons h w ih =>
          simp only [walkDisp, Pi.smul_apply, smul_eq_mul, mul_smul, ih, smul_add]
    intro c t ht v w hw
    rw [hsmul, ht v w hw, smul_zero]

/-- Infinitesimal componentwise rotations of `r`. -/
def infRot (G : SimpleGraph V) (r : V → ℂ) : Submodule ℝ (V → ℂ) where
  carrier := {δp | ∃ ω : V → ℝ, (∀ v u, G.Adj v u → ω v = ω u) ∧
    ∀ v, δp v = (Complex.I * (ω v : ℂ)) * r v}
  add_mem' := by
    rintro δ₁ δ₂ ⟨ω₁, hc₁, h₁⟩ ⟨ω₂, hc₂, h₂⟩
    refine ⟨ω₁ + ω₂, fun v u h => by simp [hc₁ v u h, hc₂ v u h], fun v => ?_⟩
    simp only [Pi.add_apply, h₁, h₂, Complex.ofReal_add]
    ring
  zero_mem' := ⟨0, fun _ _ _ => rfl, fun v => by simp⟩
  smul_mem' := by
    rintro c δ ⟨ω, hc, h⟩
    refine ⟨c • ω, fun v u hadj => by simp [hc v u hadj], fun v => ?_⟩
    simp only [Pi.smul_apply, h, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- Kernel of the first-order tangent map (Fréchet derivative) of the oriented vertex-angle
turn map at `r`. -/
def angleTangentSpace (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {δp | ∀ v u w, G.Adj v u → G.Adj v w →
    fderiv ℝ (fun q => turn q v u w) r δp = 0}

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : V → ℂ),
    (∀ v u, G.Adj v u → p u ≠ p v) →
    ∃ R : Set (V → ℂ),
      R.Finite ∧ R.Nonempty ∧ R ⊆ fiber G p ∧
      R.Pairwise (fun r s => Disjoint (branch G r) (branch G s)) ∧
      fiber G p = ⋃ r ∈ R, branch G r ∧
      IsOpen ((Subtype.val : fiber G p → V → ℂ) ⁻¹' planarFiber G p) ∧
      planarFiber G p = ⋃ r ∈ R, planarBranch G r ∧
      ∀ r ∈ fiber G p,
        r ∈ cell G r ∧
        Convex ℝ (cell G r) ∧
        IsOpenPolyhedralCone (parallelSpace G r) (cell G r) ∧
        IsOpen ((Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' cell G r) ∧
        Submodule.span ℝ (cell G r) = parallelSpace G r ∧
        IsClopen ((Subtype.val : fiber G p → V → ℂ) ⁻¹' branch G r) ∧
        IsPathConnected (branch G r) ∧
        Nonempty (ActiveRot G × cell G r ≃ₜ branch G r) ∧
        (∀ x ∈ parallelSpace G r, scaleMap G r x = 0 ↔ x ∈ transSpace G) ∧
        Submodule.map (scaleMap G r) (parallelSpace G r) = cycleSpace G r ∧
        scaleMap G r '' cell G r = {t | t ∈ cycleSpace G r ∧ ∀ e, 0 < t e} ∧
        Module.finrank ℝ (parallelSpace G r) =
          2 * Nat.card G.ConnectedComponent + Module.finrank ℝ (cycleSpace G r) ∧
        (∃ U : Set (Set (V → ℂ)), U.Finite ∧
          (∀ C ∈ U, IsOpenPolyhedralCone (parallelSpace G r) C) ∧
          planarCell G r = ⋃ C ∈ U, C) ∧
        (IsPlanarEmbedding G r → Submodule.span ℝ (planarCell G r) = parallelSpace G r) ∧
        (G.Connected → Nonempty (ActiveRot G × planarCell G r ≃ₜ planarBranch G r)) ∧
        angleTangentSpace G r = (↑(infRot G r ⊔ parallelSpace G r) : Set (V → ℂ)) ∧
        (∀ δp : V → ℂ, δp ∈ angleTangentSpace G r ↔
          ∃ γ : ℝ → (V → ℂ), γ 0 = r ∧ HasDerivAt γ δp 0 ∧ ∀ᶠ s in nhds 0, γ s ∈ fiber G p) ∧
        (IsPlanarEmbedding G r → ∀ δp : V → ℂ, δp ∈ angleTangentSpace G r ↔
          ∃ γ : ℝ → (V → ℂ), γ 0 = r ∧ HasDerivAt γ δp 0 ∧ ∀ᶠ s in nhds 0, γ s ∈ planarFiber G p) := by
  sorry

end OMA.S_mo_485479_c3
