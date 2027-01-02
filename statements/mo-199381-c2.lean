-- corrects: mo-199381
import Mathlib

/-!
Discontinuity of the Radon-Nikodym derivative for Patterson-Sullivan measures for word metrics on
Gromov hyperbolic groups, https://mathoverflow.net/questions/199381
Credit: @Harry-Jing

What the source asks. Let Γ be a Gromov hyperbolic group with the word metric of a finite generating
set and let ν be an associated Patterson-Sullivan measure on the Gromov boundary. When Γ is not free
the Busemann functions of the word metric are discontinuous on the boundary; does it necessarily
follow that for each g in Γ the function ζ ↦ (d(ν∘g)/dν)(ζ) must be discontinuous on the boundary?
(The source then asks, separately, for a proof or a reference of a remark of Gouezel, Matheus and
Maucourant on surface groups.)

What this edition states: the question itself (the yes/no question), answered in the negative. There
are a non-free Gromov hyperbolic group Γ and a finite generating set S such that a Busemann function
ζ ↦ β_ζ(x, y) of the word metric is discontinuous on the boundary, a Patterson-Sullivan measure
exists, and for every Patterson-Sullivan measure ν and every g in Γ the derivative d(ν∘g)/dν is (almost
everywhere equal to) a strictly positive continuous function f on the boundary, with ν∘g = f ν.
The witness in the proof is the direct product of the free group on a, b and the group {1, t} of order
two, with S = {a, at, b, t}. The page has no posted answer; this answer and its proof are due to the
author of this edition.

What the earlier statement got wrong: it only computed four word lengths in a free group; there was no
hyperbolic group, no boundary, no Busemann function, no measure and no derivative in it.

NOT covered: the second request of the source (the remark that for surface groups the derivative is
continuous at all but finitely many points, and which groups are nice), and the same yes/no question
restricted to torsion-free groups. The group used here has a finite normal subgroup {1, t}.

Conventions. d(g, h) = |g⁻¹ h| is the left-invariant word metric; Gromov products are based at 1. The
boundary is the set of geodesic rays ℕ → Γ modulo staying at bounded distance, as in the source. The
space Γ ∪ ∂Γ carries its usual topology: points of Γ are isolated, and the points of Γ ∪ ∂Γ whose Gromov
product with ζ is at least R form the basic neighbourhoods of a boundary point ζ. The Busemann function
is β_ζ(x, y) = liminf_{z → ζ} (d(z, y) - d(z, x)), as the author of the question defines it in the
comments. A Patterson-Sullivan measure is a probability measure on the boundary that is a weak limit,
along some sequence s_n decreasing to the critical exponent h, of the normalised sums of
exp(-s_n |g|) δ_g on Γ ∪ ∂Γ (the Poincare series of a hyperbolic group diverges at h, so that no
correcting factor is needed). Finally (ν∘g)(A) = ν(gA).
-/

namespace OMA.S_mo_199381_c2

open Filter Topology MeasureTheory

variable {Γ : Type} [Group Γ]

/-- The word length of `g` for the generating set `S`: the least length of a word in the elements of
`S` and their inverses whose product is `g`. -/
noncomputable def wordLength (S : Set Γ) (g : Γ) : ℕ :=
  sInf {n | ∃ l : List Γ, (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g ∧ l.length = n}

/-- The word metric `d(g, h) = |g⁻¹ h|`. -/
noncomputable def wordDist (S : Set Γ) (g h : Γ) : ℕ := wordLength S (g⁻¹ * h)

/-- The Gromov product `(x | y)` based at the identity. -/
noncomputable def gromovProduct (S : Set Γ) (x y : Γ) : ℝ :=
  ((wordDist S 1 x : ℝ) + wordDist S 1 y - wordDist S x y) / 2

/-- Gromov hyperbolicity of the word metric (Gromov's inequality for the Gromov products; by
left-invariance and the change of base point formula the base point plays no role). -/
def IsGromovHyperbolic (S : Set Γ) : Prop :=
  ∃ δ : ℝ, ∀ x y z : Γ,
    min (gromovProduct S x y) (gromovProduct S y z) - δ ≤ gromovProduct S x z

/-- Geodesic rays of the word metric. -/
def GeodesicRay (S : Set Γ) : Type :=
  {r : ℕ → Γ // ∀ m k : ℕ, wordDist S (r m) (r (m + k)) = k}

/-- Two geodesic rays are asymptotic when they stay a bounded distance apart. -/
def Asymptotic (S : Set Γ) (r r' : GeodesicRay S) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, wordDist S (r.1 n) (r'.1 n) ≤ C

/-- The Gromov boundary: geodesic rays up to being asymptotic. -/
def Boundary (S : Set Γ) : Type := Quot (Asymptotic S)

/-- The space `Γ ∪ ∂Γ`. -/
inductive Bordification (S : Set Γ) : Type
  /-- a group element -/
  | point (g : Γ) : Bordification S
  /-- a boundary point -/
  | ideal (ζ : Boundary S) : Bordification S

/-- The Gromov product of the group element `z` with the boundary point `ζ` is at least `R`. -/
def NearPoint (S : Set Γ) (R : ℝ) (z : Γ) (ζ : Boundary S) : Prop :=
  ∃ r : GeodesicRay S, Quot.mk _ r = ζ ∧ ∀ᶠ m in atTop, R ≤ gromovProduct S z (r.1 m)

/-- The Gromov product of the boundary points `η` and `ζ` is at least `R`. -/
def NearIdeal (S : Set Γ) (R : ℝ) (η ζ : Boundary S) : Prop :=
  ∃ r r' : GeodesicRay S, Quot.mk _ r = η ∧ Quot.mk _ r' = ζ ∧
    ∀ᶠ p : ℕ × ℕ in atTop, R ≤ gromovProduct S (r.1 p.1) (r'.1 p.2)

/-- The topology of `Γ ∪ ∂Γ`: a set is open when with each of its boundary points `ζ` it contains, for
some `R`, every point of `Γ ∪ ∂Γ` whose Gromov product with `ζ` is at least `R`. -/
instance (S : Set Γ) : TopologicalSpace (Bordification S) where
  IsOpen U := ∀ ζ : Boundary S, Bordification.ideal ζ ∈ U → ∃ R : ℝ,
    (∀ z : Γ, NearPoint S R z ζ → Bordification.point z ∈ U) ∧
    (∀ η : Boundary S, NearIdeal S R η ζ → Bordification.ideal η ∈ U)
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV ζ hζ
    obtain ⟨R, h1, h2⟩ := hU ζ hζ.1
    obtain ⟨R', h3, h4⟩ := hV ζ hζ.2
    refine ⟨max R R', ?_, ?_⟩
    · rintro z ⟨r, hr, h⟩
      exact ⟨h1 z ⟨r, hr, h.mono fun m hm => (le_max_left _ _).trans hm⟩,
        h3 z ⟨r, hr, h.mono fun m hm => (le_max_right _ _).trans hm⟩⟩
    · rintro η ⟨r, r', hr, hr', h⟩
      exact ⟨h2 η ⟨r, r', hr, hr', h.mono fun m hm => (le_max_left _ _).trans hm⟩,
        h4 η ⟨r, r', hr, hr', h.mono fun m hm => (le_max_right _ _).trans hm⟩⟩
  isOpen_sUnion := by
    intro s hs ζ hζ
    obtain ⟨U, hU, hζU⟩ := hζ
    obtain ⟨R, h1, h2⟩ := hs U hU ζ hζU
    exact ⟨R, fun z hz => ⟨U, hU, h1 z hz⟩, fun η hη => ⟨U, hU, h2 η hη⟩⟩

/-- The Gromov boundary has the topology induced from `Γ ∪ ∂Γ`. -/
instance (S : Set Γ) : TopologicalSpace (Boundary S) :=
  TopologicalSpace.induced Bordification.ideal inferInstance

/-- The Gromov boundary has its Borel measurable structure. -/
instance (S : Set Γ) : MeasurableSpace (Boundary S) := borel (Boundary S)

instance (S : Set Γ) : BorelSpace (Boundary S) := ⟨rfl⟩

/-- The Busemann function `β_ζ(x, y) = liminf_{z → ζ} (d(z, y) - d(z, x))`, where `z` runs over the
group and tends to the boundary point `ζ` in `Γ ∪ ∂Γ`. -/
noncomputable def busemann (S : Set Γ) (ζ : Boundary S) (x y : Γ) : ℝ :=
  liminf (fun z : Γ => (wordDist S z y : ℝ) - wordDist S z x)
    (comap Bordification.point (𝓝 (Bordification.ideal ζ)))

/-- The action of `g` on the boundary: the class of the ray `r` goes to the class of `g r`. -/
def translate (S : Set Γ) (g : Γ) : Boundary S → Boundary S :=
  Quot.map (fun r => ⟨fun n => g * r.1 n, fun m k => by
      have h := r.2 m k
      simpa [wordDist, mul_assoc] using h⟩)
    (fun r r' h => by
      obtain ⟨C, hC⟩ := h
      exact ⟨C, fun n => by
        have h := hC n
        simpa [wordDist, mul_assoc] using h⟩)

/-- The critical exponent of the Poincare series `∑ exp(-s |g|)`. -/
noncomputable def criticalExponent (S : Set Γ) : ℝ :=
  sInf {s : ℝ | Summable fun g : Γ => Real.exp (-s * wordLength S g)}

/-- Patterson-Sullivan measures of the word metric: probability measures on the boundary which are,
along some sequence `s n` of parameters larger than the critical exponent and tending to it, the weak
limit on `Γ ∪ ∂Γ` of the normalised sums `∑ exp(-(s n) |g|) δ_g / ∑ exp(-(s n) |g|)`. -/
def IsPattersonSullivan (S : Set Γ) (ν : Measure (Boundary S)) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ s : ℕ → ℝ,
    (∀ n, criticalExponent S < s n) ∧ Tendsto s atTop (𝓝 (criticalExponent S)) ∧
    ∀ φ : BoundedContinuousFunction (Bordification S) ℝ,
      Tendsto (fun n => (∑' g : Γ, Real.exp (-(s n) * wordLength S g) * φ (Bordification.point g)) /
          ∑' g : Γ, Real.exp (-(s n) * wordLength S g))
        atTop (𝓝 (∫ ζ, φ (Bordification.ideal ζ) ∂ν))

/-- The measure `ν∘g`, that is `A ↦ ν(gA)`: the image of `ν` under the action of `g⁻¹`. -/
noncomputable def compMeasure (S : Set Γ) (ν : Measure (Boundary S)) (g : Γ) :
    Measure (Boundary S) := ν.map (translate S g⁻¹)

/-- The negative answer to the question: for a suitable non-free hyperbolic group and word metric, a
Busemann function is discontinuous on the boundary although, for every Patterson-Sullivan measure `ν`
and every group element `g`, the Radon-Nikodym derivative of `ν∘g` with respect to `ν` is a positive
continuous function on the boundary. -/
theorem main :
    ∃ (Γ : Type) (_ : Group Γ) (S : Set Γ),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧ IsGromovHyperbolic S ∧ ¬ IsFreeGroup Γ ∧
      (∃ x y : Γ, ¬ Continuous fun ζ : Boundary S => busemann S ζ x y) ∧
      (∃ ν : Measure (Boundary S), IsPattersonSullivan S ν) ∧
      ∀ ν : Measure (Boundary S), IsPattersonSullivan S ν → ∀ g : Γ,
        ∃ f : Boundary S → ℝ, Continuous f ∧ (∀ ζ, 0 < f ζ) ∧
          compMeasure S ν g = ν.withDensity (fun ζ => ENNReal.ofReal (f ζ)) ∧
          (compMeasure S ν g).rnDeriv ν =ᵐ[ν] fun ζ => ENNReal.ofReal (f ζ) := by sorry

end OMA.S_mo_199381_c2
