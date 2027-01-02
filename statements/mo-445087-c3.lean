-- corrects: mo-445087-c2
import Mathlib

namespace OMA.S_mo_445087_c3

open Manifold Bundle
open scoped ContDiff unitInterval

noncomputable section

/-!
MO 445087 (https://mathoverflow.net/questions/445087); D. Johnson, JLMS 1980, Thm 1A move (c), Figs 3-4.
Extends `mo-445087-c2` with explicit geometric cubical 2-chains (`Valid2`), Case 2 overlap + 6-arc
cut-and-reglue breaking off small circle `C` + single-fiber shrinkage to `z` (local, merge, split),
and Case 1 two-stage parallel overlap (no circle, local half-fibers, global 1-to-1 and 2-to-1 merge).
-/

section Cubical
variable {X : Type}
abbrev Chains (X : Type) := (I → X) →₀ ZMod 2
def gen (a : I → X) : Chains X := Finsupp.single a 1
def sqBdry (H : I × I → X) : Chains X :=
  (gen (fun t => H (0, t)) + gen (fun t => H (1, t))) +
  (gen (fun s => H (s, 0)) + gen (fun s => H (s, 1)))
def bdry2 (sq : List (I × I → X)) (deg : List X) : Chains X :=
  (sq.map sqBdry).sum + (deg.map (fun p => gen (fun _ : I => p))).sum
def Valid2 [TopologicalSpace X] (sq : List (I × I → X)) (deg : List X) (c : Chains X) : Prop :=
  (∀ H ∈ sq, Continuous H) ∧ bdry2 sq deg = c
def boundaries (X : Type) [TopologicalSpace X] : Submodule (ZMod 2) (Chains X) :=
  Submodule.span (ZMod 2) (Set.range (fun p : X => gen (fun _ => p)) ∪
    {c | ∃ H : I × I → X, Continuous H ∧
      c = (gen (fun t => H (0, t)) + gen (fun t => H (1, t))) -
          (gen (fun s => H (s, 0)) + gen (fun s => H (s, 1)))})
abbrev ModB (X : Type) [TopologicalSpace X] := Chains X ⧸ boundaries X
def edge [TopologicalSpace X] (a : I → X) : ModB X := Submodule.Quotient.mk (gen a)
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
def sp (a b t : I) : I :=
  ⟨(1 - (t : ℝ)) * a + t * b,
    ⟨by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2], by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2]⟩⟩
def subP (c : I → X) (a b : I) : I → X := fun t => c (sp a b t)
def divSq (c : I → X) (a m b : I) (p : I × I) : X := c (sp (sp a m p.1) b p.2)
def revP (c : I → X) : I → X := fun t => c ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
def revSq (c : I → X) (p : I × I) : X :=
  c ⟨max ((p.2 : ℝ) - p.1) 0, ⟨le_max_right _ _, max_le (by linarith [p.1.2.1, p.2.2.2]) zero_le_one⟩⟩
def Cut2 (u v x y C : I → X) (t₁ t₂ : I) : Prop :=
  subP x 0 half = subP u 0 t₁ ∧ subP x half 1 = subP v t₂ 1 ∧
  subP y 0 half = subP v 0 t₁ ∧ subP y half 1 = subP u t₂ 1 ∧
  subP C 0 half = subP u t₁ t₂ ∧ subP C half 1 = subP v t₁ t₂
def r2Sq (u v x y C : I → X) (t₁ t₂ : I) : List (I × I → X) :=
  [divSq u 0 t₁ 1, divSq u t₁ t₂ 1, divSq v 0 t₁ 1, divSq v t₁ t₂ 1,
   divSq x 0 half 1, divSq y 0 half 1, divSq C 0 half 1]
def Cut1 (a b c d : I → X) : Prop :=
  subP c 0 half = subP a 0 half ∧ subP c half 1 = subP b half 1 ∧
  subP d 0 half = subP b 0 half ∧ subP d half 1 = subP a half 1
def r1Sq (a b c d : I → X) : List (I × I → X) :=
  [divSq a 0 half 1, divSq b 0 half 1, divSq c 0 half 1, divSq d 0 half 1]
def HomRel [TopologicalSpace X] (a b : I → X) (H : I × I → X) : Prop :=
  Continuous H ∧ (∀ t : I, H (0, t) = a t) ∧ (∀ t : I, H (1, t) = b t) ∧
  (∀ s : I, H (s, 0) = a 0) ∧ (∀ s : I, H (s, 1) = a 1)
end Cubical

abbrev Plane := ℝ × ℝ
def rot2D (θ : ℝ) (v : Plane) : Plane :=
  (v.1 * Real.cos θ - v.2 * Real.sin θ, v.1 * Real.sin θ + v.2 * Real.cos θ)
def segVec (u v : Plane) (t : I) : Plane := (1 - (t : ℝ)) • u + (t : ℝ) • v

structure Bridge (p : Plane) (dx dy : ℝ) where
  γ : ℝ → Plane
  smooth : ContDiff ℝ ∞ γ
  simple : Set.InjOn γ I
  regular : ∀ t : I, deriv γ t ≠ 0
  start : γ 0 = p
  finish : γ 1 = p + (0, dy)
  initial : deriv γ 0 = (dx, 0)
  terminal : deriv γ 1 = (-dx, 0)
  strip : ∀ t : I, 0 ≤ dy * ((γ t).2 - p.2) ∧ 0 ≤ dy * (p.2 + dy - (γ t).2)

def RegHom (F : ℝ → ℝ → Plane) (p₀ p₁ v₀ v₁ : Plane) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (I ×ˢ I) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (I ×ˢ I) ∧ (∀ s t : I, deriv (F s) t ≠ 0) ∧
  ∀ s : I, F s 0 = p₀ ∧ F s 1 = p₁ ∧ (∃ r : ℝ, 0 < r ∧ deriv (F s) 0 = r • v₀) ∧ (∃ r : ℝ, 0 < r ∧ deriv (F s) 1 = r • v₁)

def SmallCirc (C : ℝ → Plane) : Prop :=
  ContDiff ℝ ∞ C ∧ Set.InjOn C (Set.Ico 0 1) ∧ C 1 = C 0 ∧ deriv C 1 = deriv C 0 ∧
  ∀ t : I, deriv C t ≠ 0 ∧ 0 < (C t).1 ∧ (C t).1 < 1 ∧ 0 < (C t).2 ∧ (C t).2 < 1

def Arc (γ : ℝ → Plane) (p₀ p₁ : Plane) : Prop :=
  ContDiff ℝ 1 γ ∧ Set.InjOn γ I ∧ (∀ t : I, deriv γ t ≠ 0) ∧ γ 0 = p₀ ∧ γ 1 = p₁

section Lifts
variable {X : Type} [TopologicalSpace X] (L : Plane → Plane → X)
def cLift (γ : ℝ → Plane) : I → X := fun t => L (γ t) (deriv γ t)
def oldP (p : Plane) (d : ℝ) : I → X := fun t => L (p + ((t : ℝ) * d, 0)) (d, 0)
def old (p : Plane) (d : ℝ) : ModB X := edge (oldP L p d)
def lifted {p : Plane} {dx dy : ℝ} (a : Bridge p dx dy) : ModB X := edge (cLift L a.γ)
def hfCh (p : Plane) (d : ℝ) : Chains X :=
  gen (fun t => L p (segVec (d, 0) (0, d) t)) + gen (fun t => L p (segVec (0, d) (-d, 0) t))
def zCh : Chains X := hfCh L 0 1 + hfCh L 0 (-1)
def fiberZ : ModB X := Submodule.Quotient.mk (zCh L)
def liftH (F : ℝ → ℝ → Plane) (p : I × I) : X := L (F p.1 p.2) (deriv (F p.1) p.2)
def radSq (C : ℝ → Plane) (p : I × I) : X := L ((1 - (p.1 : ℝ)) • C p.2) (deriv C p.2)
def htSq (d : ℝ) (γ : ℝ → Plane) (p : I × I) : X :=
  L (γ (1 - p.2)) (rot2D (d * Real.pi * p.1) (-deriv γ (1 - p.2)))
end Lifts

section Surface
variable (M : Type) [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]

abbrev UM := {v : TangentBundle 𝓘(ℝ, Plane) M // ‖v.2‖ = 1}
def negUM (v : UM M) : UM M := ⟨⟨v.1.1, -v.1.2⟩, by simpa [norm_neg] using v.2⟩

structure BandChart where
  φ : Plane → M
  smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ
  embedding : Topology.IsOpenEmbedding φ
  regular : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ p)
  push : Plane → Plane → UM M
  continuous : ContinuousOn (fun z : Plane × Plane => push z.1 z.2) {z | z.2 ≠ 0}
  forward : ∀ p v, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ (push p v).val = ⟨φ p, r • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ p v⟩

structure OrientRot where
  rot : ℝ → UM M → UM M
  continuous : Continuous (Function.uncurry rot)
  rot_zero : ∀ v, rot 0 v = v
  rot_pi : ∀ v, rot Real.pi v = negUM M v

variable {M}
def revLift (e : I → UM M) : I → UM M := fun t => negUM M (revP e t)
def rotSq (rot : ℝ → UM M → UM M) (e : I → UM M) (p : I × I) : UM M := rot (Real.pi * p.1) (e p.2)
def rev2Sq (R : OrientRot M) (a b : I → UM M) : List (I × I → UM M) :=
  [rotSq R.rot a, rotSq R.rot b, revSq (negUM M ∘ a), revSq (negUM M ∘ b)]
def InFiber (p : M) (sq : List (I × I → UM M)) (deg : List (UM M)) : Prop :=
  (∀ H ∈ sq, Continuous H ∧ ∀ z, (H z).1.1 = p) ∧ (∀ q ∈ deg, q.1.1 = p)

def Case2Spec (B : BandChart M) : Prop :=
  let L := B.push
  let c := cLift L
  let u := gen (oldP L (0, 0) 1)
  let v := gen (oldP L (1, 1) (-1))
  let vp := gen (oldP L (0, 1) 1)
  let z := zCh L
  let k (a b d : ℝ) := L (a, b) (d, 0)
  ∃ (U V : ℝ → ℝ → Plane) (x_c y_c C : ℝ → Plane) (t₁ t₂ : I)
    (fSq : List (I × I → UM M)) (fDeg : List (UM M)),
  let uL := c (U 1)
  let vL := c (V 1)
  let xL := c x_c
  let yL := c y_c
  let CL := c C
  RegHom U (0, 0) (1, 0) (1, 0) (1, 0) ∧ RegHom V (1, 1) (0, 1) (-1, 0) (-1, 0) ∧
  (∀ t : ℝ, U 0 t = (t, 0) ∧ V 0 t = (1 - t, 1)) ∧
  0 < (t₁ : ℝ) ∧ (t₁ : ℝ) < (t₂ : ℝ) ∧ (t₂ : ℝ) < 1 ∧ U 1 t₁ ≠ U 1 t₂ ∧ uL t₁ = vL t₂ ∧ uL t₂ = vL t₁ ∧
  SmallCirc C ∧ Arc x_c (0, 0) (0, 1) ∧ Arc y_c (1, 1) (1, 0) ∧ Disjoint (x_c '' I) (y_c '' I) ∧
  Cut2 uL vL xL yL CL t₁ t₂ ∧
  Valid2 (r2Sq uL vL xL yL CL t₁ t₂) [xL 1, yL 1, CL 1] (gen uL + gen vL + gen xL + gen yL + gen CL) ∧
  Valid2 [radSq L C] [] (gen CL + gen (fun t => L 0 (deriv C t))) ∧
  InFiber (B.φ 0) fSq fDeg ∧ bdry2 fSq fDeg = gen (fun t => L 0 (deriv C t)) + z ∧
  ∀ (x : Bridge (0, 0) 1 1) (y : Bridge (1, 1) (-1) (-1)), Disjoint (x.γ '' I) (y.γ '' I) →
  ∃ Hx Hy, HomRel xL (c x.γ) Hx ∧ HomRel yL (c y.γ) Hy ∧
  let sq := [liftH L U, liftH L V] ++ r2Sq uL vL xL yL CL t₁ t₂ ++ [radSq L C] ++ fSq ++ [Hx, Hy]
  let deg := [xL 1, yL 1, CL 1] ++ fDeg
  let lx := gen (c x.γ)
  let ly := gen (c y.γ)
  Valid2 sq deg (u + v + lx + ly + z) ∧
  old L (0, 0) 1 + old L (1, 1) (-1) = lifted L x + lifted L y + fiberZ L ∧
  (∀ e₁ e₂, e₁ 0 = k 1 0 1 → e₁ 1 = k 0 0 1 → e₂ 0 = k 0 1 (-1) → e₂ 1 = k 1 1 (-1) →
    bdry2 sq deg = (u + gen e₁) + (v + gen e₂) + (lx + gen e₂ + ly + gen e₁) + z) ∧
  (∀ e₁ e₂, e₁ 0 = k 1 0 1 → e₁ 1 = k 1 1 (-1) → e₂ 0 = k 0 1 (-1) → e₂ 1 = k 0 0 1 →
    bdry2 sq deg = (u + gen e₁ + v + gen e₂) + (lx + gen e₂) + (ly + gen e₁) + z) ∧
  (∀ (R : OrientRot M) e₁ e₂, Continuous e₂ →
    e₁ 0 = k 1 0 1 → e₁ 1 = k 0 0 1 → e₂ 0 = k 1 1 1 → e₂ 1 = k 0 1 1 →
    Valid2 (rev2Sq R (oldP L (0, 1) 1) e₂ ++ sq) deg
      ((u + gen e₁) + (vp + gen e₂) + (lx + gen (revLift e₂) + ly + gen e₁) + z))

def Case1Spec (B : BandChart M) : Prop :=
  let L := B.push
  let c := cLift L
  let u := gen (oldP L (0, 0) 1)
  let vp := gen (oldP L (0, 1) 1)
  let k (a b d : ℝ) := L (a, b) (d, 0)
  ∃ (U₁ V₁ D₁ D₂ : ℝ → ℝ → Plane) (x_p y_p : ℝ → Plane),
  let u1 := c (U₁ 1)
  let v1 := c (V₁ 1)
  let d1 := revLift (c (D₁ 0))
  let d2 := c (D₂ 0)
  let D1 := c (D₁ 1)
  let D2 := c (D₂ 1)
  let xp := c x_p
  let yp := c y_p
  RegHom U₁ (0, 0) (1, 0) (1, 0) (1, 0) ∧ RegHom V₁ (0, 1) (1, 1) (1, 0) (1, 0) ∧
  (∀ t : ℝ, U₁ 0 t = (t, 0) ∧ V₁ 0 t = (t, 1)) ∧ U₁ 1 (1 / 2) = V₁ 1 (1 / 2) ∧ u1 half = v1 half ∧
  Cut1 u1 v1 d1 d2 ∧ Valid2 (r1Sq u1 v1 d1 d2) [] (gen u1 + gen v1 + gen d1 + gen d2) ∧
  RegHom D₁ (1, 1) (0, 0) (-1, 0) (-1, 0) ∧ RegHom D₂ (0, 1) (1, 0) (1, 0) (1, 0) ∧
  D₁ 1 (1 / 2) = D₂ 1 (1 / 2) ∧ D1 half = D2 half ∧ Arc x_p (0, 1) (0, 0) ∧ Arc y_p (1, 1) (1, 0) ∧
  Cut1 D1 D2 yp xp ∧ Valid2 (r1Sq D1 D2 yp xp) [] (gen D1 + gen D2 + gen yp + gen xp) ∧
  ∀ (x : Bridge (0, 1) 1 (-1)) (y : Bridge (1, 1) (-1) (-1)), Disjoint (x.γ '' I) (y.γ '' I) →
  ∃ Hx Hy, HomRel xp (c x.γ) Hx ∧ HomRel yp (c y.γ) Hy ∧
  let baseSq := [liftH L U₁, liftH L V₁] ++ r1Sq u1 v1 d1 d2 ++
    [liftH L D₁, liftH L D₂] ++ r1Sq D1 D2 yp xp ++ [Hx, Hy]
  let baseDeg := [k 0 0 1, k 1 0 1, k 0 1 1, k 1 1 1]
  let lx := gen (c x.γ)
  let ly := gen (c y.γ)
  (∀ d : ℝ, d = 1 ∨ d = -1 →
    ∃ hf0Sq hf1Sq hf0Deg hf1Deg,
    InFiber (B.φ (0, 0)) hf0Sq hf0Deg ∧ InFiber (B.φ (1, 1)) hf1Sq hf1Deg ∧
    Valid2 (baseSq ++ [htSq L d (D₁ 0), revSq (revP (c (D₁ 0)))] ++ hf0Sq ++ hf1Sq)
      (baseDeg ++ hf0Deg ++ hf1Deg) (u + vp + hfCh L (0, 0) d + hfCh L (1, 1) d + lx + ly)) ∧
  (∀ (R : OrientRot M) e₁ e₂, Continuous e₂ →
    e₁ 0 = k 1 0 1 → e₁ 1 = k 0 1 1 → e₂ 0 = k 1 1 1 → e₂ 1 = k 0 0 1 →
    Valid2 (baseSq ++ rev2Sq R d1 e₂) baseDeg
      ((u + gen e₁ + vp + gen e₂) + (lx + gen e₁ + ly + gen (revLift e₂))))
end Surface

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
      [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
        (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
      (B : BandChart M),
      Case2Spec B ∧ Case1Spec B := by
  sorry

end
end OMA.S_mo_445087_c3
