-- corrects: mo-110147
import Mathlib

/-!
In the unit coordinate triangle, a cut with intercepts a,b removes area ab/2.
In local coordinates at each vertex its equation is x + 2a²y = a.
The envelope solves this equation and its parameter derivative simultaneously.
The three arcs use cyclic barycentric coordinates. The first two run backwards.
The signed area integral is normalized by the triangle area 1/2.
Inspired by Carlo Beenakker's answer at https://mathoverflow.net/questions/110147.
-/
namespace OMA.S_mo_110147_c2

noncomputable def cut (x y a : ℝ) := x + 2*a^2*y - a

noncomputable def arc (u : ℝ) : ℝ × ℝ := (u, 1/(8*u))

noncomputable def p (t : ℝ) := arc ((1+t^2)/4)
noncomputable def q (t : ℝ) : ℝ × ℝ :=
  let z := arc ((1+t)/4)
  (1-z.1-z.2,z.1)
noncomputable def r (t : ℝ) : ℝ × ℝ :=
  let z := arc ((1+t)/4)
  (z.1,1-z.1-z.2)

noncomputable def sweep (c : ℝ → ℝ × ℝ) (t : ℝ) :=
  (c t).1 * deriv (fun s => (c s).2) t - (c t).2 * deriv (fun s => (c s).1) t

noncomputable def density (t : ℝ) := -sweep p t - sweep q t + sweep r t

noncomputable def layer (n : ℕ) (t : ℝ) := t^(4*n+2)*(1-t)^2/2

noncomputable def term (n : ℕ) : ℝ := 1/((4*(n:ℝ)+3)*(4*n+4)*(4*n+5))

theorem main :
    (∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      (a*b/2 = 1/4 ↔ a ∈ Set.Icc (1/2 : ℝ) 1 ∧ b = 1/(2*a))) ∧
    (∀ a ∈ Set.Icc (1/2 : ℝ) 1, ∀ x y : ℝ,
      cut x y a = 0 ∧ deriv (cut x y) a = 0 ↔ (x,y) = arc (a/2)) ∧
    (p 0 = q 1 ∧ q 0 = r 0 ∧ r 1 = p 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n => layer n t) (density t)) ∧
    (∀ n, (∫ t in (0 : ℝ)..1, layer n t) = term n) ∧
    HasSum term (∫ t in (0 : ℝ)..1, density t) := by sorry

end OMA.S_mo_110147_c2
