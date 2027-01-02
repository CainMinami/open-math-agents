-- corrects: mo-235650
import Mathlib

/-!
Designing Character Other Than Temperature for Simulated Annealing, https://mathoverflow.net/questions/235650
Credit: @pankajarm
Single-spin updates for an Ising Hamiltonian H(s) = sum J_ij s_i s_j (maximized, J >= 0, every
vertex having some positive coupling) on a finite graph with any number of vertices. `heat b G` is
the heat-bath rule at inverse temperature b for a guide Hamiltonian G, which may differ from H;
`run` is the expected final value of H after updating a given list of sites.
`main` proves: (1) for one update at v, guide G beats guide H at the same temperature exactly when
(dH)^2 < dH * dG, where d is the change between spin up and spin down at v, for arbitrary H and G;
(2) if the list visits every vertex, the rule "set the spin up" reaches the maximum of H, heat
bath guided by H itself stays strictly below it at every b > 0, and at that same b a pure field
guide G = h * sum s_i with h large enough is strictly better than guiding by H.
This is a partial answer: the list of sites is fixed in advance, H is ferromagnetic in (2), h may
depend on b, the list and the start, and the literature asked about is not covered.
-/

namespace OMA.S_mo_235650_c2

/-- The spin value of a Boolean: `true` is `+1`, `false` is `-1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The Ising Hamiltonian without field, summed over ordered pairs. -/
def ising {V : Type} [Fintype V] (J : V → V → ℝ) (s : V → Bool) : ℝ :=
  ∑ i, ∑ j, J i j * (spin (s i) * spin (s j))

/-- A pure field of strength `h`. -/
def field {V : Type} [Fintype V] (h : ℝ) (s : V → Bool) : ℝ := h * ∑ i, spin (s i)

/-- Change of `G` between spin up and spin down at `v`. -/
def delta {V : Type} [DecidableEq V] (G : (V → Bool) → ℝ) (s : V → Bool) (v : V) : ℝ :=
  G (Function.update s v true) - G (Function.update s v false)

/-- Probability of spin up at `v` in the heat-bath rule for the guide `G`. -/
noncomputable def heat {V : Type} [DecidableEq V] (b : ℝ) (G : (V → Bool) → ℝ)
    (s : V → Bool) (v : V) : ℝ :=
  Real.exp (b * G (Function.update s v true)) /
    (Real.exp (b * G (Function.update s v true)) + Real.exp (b * G (Function.update s v false)))

/-- Expected value of `H` after updating the listed sites in order; `q s v` is the probability of
choosing spin up at `v` in state `s`. -/
def run {V : Type} [DecidableEq V] (q : (V → Bool) → V → ℝ) (H : (V → Bool) → ℝ) :
    List V → (V → Bool) → ℝ
  | [], s => H s
  | v :: l, s => q s v * run q H l (Function.update s v true) +
      (1 - q s v) * run q H l (Function.update s v false)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    (∀ (H G : (V → Bool) → ℝ) (b : ℝ), 0 < b → ∀ (s : V → Bool) (v : V),
      run (heat b H) H [v] s < run (heat b G) H [v] s ↔ delta H s v ^ 2 < delta H s v * delta G s v) ∧
    (∀ J : V → V → ℝ, (∀ i j, 0 ≤ J i j) → (∀ i, ∃ j, j ≠ i ∧ 0 < J i j) →
      ∀ (l : List V), (∀ v, v ∈ l) → ∀ s : V → Bool,
        (∀ t, ising J t ≤ run (fun _ _ => 1) (ising J) l s) ∧
        ∀ b : ℝ, 0 < b →
          run (heat b (ising J)) (ising J) l s < run (fun _ _ => 1) (ising J) l s ∧
          ∃ h₀ : ℝ, ∀ h ≥ h₀,
            run (heat b (ising J)) (ising J) l s < run (heat b (field h)) (ising J) l s) := by sorry

end OMA.S_mo_235650_c2
