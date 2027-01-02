-- corrects: mo-145702
import Mathlib

/-!
# Approximating solutions of non-linear differential equations

https://mathoverflow.net/questions/145702

Indices in Fin n stand for 1 through n. The source supplies no initial
conditions or parameter ranges besides a < 0. We give a residual estimate
on bounded intervals for arbitrary parameters. For the global construction
we take nonnegative initial y,z, positive removal rate and mixing in [0,1].
Initial x is arbitrary. The iteration approximates the increments of x
in the time coordinate r = exp (β t) - 1. A second, purely algebraic
iteration gives the terminal increments. Two experiments with fixed data
within each experiment show that neither direction of change is universal.
-/

namespace OMA.S_mo_145702_c2
noncomputable section
open Filter Set Real
open scoped Topology NNReal

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev State (n : ℕ) := Vec n × Vec n × Vec n
variable {n : ℕ}

def mix (a α : ℝ) (v : Vec n) : Vec n := fun k =>
  (1 - α) * (∑ s, ((s.val : ℝ) + 1) ^ a * v s) + α * v k

def field (a α β : ℝ) (p : State n) : State n :=
  (fun k => -p.1 k * mix a α p.2.1 k,
   fun k => p.1 k * mix a α p.2.1 k - β * p.2.1 k,
   fun k => β * p.2.1 k)

def susceptible (a α β : ℝ) (y u : Vec n) : Vec n :=
  fun k => y k * exp (-(mix a α u k) / β)

def sizeMap (a α β : ℝ) (y z u : Vec n) : Vec n :=
  z + y - susceptible a α β y u

def recover (a α β : ℝ) (y z x u : Vec n) : State n :=
  (susceptible a α β y u, sizeMap a α β y z u - u, x + u)

def step (F : Vec n → Vec n) (v : ℝ → Vec n) (r : ℝ) : Vec n :=
  fun k => (∫ s in (0 : ℝ)..max r 0, F (v s) k) / (1 + max r 0)

def approx (a α β : ℝ) (y z x : Vec n) (m : ℕ) (t : ℝ) : State n :=
  recover a α β y z x ((step (sizeMap a α β y z))^[m] 0 (exp (β * t) - 1))

def terminal (a α β : ℝ) (y z : Vec n) : Vec n :=
  fun k => ⨆ m : ℕ, (sizeMap a α β y z)^[m] 0 k

def total (a α β : ℝ) (y z x : Vec n) : ℝ :=
  ∑ k, (x k + terminal a α β y z k)

theorem main :
    (∀ (n : ℕ) (a α β R : ℝ), a < 0 → ∃ K : ℝ≥0,
      ∀ (T ε : ℝ) (p q d : ℝ → State n), p 0 = q 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt p (field a α β (p t)) t ∧
        HasDerivAt q (d t) t ∧ ‖p t‖ ≤ R ∧ ‖q t‖ ≤ R ∧
        dist (d t) (field a α β (q t)) ≤ ε) →
      ∀ t ∈ Icc 0 T, dist (p t) (q t) ≤ gronwallBound 0 K ε t) ∧
    (∀ (n : ℕ) (a α β : ℝ) (y z x : Vec n), a < 0 → α ∈ Icc 0 1 → 0 < β →
      0 ≤ y → 0 ≤ z →
      ∃ p : ℝ → State n, p 0 = (y,z,x) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt p (field a α β (p t)) t ∧
          Tendsto (fun m => approx a α β y z x m t) atTop (𝓝 (p t))) ∧
        Tendsto (fun m : ℕ => (sizeMap a α β y z)^[m] 0) atTop
          (𝓝 (terminal a α β y z)) ∧
        Tendsto p atTop (𝓝 (susceptible a α β y (terminal a α β y z),
          0, x + terminal a α β y z)) ∧
        Tendsto (fun t => ∑ k, (p t).2.2 k) atTop (𝓝 (total a α β y z x))) ∧
    (total (-2) 0 1 ![0,1] ![0,1] 0 < total (-2) 1 1 ![0,1] ![0,1] 0) ∧
    (total (-2) 1 1 ![0,1] ![1,0] 0 < total (-2) 0 1 ![0,1] ![1,0] 0) := by sorry

end
end OMA.S_mo_145702_c2
