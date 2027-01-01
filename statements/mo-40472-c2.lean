-- corrects: mo-40472
import Mathlib

/-!
# The orthogonal of a matrix commutator
https://mathoverflow.net/questions/40472

Words use false for x and true for y. Finitely supported coefficients model
the free associative algebra, with multiplication of basis words by concatenation.
The first answer identifies E with the circulation space on necklaces, with
one edge yxw → xyw per word w. The second gives a dual test on A,B alone.
-/

namespace OMA.S_mo_40472_c2
noncomputable section

abbrev Word := List Bool
def Necklace := Quot (fun a b : Word => ∃ u v : Word, a = u ++ v ∧ b = v ++ u)
def neck (w : Word) : Necklace := Quot.mk _ w

variable (K : Type) [Field K]
abbrev Poly := Word →₀ K
def mon (w : Word) : Poly K := Finsupp.single w 1

def commSpace : Submodule K (Poly K) :=
  Submodule.span K {p | ∃ u v : Word, p = mon K (u ++ v) - mon K (v ++ u)}

/-- Left multiplication by xy - yx. -/
def bracket : Poly K →ₗ[K] Poly K :=
  Finsupp.linearCombination K fun w =>
    mon K (false :: true :: w) - mon K (true :: false :: w)

def E : Submodule K (Poly K) := (commSpace K).comap (bracket K)

/-- Net incoming coefficient at each cyclic word. -/
def balance : Poly K →ₗ[K] (Necklace →₀ K) :=
  Finsupp.linearCombination K fun w =>
    Finsupp.single (neck (false :: true :: w)) 1 -
    Finsupp.single (neck (true :: false :: w)) 1

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) K
variable {K} {n : ℕ}
def wordVal (A B : Mat K n) (w : Word) : Mat K n :=
  (w.map (fun b => if b then B else A)).prod

def evaluate (A B : Mat K n) : Poly K →ₗ[K] Mat K n :=
  Finsupp.linearCombination K (wordVal A B)

/-- Every linear functional whose word values are potential differences
on necklaces must be a scalar multiple of the commutator trace. -/
def potentialTest (A B : Mat K n) : Prop :=
  ∀ L : Mat K n →ₗ[K] K, (∃ f : Necklace → K, ∀ w : Word,
    L (wordVal A B w) = f (neck (false :: true :: w)) - f (neck (true :: false :: w))) →
    ∃ c : K, ∀ M, L M = c * Matrix.trace ((A * B - B * A) * M)

theorem main : ∀ (k : Type) [Field k],
    E k = LinearMap.ker (balance k) ∧
    ∀ (d : ℕ) (A B : Mat k d),
      ((∀ N : Mat k d, (∃ t ∈ E k, (evaluate A B t).transpose = N) ↔
        Matrix.trace (N.transpose * (A * B - B * A)) = 0) ↔ potentialTest A B) := by sorry

end
end OMA.S_mo_40472_c2
