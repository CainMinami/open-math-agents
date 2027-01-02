-- corrects: mo-368450
import Mathlib

namespace OMA.S_mo_368450_c2

open Finset Polynomial

/-!
A constructive connection for the configuration model. A uniform ticket in
Fin q returns degree d j, allowing any finite rational law by repetition.
Counts below are unnormalised probabilities. Draw independent tickets for
the labelled vertices and retry the whole vector until its sum is 2m.
The coefficient with one vertex removed also gives the branch weights for
sampling the first ticket directly conditional on acceptance.
-/

noncomputable def tickets {q : ℕ} (d : Fin q → ℕ) : ℕ[X] := ∑ j, X ^ d j

def total {q n : ℕ} (d : Fin q → ℕ) (w : Fin n → Fin q) : ℕ :=
  ∑ i, d (w i)

/-- A uniform bijection shuffles distinguishable stubs into pairs.
The two ends of edge e are (e,false) and (e,true), allowing loops and
parallel edges. Each pairing has the same number of orders and orientations. -/
abbrev Wiring {n : ℕ} (m : ℕ) (a : Fin n → ℕ) :=
  (Fin m × Bool) ≃ (Σ i, Fin (a i))

def endpoint {n m : ℕ} {a : Fin n → ℕ} (s : Wiring m a) (b : Fin m × Bool) :=
  (s b).1

def degree {n m : ℕ} (g : Fin m × Bool → Fin n) (i : Fin n) :=
  #{b | g b = i}

/-- Exact rejection cost, conditional ticket counts and the graph law.
For the last identity, when m is positive, dividing by 2m gives the PGF of the number of
other incidences at the end of a uniform oriented edge. -/
theorem main :
    ∀ (q n m : ℕ) (d : Fin q → ℕ),
    0 < ((tickets d) ^ (n + 1)).coeff (2 * m) →
    let good := fun w : Fin (n + 1) → Fin q => total d w = 2 * m
    let Z := ((tickets d) ^ (n + 1)).coeff (2 * m)
    (#{w | good w} = Z) ∧
    (∀ r : ℕ, #{u : Fin r → Fin (n + 1) → Fin q | ∀ i, ¬ good (u i)} =
      (q ^ (n + 1) - Z) ^ r) ∧
    (∀ j : Fin q, #{w | good w ∧ w 0 = j} =
      if d j ≤ 2 * m then ((tickets d) ^ n).coeff (2 * m - d j) else 0) ∧
    (∃ w, good w) ∧
    (∀ w, good w →
      Fintype.card (Wiring m (d ∘ w)) = (2 * m).factorial ∧
      ∀ s : Wiring m (d ∘ w),
        degree (endpoint s) = d ∘ w ∧
        (∑ b, (X : ℕ[X]) ^ (degree (endpoint s) (endpoint s b) - 1)) =
          derivative (∑ i, (X : ℕ[X]) ^ d (w i))) := by sorry

end OMA.S_mo_368450_c2
