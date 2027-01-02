-- corrects: oeis-a340726
import Mathlib

/-!
# Maximum power of a network of n unit resistors (OEIS A340726)

Source: OEIS A340726, "Maximum power V_s*A_s consumed by an electrical network with n unit resistors
and input voltage V_s and current A_s constrained to be exact integers which are coprime, and such
that all currents between nodes are integers." Comments: V_s is "the lowest integer voltage, which
induces integer currents everywhere in the network", and A_s is "the corresponding total current".
"Take the set SetA337517(n) of resistances, counted by A337517. For each resistance R multiply
numerator and denominator. Conjecture: a(n) is the maximum of all these products."

**What was wrong.** The earlier file listed the 20 known terms and stated a(n) = a(n). The
conjecture was not stated.

**What changed.** Networks with n unit resistors and their numbers V_s and A_s are defined, and
`main` states the conjecture.

Notes.
* The resistance of a network is V_s/A_s. In lowest terms it is (V_s/g)/(A_s/g) with g = gcd(V_s,
  A_s), so its product is (V_s/g)*(A_s/g). If g = 1 the product is V_s*A_s, one of the numbers whose
  maximum is a(n). So a(n) is at most the maximum of the products, and the conjecture is the other
  inequality: every product is at most V_s*A_s for some network with n resistors and g = 1. This is
  `main`.
* Networks with g > 1 exist: the entry names one with 21 resistors and V_s = A_s = 112.
* A network has finitely many nodes, two of them the terminals s and t, and n resistors, each
  between two nodes; several resistors may join the same two nodes. Voltages are taken relative to
  t. Through a resistor of 1 ohm the current is the difference of the voltages at its ends, and at
  every node other than s and t the currents add up to 0 (Kirchhoff).
* A337517 wants every resistor on a path from s to t. This is not asked here, and it makes no
  difference: resistors that are on no such path carry no current, and if one puts them in series
  with the rest, the product grows and V_s, A_s stay coprime when they were.
* Checked by computer: for n <= 6 these definitions give the listed values 1, 2, 6, 15, 42, 143,
  both for a(n) and for the maximum of the products.
-/

namespace OMA.S_oeis_a340726_c2

/-- The total current that leaves the node `x` when the voltages at the nodes are `u`; the
resistor `i` joins the nodes `(e i).1` and `(e i).2`. -/
def outflow {n m : ℕ} (e : Fin n → Fin m × Fin m) (u : Fin m → ℤ) (x : Fin m) : ℤ :=
  ∑ i : Fin n, ((if (e i).1 = x then u x - u (e i).2 else 0) +
    (if (e i).2 = x then u x - u (e i).1 else 0))

/-- With voltage `V` at `s` and `0` at `t`, all node voltages can be integers, and then the total
current is `A`. -/
def IntegerState {n m : ℕ} (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ) : Prop :=
  ∃ u : Fin m → ℤ, u s = (V : ℤ) ∧ u t = 0 ∧ outflow e u s = (A : ℤ) ∧
    ∀ x : Fin m, x ≠ s → x ≠ t → outflow e u x = 0

/-- `V` and `A` are the numbers `V_s` and `A_s` of the network: `V` is the least positive integer
voltage with integer currents everywhere, and `A > 0` is the total current for it. -/
def IsSpecific {n m : ℕ} (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ) : Prop :=
  0 < V ∧ 0 < A ∧ IntegerState e s t V A ∧
    ∀ V' A' : ℕ, 0 < V' → IntegerState e s t V' A' → V ≤ V'

/-- **Conjecture (A340726).** For every network with `n` unit resistors there is a network with
`n` unit resistors and coprime numbers `V'`, `A'` such that numerator times denominator of the
resistance of the first one is at most `V' * A'`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ (m : ℕ) (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ), IsSpecific e s t V A →
        ∃ (m' : ℕ) (e' : Fin n → Fin m' × Fin m') (s' t' : Fin m') (V' A' : ℕ),
          IsSpecific e' s' t' V' A' ∧ Nat.Coprime V' A' ∧
            (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ V' * A' := by
  sorry

end OMA.S_oeis_a340726_c2
