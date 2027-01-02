-- corrects: mse-122690
import Mathlib

/-!
Source https://math.stackexchange.com/questions/122690

Clocked nondeterministic multi-stack machines. Each of finitely many stacks
starts with a copy of the input. A step sees only the tops, finite control
and a finite nondeterministic choice. Each stack can pop, push one bit or
stay. Two stacks suffice to simulate a tape (finite symbols use fixed
blocks of bits), and a multitape TM can maintain one stack per tape.
Input duplication costs linear time for a fixed machine.

At clock n every path takes exactly n steps and the final control gives
its answer. The language must be correct at every clock from a polynomial
bound onward. In particular one can use the polynomial itself as clock.
Conversely a time-bounded NTM can freeze its halting states forever.
-/

namespace OMA.S_mse_122690_c2

abbrev Bits := List Bool

inductive Action where
  | stay
  | pop
  | push (b : Bool)

def Action.exec : Action → Bits → Bits
  | .stay, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

structure Machine where
  Q : Type
  I : Type
  D : Type
  fq : Finite Q
  fi : Finite I
  fd : Finite D
  defaultChoice : D
  start : Q
  next : Q → (I → Option Bool) → D → Q × (I → Action)
  accept : Q → Bool

def Machine.run (m : Machine) (x : Bits) (d : ℕ → m.D) :
    ℕ → m.Q × (m.I → Bits)
  | 0 => (m.start, fun _ => x)
  | n + 1 =>
    let c := m.run x d n
    let t := m.next c.1 (fun i => (c.2 i).head?) (d n)
    (t.1, fun i => (t.2 i).exec (c.2 i))

def NP (L : Bits → Prop) : Prop :=
  ∃ (m : Machine) (p : Polynomial ℕ), ∀ (x : Bits) (n : ℕ), p.eval x.length ≤ n →
    (L x ↔ ∃ d : ℕ → m.D, m.accept (m.run x d n).1 = true)

def coNP (L : Bits → Prop) : Prop := NP (fun x => ¬ L x)

theorem main : ∀ L M : Bits → Prop, NP L ∧ coNP L → NP M ∧ coNP M →
    let S := fun x => (L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x)
    NP S ∧ coNP S := by sorry

end OMA.S_mse_122690_c2
