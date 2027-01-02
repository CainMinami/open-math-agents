import OMAStatements.S_oeis_a200324_c2

open OMA.S_oeis_a200324_c2 Finset Filter

namespace OMA.R_oeis_a200324_c2_R1

/-- More than m empty windows are necessary to miss every prime in the
next 2m integers.  The extra strip on the right handles the boundary. -/
def H1 : Prop :=
  ∀ m p : ℕ, (5*m)^2 ≤ p → p < (5*(m+1))^2 →
    ((Icc ((5*m)^2) ((5*(m+1))^2+m)).filter
      (fun t => ∀ k ∈ Ioc t (t+m), ¬ Nat.Prime k)).card ≤ m →
    ∃ q : ℕ, p < q ∧ q ≤ p+2*m ∧ Nat.Prime q

/-- Translate a single prime witness into a bound on the floored increment. -/
def H2 : Prop :=
  ∀ n m q : ℕ, (5*m)^2 ≤ prime n → prime n < q → q ≤ prime n+2*m →
    Nat.Prime q → a n ≤ 1

/-- Locate all sufficiently large indexed primes in the quadratic blocks. -/
def H3 : Prop :=
  ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m ≥ M,
    (5*m)^2 ≤ prime n ∧ prime n < (5*(m+1))^2

/-- A short interval estimate in terms of the total number of empty
windows per block. No enumeration of consecutive primes is needed. -/
def H4 : Prop :=
  Andrica → ∀ᶠ m : ℕ in atTop,
    ((Icc ((5*m)^2) ((5*(m+1))^2+m)).filter
      (fun t => ∀ k ∈ Ioc t (t+m), ¬ Nat.Prime k)).card ≤ m

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a200324_c2.main := by
  intro hit bound block density h
  obtain ⟨M, hm⟩ := eventually_atTop.mp (density h)
  filter_upwards [block M] with n hn
  obtain ⟨m,hM,hl,hr⟩ := hn
  obtain ⟨q,hq,hu,hp⟩ := hit m (prime n) hl hr (hm m hM)
  exact bound n m q hl hq hu hp

end OMA.R_oeis_a200324_c2_R1

