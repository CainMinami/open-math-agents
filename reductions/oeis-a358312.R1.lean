import OMAStatements.S_oeis_a358312

open OMA.S_oeis_a358312 SimpleGraph

namespace OMA.R_oeis_a358312_R1

/-- A divisor test for every possible neighbor. -/
def H1 : Prop :=
  ∀ p q : OddPrime, symmetryGraph.Adj p q ↔ Nat.dist p.val q.val ∣ p.val - 1

/-- An induced copy of a connected graph which is closed under adjacency
is an entire component. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (n : ℕ) (H : SimpleGraph (Fin n)),
    H.Connected → ∀ f : Fin n → V, Function.Injective f →
      (∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) →
      (∀ i v, G.Adj (f i) v → ∃ j, f j = v) →
      ∃ p : V, Nonempty (H ≃g (G.connectedComponentMk p).toSimpleGraph)

/-- Finite certificate on half-shifts. Testing external edges at i needs
only the two signs of the divisors of x i. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ H : SimpleGraph (Fin n), H.Connected →
    ∃ x : Fin n → ℕ, Function.Injective x ∧ (∀ i, (2*x i+1).Prime) ∧
      (∀ i j, H.Adj i j ↔ Nat.dist (x i) (x j) ∣ x i) ∧
      ∀ i, ∀ d ∈ (x i).divisors,
        ((2*(x i+d)+1).Prime → ∃ j, x j = x i+d) ∧
        ((2*(x i-d)+1).Prime → ∃ j, x j = x i-d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358312.main := by
  intro edge component labels n hn H hc
  obtain ⟨x,hx,hp,ha,closed⟩ := labels n hn H hc
  let f : Fin n → OddPrime := fun i => ⟨2*x i+1,hp i,x i,rfl⟩
  have finj : Function.Injective f := by
    intro i j h
    have he : 2*x i+1 = 2*x j+1 := congrArg Subtype.val h
    exact hx (by omega)
  have criterion (i : Fin n) (p : OddPrime) (v : ℕ) (hv : p.val = 2*v+1) :
      symmetryGraph.Adj (f i) p ↔ Nat.dist (x i) v ∣ x i := by
    rw [edge,hv,show (f i).val = 2*x i+1 by rfl,Nat.add_sub_cancel]
    have he : Nat.dist (2*x i+1) (2*v+1) = 2*Nat.dist (x i) v := by
      unfold Nat.dist
      omega
    rw [he,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  apply component OddPrime symmetryGraph n H hc f finj
  · exact fun i j => (ha i j).trans (criterion i (f j) (x j) rfl).symm
  · intro i p adj
    obtain ⟨v,hv⟩ := p.property.2
    have hd := (criterion i p v hv).mp adj
    have hnz : x i ≠ 0 := by have := (hp i).two_le; omega
    have hcheck := closed i _ (Nat.mem_divisors.mpr ⟨hd,hnz⟩)
    have hprime : (2*v+1).Prime := hv ▸ p.property.1
    have hit : ∃ j, x j = v := by
      rcases le_total (x i) v with h|h
      · have he : x i + Nat.dist (x i) v = v := by unfold Nat.dist; omega
        rw [he] at hcheck
        exact hcheck.1 hprime
      · have he : x i - Nat.dist (x i) v = v := by unfold Nat.dist; omega
        rw [he] at hcheck
        exact hcheck.2 hprime
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,Subtype.ext (show 2*x j+1 = p.val by rw [hj,hv])⟩

end OMA.R_oeis_a358312_R1

