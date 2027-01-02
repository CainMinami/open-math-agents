import OMAReductions.R_OeisA92243_conjecture5_R1_H2_R1

/-!
# Reflected powers of two

The positive powers of two miss a class modulo every prime. If a translate
of their negatives contains a string of consecutive primes, then every
gap in the string is larger than the following gap, regardless of which
powers were used. The remaining prime-cluster hypothesis asks for no
particular ordering of gap sizes.
-/

namespace OMA.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1

/-- Admissibility is uniform in the size of the tuple. -/
def H1 : Prop :=
  StrictMono (fun i : ℕ => (2 : ℕ)^(i+1)) ∧
    ∀ p : ℕ, p.Prime → ∃ c < p, ∀ i : ℕ, ¬ (2^(i+1) ≡ c [MOD p])

/-- Any three increasing points in the reflected set have decreasing gaps. -/
def H2 : Prop := ∀ x y z a b c N : ℕ, x < y → y < z →
  x + 2^(a+1) = N → y + 2^(b+1) = N → z + 2^(c+1) = N →
  z - y < y - x

/-- Consecutive prime clusters in admissible tuples with negative offsets. -/
def H3 : Prop := ∀ r : ℕ, ∃ m : ℕ, ∀ f : ℕ → ℕ, StrictMono f →
  (∀ p : ℕ, p.Prime → ∃ c < p, ∀ i < m, ¬ (f i ≡ c [MOD p])) →
  ∃ N i : ℕ, 1 ≤ i ∧ ∀ j < r, ∃ u < m, Nat.nth Nat.Prime (i+j) + f u = N

theorem main : H1 → H2 → H3 → OMA.R_OeisA92243_conjecture5_R1_H2_R1.H1 := by
  rintro ⟨hm,ha⟩ ht hp k
  obtain ⟨m,h⟩ := hp (k+2)
  obtain ⟨N,i,hi,hw⟩ := h (fun j => 2^(j+1)) hm (by
    intro p hpr
    obtain ⟨c,hc,hmiss⟩ := ha p hpr
    exact ⟨c,hc,fun j _ => hmiss j⟩)
  refine ⟨i+1,by omega,fun j hj => ?_⟩
  obtain ⟨a,_,hx⟩ := hw j (by omega)
  obtain ⟨b,_,hy⟩ := hw (j+1) (by omega)
  obtain ⟨c,_,hz⟩ := hw (j+2) (by omega)
  have hn := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hg := ht _ _ _ a b c N (hn (show i+j < i+(j+1) by omega))
    (hn (show i+(j+1) < i+(j+2) by omega)) hx hy hz
  unfold OeisA92243.primeGap
  rw [show i+1+j+1-1 = i+(j+1) by omega, show i+1+j-1 = i+j by omega,
    show i+1+j+1 = i+(j+2) by omega, show i+1+j = i+(j+1) by omega]
  exact hg

end OMA.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1
