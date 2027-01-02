import OMAReductions.R_oeis_a390380_R1_H2_R1_H1_R2

/-!
Test smoothness on both sides of the square gap. For an odd shift
downwards the excluded divisor is used directly. From an even shift
upwards by j+1, take a divisor d of half the excess and reflect back
to the shift d-(j+1). A maximal small divisor argument supplies d in
the required interval whenever the corresponding value is smooth.
-/

namespace OMA.R_oeis_a390380_R1_H2_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ v s M : ℕ, 1 ≤ s → s < v → s^2 ≤ M →
    (∀ p ∈ v.primeFactors, p ≤ M) → ∃ d : ℕ, s < d ∧ d ≤ M ∧ d ∣ v

def H2 : Prop :=
  ∀ n k j : ℕ, 1000 ≤ k → k^2 ≤ n → 1 ≤ j → (j+1)^2 ≤ k →
    j+1 < n-(k-j)^2 ∧ 2*j+2 ≤ k ∧
    ∀ d : ℕ, d ∣ n-(k-j)^2 → (d:ℤ) ∣ (n:ℤ)-((k:ℤ)-j)^2

def H3 : Prop :=
  ∀ n k j : ℕ, k^2 ≤ n → n < (k+1)^2 → (n-k^2)%4=2 →
    j%2=1 → 2*j^2 ≤ k →
    let v := ((k+j+1)^2-n)/2
    j < v ∧ ∀ d : ℕ, j < d → d ≤ k/2 → d ∣ v →
    ∃ i : ℕ, 3 ≤ d ∧ 2*i+2 ≤ k ∧ i+2 ≤ d ∧ i%2=1 ∧
      (d:ℤ) ∣ (n:ℤ)-((k:ℤ)-i)^2

def H4 : Prop :=
  ∀ k n : ℕ, 1000 ≤ k → k^2 ≤ n → n < (k+1)^2 → Squarefree n →
    (n-k^2)%4=2 → (n-(k-1)^2).Prime → (n-(k-3)^2).Prime →
    (∃ j : ℕ, j%2=1 ∧ (j+1)^2 ≤ k ∧ ∀ p ∈ (n-(k-j)^2).primeFactors, p ≤ k) ∨
    (∃ j : ℕ, j%2=1 ∧ 2*j^2 ≤ k ∧ ∀ p ∈ (((k+j+1)^2-n)/2).primeFactors, p ≤ k/2)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a390380_R1_H2_R1_H1_R2.H1 := by
  intro smooth down up test p q hp hq lt mod4 k n big sf lo hi rem sieve
  have hk : 1000 ≤ k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show k+1 ≤ 1000 by omega) 2
    omega
  have hp' : (n-(k-1)^2).Prime := by
    rw [show n = (k-1)^2+p from rfl,Nat.add_sub_cancel_left]
    exact hp
  have hq' : (n-(k-3)^2).Prime := by
    have kd : 4*k+p = 8+q := by unfold k; omega
    have h1 : k-1+1=k := by omega
    have h3 : k-3+3=k := by omega
    have e : n=(k-3)^2+q := by
      change (k-1)^2+p=(k-3)^2+q
      nlinarith [congrArg (fun z : ℕ => z^2) h1,congrArg (fun z : ℕ => z^2) h3]
    rwa [e,Nat.add_sub_cancel_left]
  have par : (n+k)%2 = 0 := by
    have h : k^2%2=k%2 := by
      rw [sq,Nat.mul_mod]
      rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> rw [h]
    omega
  exfalso
  rcases test k n hk lo hi sf rem hp' hq' with ⟨j,hj,span,sm⟩ | ⟨j,hj,span,sm⟩
  · obtain ⟨hv,w,dvd⟩ := down n k j hk lo (by omega) span
    obtain ⟨d,hd,du,div⟩ := smooth _ (j+1) k (by omega) hv span sm
    exact sieve d j (by omega) du w (by omega) (by omega) (dvd d div)
  · obtain ⟨hv,back⟩ := up n k j lo hi rem hj span
    obtain ⟨d,hd,du,div⟩ := smooth _ j (k/2) (by omega) hv (by omega) sm
    obtain ⟨i,dl,w,di,io,dvd⟩ := back d hd du div
    exact sieve d i dl (by omega) w di (by omega) dvd

end OMA.R_oeis_a390380_R1_H2_R1_H1_R2_H1_R1
