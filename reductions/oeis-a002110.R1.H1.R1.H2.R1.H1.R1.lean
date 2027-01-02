import OMAReductions.R_oeis_a002110_R1_H1_R1_H2_R1

/-!
Prescribe which prime factors of the modulus divide a shifted residue.
If the modulus is a multiple of K!, gaps of at most K progression
steps introduce no new prime factors. A second CRT construction
blocks off-progression positions. The remaining analytic question asks
for two simultaneous primes among a fixed number of linear forms.
-/

namespace OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a002110

def H1 : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ n : ℕ, 1 ≤ n →
    ∃ m a : ℕ, 0 < m ∧ K.factorial ∣ m ∧ a.Coprime m ∧
      ∀ p d : ℕ, p ≡ a [MOD m] → 0 < d → d ≤ K →
        ((p + 1).primeFactors ∩ (p + m*d + 1).primeFactors).card = n

def H2 : Prop :=
  ∀ K m a : ℕ, 0 < m → a.Coprime m →
    ∃ A B : ℕ, 0 < A ∧ m ∣ A ∧ B ≡ a [MOD m] ∧
      (∀ i ≤ K, (B + m * i).Coprime A) ∧
      ∀ t h : ℕ, h ≤ m * K → (A*t + B + h).Prime → m ∣ h

def H3 : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ A B m : ℕ, 0 < A → 0 < m → K.factorial ∣ A →
    (∀ i ≤ K, (B + m * i).Coprime A) →
    ∃ t i j : ℕ, i < j ∧ j ≤ K ∧ (A*t + B + m*i).Prime ∧ (A*t + B + m*j).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002110_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn _ _
  obtain ⟨K, hK, h⟩ := h3
  obtain ⟨m, a, hm, hf, hc, hcount⟩ := h1 K hK n (by omega)
  obtain ⟨A,B,hA,hmA,hB,had,hblock⟩ := h2 K m a hm hc
  obtain ⟨t,i,j,hij,hj,hp,hj'⟩ := h A B m hA hm (hf.trans hmA) had
  let p := A*t + B + m*i
  have hlt : p < A*t + B + m*j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hm) _
  have hex : ∃ r : ℕ, p < r ∧ r.Prime := ⟨_,hlt,hj'⟩
  let q := Nat.find hex
  have hq : p < q ∧ q.Prime := Nat.find_spec hex
  have hle : q ≤ A*t + B + m*j := Nat.find_min' hex ⟨hlt,hj'⟩
  have hgap : ∀ r, p < r → r < q → ¬ r.Prime := by
    intro r hr hrq hrp
    exact (Nat.find_min hex hrq) ⟨hr,hrp⟩
  have he : A*t + B + (q - (A*t + B)) = q := by unfold p at hq; omega
  have hjm := Nat.mul_le_mul_left m hj
  obtain ⟨k,hk⟩ := hblock t (q - (A*t + B)) (by omega) (by rw [he]; exact hq.2)
  have hk1 : i < k := Nat.lt_of_mul_lt_mul_left (by unfold p at hq; omega : m*i < m*k)
  have hk2 : k ≤ K := Nat.le_of_mul_le_mul_left (by omega : m*k ≤ m*K) hm
  have ha : p ≡ a [MOD m] := by
    have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hmA t)
    have h1' := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m i)
    simpa only [p, zero_add, add_zero] using (h0.add hB).add h1'
  have heq : q = p + m * (k-i) := by
    rw [Nat.mul_sub]
    unfold p
    omega
  refine ⟨p,q,hp,hq.2,hq.1,hgap,?_⟩
  rw [heq]
  exact hcount p (k-i) ha (by omega) (by omega)

end OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1
