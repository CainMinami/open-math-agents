import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-!
# Ternary search for the 22908680 branch

The derivative of the normalized cube near .7000 is close to 1.47.
The incoming digit affects the low cube digit with coefficient 7 modulo 10.
Two possible digits can only differ by 2, 4, 5 or 7, so their residues
modulo 3 distinguish them. Read only half the root and check the high and
middle blocks of the cube separately.
-/

namespace OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2 Finset
open scoped Classical

/-- Within a feasible prefix, one trit forces the next decimal digit. -/
def H1 : Prop :=
  ∀ W a b c : ℕ, 0 < W → 7*W ≤ 10*a → 10000*(a+10) ≤ 7001*W →
    let valid := fun i : ℕ =>
      let B := b + (c+7*i)%10
      i < 10 ∧ (a+i)^3 < (B+1)*W^2 ∧ B*W^2 < (a+i+1)^3
    ∀ i j : ℕ, valid i → valid j → i%3 = j%3 → i = j

/-- The arithmetic test that a simultaneous palindrome must pass at every depth. -/
def H2 : Prop :=
  ∀ R : ℕ → ℕ → ℕ, (∀ n, R n 0 = 0) →
    (∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10) →
    ∀ n N : ℕ, n%10000 = 7 → (Nat.digits 10 n).length = N →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3) →
    let test := fun (d x i : ℕ) =>
      let A := 10*R x d + i
      let B := 10*R (x^3) d + (x^3 / 10^d + 7*i)%10
      i < 10 ∧ A^3 < (B+1)*(10^(d+1))^2 ∧ B*(10^(d+1))^2 < (A+1)^3
    ∀ d : ℕ, 4 ≤ d → d < N →
      let x := n%10^d
      7*10^(d+1) ≤ 10*(10*R x d) ∧
        10000*(10*R x d+10) ≤ 7001*10^(d+1) ∧ test d x (n/10^d%10)

/-- Reconstruction and the two terminal block identities. -/
def H3 : Prop :=
  ∀ R : ℕ → ℕ → ℕ, (∀ n, R n 0 = 0) →
    (∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10) →
    ∀ n N : ℕ, n%10 = 7 → (Nat.digits 10 n).length = N →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3) →
    let h := (N+1)/2
    let x := n%10^h
    n = x+10^h * R x (N-h) ∧
    R (n^3) N = n^3 / 10^(2*N) ∧
    R (n^3 / 10^N) N = n^3 / 10^N % 10^N

/-- Exclusion of terminal arithmetic states in the ternary search. -/
def H4 : Prop :=
  ∀ R : ℕ → ℕ → ℕ, (∀ n, R n 0 = 0) →
    (∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10) →
    ∀ g N : ℕ, 17 ≤ g → 4*g+5 ≤ N →
    let test := fun (d x i : ℕ) =>
      let A := 10*R x d + i
      let B := 10*R (x^3) d + (x^3 / 10^d + 7*i)%10
      i < 10 ∧ A^3 < (B+1)*(10^(d+1))^2 ∧ B*(10^(d+1))^2 < (A+1)^3
    let h := (N+1)/2
    ∀ z : ℕ → ℕ, ∀ code : ℕ → Fin 3, z (g+8) = 7+10^g*292 →
    (∀ d, g+8 ≤ d → d < h →
      ∃ i : ℕ, {j ∈ range 10 | test d (z d) j ∧ j%3 = (code d).val} = {i} ∧
        z (d+1) = z d + 10^d*i) →
    let n := z h + 10^h * R (z h) (N-h)
    let u := n/10^g
    u%10^8 = 292 →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%10^8=22908680 →
    R (n^3) N ≠ n^3 / 10^(2*N) ∨ R (n^3 / 10^N) N ≠ n^3 / 10^N % 10^N

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro unique window blocks exclude g u hg hu hd htop hj n hn pal cp
  obtain ⟨R,rz,rs⟩ := reader_exists
  let N := (Nat.digits 10 n).length
  let h := (N+1)/2
  let z := fun d : ℕ => n%10^d
  let code := fun d : ℕ => (⟨n/10^d%10%3, by omega⟩ : Fin 3)
  have hp : 7 < 10^g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hg
    omega
  have he : n%10000 = 7 := by
    have hb : 10^g % 10000 = 0 :=
      Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 (show 4 ≤ g by omega))
    unfold n
    rw [Nat.add_mod,Nat.mul_mod,hb]
    norm_num
  have hz : z (g+8) = 7+10^g*292 := by
    unfold z n
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hp,
      zero_add,hu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]
  have hb := blocks R rz rs n N (by omega) rfl pal cp
  have H := exclude R rz rs g N hg hn z code hz
  have hw := window R rz rs n N he rfl pal cp
  refine (mt H ?_) ?_
  · have hen : n = z h + 10^h * R (z h) (N-h) := hb.1
    have hnu : n/10^g = u := by
      unfold n
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hp,zero_add]
    unfold z h at hen
    dsimp only [z]
    rw [← hen,hnu]
    exact fun hh => (hh hu hd htop hj).elim (fun bad => bad hb.2.1) (fun bad => bad hb.2.2)
  · intro d hlow hhigh
    obtain ⟨ha,hb',hv⟩ := hw d (by omega) (by omega)
    refine ⟨n/10^d%10,?_,?_⟩
    · ext j
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,hj',hj''⟩
        exact unique (10^(d+1)) (10*R (z d) d) (10*R ((z d)^3) d)
          ((z d)^3 / 10^d) (by positivity) ha hb' _ _ hj' hv hj''
      · rintro rfl
        exact ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),hv,rfl⟩
    · unfold z
      rw [pow_succ,Nat.mod_mul]

end OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1

