import OMAReductions.R_oeis_a376055_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a376055_R1_H2_R1_H1_R1

/-- For division by u the modulus need only lose the factor
u / gcd(u,2x). No exactness of the division is required. -/
def H1 : Prop :=
  ∀ M u x y : ℕ, 0 < u → u ∣ M → x ≡ y [MOD M] →
    let w := u / Nat.gcd u (2*x)
    w ∣ M ∧ x + x^2 / u ≡ y + y^2 / u [MOD M/w]

/-- A modular trajectory tracks the exact denominator while its
modulus supports the coefficient and the actual gap at each step. -/
def H2 : Prop :=
  (∀ M u x y : ℕ, 0 < u → u ∣ M → x ≡ y [MOD M] →
    let w := u / Nat.gcd u (2*x)
    w ∣ M ∧ x + x^2 / u ≡ y + y^2 / u [MOD M/w]) →
  ∀ (seed : ℕ) (D : ℕ → ℕ), D 0 = seed →
    (∀ j, D (j+1) = D j + (D j)^2 / ((2*j+33) - D j % (2*j+33))) →
    let replay := fun (M : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ) (M, seed%M)
      (fun j z =>
        let c := 2*j+33
        let u := c - z.2 % c
        let m := z.1/(u/Nat.gcd u (2*z.2))
        (m,(z.2 + z.2^2/u)%m))
    ∀ M n : ℕ, (∀ j < n,
      let c := 2*j+33
      let z := replay M j
      c ∣ z.1 ∧ (c-z.2%c) ∣ z.1) →
      (replay M n).2 ≡ D n [MOD (replay M n).1]

/-- For any common odd factor of the coefficient and denominator,
only the complementary size has to be covered by a power of two. -/
def H3 : Prop :=
  ∀ c D q b : ℕ, 0 < c → Odd q → q ∣ c → q ∣ D →
    c ≤ q * 2^b → 2^b ∣ D^2 →
    ∀ k : ℕ, 2^k ∣ c - D%c → 2^k ∣ D^2

/-- A size estimate on residues alone. The complementary factor
c / gcd(c,x) must fit within the power of two available in x squared.
In particular the final gap c - x % c need not be computed. -/
def H4 : Prop :=
  let seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
  let replay := fun (M : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ) (M, seed%M)
      (fun j z =>
        let c := 2*j+33
        let u := c - z.2 % c
        let m := z.1/(u/Nat.gcd u (2*z.2))
        (m,(z.2 + z.2^2/u)%m))
  ∀ n p e : ℕ, 400 ≤ n → p.Prime → 2 ≤ e → Even e → 2*n+33 = p^e →
    ∃ M b : ℕ, (∀ j < n,
      let c := 2*j+33
      let z := replay M j
      c ∣ z.1 ∧ (c-z.2%c) ∣ z.1) ∧
    let z := replay M n
    let c := 2*n+33
    0 < z.1 ∧ c ∣ z.1 ∧ 2^b ∣ z.1 ∧ 2^b ∣ z.2^2 ∧ c ≤ Nat.gcd c z.2 * 2^b

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376055_R1_H2_R1.H1 := by
  intro update follow size bound n p e hn hp he even eq
  let seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
  let D : ℕ → ℕ := Nat.rec seed fun j d => d + d^2 / ((2*j+33) - d % (2*j+33))
  let replay := fun (M : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ) (M, seed%M)
      (fun j z =>
        let c := 2*j+33
        let u := c - z.2 % c
        let m := z.1/(u/Nat.gcd u (2*z.2))
        (m,(z.2 + z.2^2/u)%m))
  obtain ⟨M,b,h,_,cm,bm,bx,le⟩ := bound n p e hn hp he even eq
  let z := replay M n
  let c := 2*n+33
  have ha : z.2 ≡ D n [MOD z.1] := follow update seed D rfl (fun _ => rfl) M n h
  let q := Nat.gcd c z.2
  have qc : q ∣ c := Nat.gcd_dvd_left _ _
  have qx : q ∣ z.2 := Nat.gcd_dvd_right _ _
  have qd := (ha.dvd_iff (qc.trans cm)).mp qx
  have odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra no
    have := (show 2 ∣ q by omega).trans qc
    unfold c at this
    omega
  have sq := ((ha.pow 2).dvd_iff bm).mp bx
  exact size c (D n) q b (by unfold c; omega) odd qc qd le sq

end OMA.R_oeis_a376055_R1_H2_R1_H1_R1

