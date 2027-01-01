import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-
Lemoine representations p + 2q = n for every n with 22002 < n <= 44004 and n = 3 (mod 6).

Write n = 22005 + 6k with k < 3667. A table gives for each k a prime q <= 211 with
q = 1 (mod 6) such that p = n - 2q is coprime to 211!; also q is coprime to 17!.
Since p <= 43975 < 211^2 and q <= 211 < 17^2 such a number cannot be composite:
a smallest prime factor d would satisfy d^2 <= p, hence d <= 211 and d | 211!,
contradicting coprimality (similarly d <= 17 and d | 17! for q). So p and q are prime.
The table is checked in the kernel in chunks of 100 entries, each entry by two calls of
Nat.gcd on literals; the theorem splits k = 100 * i + j with i < 37.
-/

namespace Aux

def Lp : ℕ := 22328783881661914958481873975346502495151470121092663127656427617172486869336444341196216861471796204456103981797935323465763492125980526669772652700063306391000092324747490987759008282321662774044560021923711172537165034028116470777032463317525690139861312277154265627409161865934581816407380706408159413469087649804140238680046340298380454769197056000000000000000000000000000000000000000000000000000

def Lq : ℕ := 355687428096000

lemma Lp_eq : Lp = Nat.factorial 211 := by
  have h := Nat.factorial_mul_descFactorial (n := 211) (k := 106) (by decide)
  have h2 : (211 - 106).factorial = Nat.factorial 105 := by decide
  rw [h2] at h
  rw [← h]
  rfl

lemma Lq_eq : Lq = Nat.factorial 17 := rfl

lemma prime_of_gcd_Lp (p : ℕ) (h2 : 2 ≤ p) (hle : p ≤ 44521) (g : Nat.gcd p Lp = 1) :
    p.Prime := by
  by_contra hn
  have h0 : 0 < p := by omega
  have hsq := Nat.minFac_sq_le_self h0 hn
  have hle' : p.minFac ≤ 211 := by nlinarith [hsq]
  have hcop : p.Coprime (Nat.factorial 211) := by
    rw [← Lp_eq]
    exact g
  have hlt : 211 < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hcop
  omega

lemma prime_of_gcd_Lq (q : ℕ) (h2 : 2 ≤ q) (hle : q ≤ 289) (g : Nat.gcd q Lq = 1) :
    q.Prime := by
  by_contra hn
  have h0 : 0 < q := by omega
  have hsq := Nat.minFac_sq_le_self h0 hn
  have hle' : q.minFac ≤ 17 := by nlinarith [hsq]
  have hcop : q.Coprime (Nat.factorial 17) := by
    rw [← Lq_eq]
    exact g
  have hlt : 17 < q.minFac := (Nat.coprime_factorial_iff (by omega : q ≠ 1)).mp hcop
  omega

def rowok (k q : ℕ) : Bool :=
  decide (11 - q = 0 ∧ q - 211 = 0 ∧ q % 6 = 1 ∧ Nat.gcd q Lq = 1 ∧
    Nat.gcd (22005 + 6 * k - 2 * q) Lp = 1)

lemma rowok_spec {k q : ℕ} (h : rowok k q = true) :
    11 ≤ q ∧ q ≤ 211 ∧ q % 6 = 1 ∧ Nat.gcd q Lq = 1 ∧
      Nat.gcd (22005 + 6 * k - 2 * q) Lp = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  exact ⟨by omega, by omega, h3, h4, h5⟩

def go (k : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => rowok k q && go (k + 1) qs

lemma go_spec : ∀ (l : List ℕ) (k : ℕ), go k l = true → ∀ j, j < l.length →
    11 ≤ l.getD j 0 ∧ l.getD j 0 ≤ 211 ∧ l.getD j 0 % 6 = 1 ∧
      Nat.gcd (l.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (k + j) - 2 * (l.getD j 0)) Lp = 1 := by
  intro l
  induction l with
  | nil =>
    intro k h j hj
    simp at hj
  | cons q qs ih =>
    intro k h j hj
    rw [show go k (q :: qs) = (rowok k q && go (k + 1) qs) from rfl,
      Bool.and_eq_true_iff] at h
    obtain ⟨hq, hqs⟩ := h
    cases j with
    | zero =>
      rw [List.getD_cons_zero, Nat.add_zero]
      exact rowok_spec hq
    | succ j' =>
      have hj' : j' < qs.length := by simpa using hj
      have hih := ih (k + 1) hqs j' hj'
      have hidx : k + Nat.succ j' = k + 1 + j' := by omega
      rw [hidx]
      exact hih

def c0 : List ℕ := [31, 37, 37, 31, 19, 19, 19, 43, 31, 31, 19, 37, 19, 43, 19, 67, 19, 73, 31, 61, 31, 19, 37, 73, 19, 31, 19, 19, 31, 43, 19, 19, 19, 37, 19, 31, 31, 19, 31, 43, 37, 31, 43, 37, 61, 43, 61, 67, 61, 73, 67, 19, 19, 67, 19, 31, 19, 37, 31, 43, 31, 109, 37, 97, 43, 61, 61, 19, 61, 19, 61, 31, 67, 31, 73, 37, 79, 43, 97, 19, 19, 19, 97, 31, 31, 31, 19, 37, 43, 19, 31, 139, 37, 31, 19, 37, 19, 19, 31, 73]

def c1 : List ℕ := [19, 19, 37, 37, 31, 31, 37, 37, 43, 19, 61, 61, 19, 31, 19, 37, 31, 19, 31, 73, 37, 31, 19, 37, 103, 19, 31, 73, 37, 19, 43, 37, 73, 31, 79, 19, 19, 43, 67, 31, 19, 37, 37, 43, 31, 67, 37, 73, 43, 19, 61, 67, 67, 31, 61, 37, 67, 43, 73, 19, 79, 97, 97, 31, 103, 37, 19, 43, 103, 79, 31, 19, 37, 61, 19, 19, 127, 19, 31, 19, 37, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 61, 43, 61, 19, 61, 19, 67, 31, 73]

def c2 : List ℕ := [19, 19, 37, 97, 31, 19, 19, 19, 43, 31, 19, 31, 37, 37, 19, 43, 37, 19, 31, 61, 37, 19, 43, 37, 19, 31, 67, 37, 31, 43, 37, 61, 43, 67, 19, 61, 97, 67, 31, 73, 37, 79, 43, 97, 19, 103, 127, 97, 31, 103, 37, 19, 43, 127, 79, 19, 157, 19, 61, 31, 67, 31, 19, 37, 79, 19, 19, 67, 37, 19, 31, 19, 19, 31, 43, 31, 19, 19, 37, 43, 31, 31, 37, 37, 19, 19, 61, 19, 31, 31, 37, 31, 19, 37, 73, 43, 19, 79, 37, 19]

def c3 : List ℕ := [19, 19, 37, 31, 31, 31, 37, 37, 43, 43, 19, 19, 67, 61, 31, 19, 37, 19, 43, 31, 19, 19, 19, 37, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 19, 19, 61, 67, 31, 19, 19, 37, 19, 31, 31, 37, 19, 19, 37, 19, 31, 31, 37, 31, 19, 19, 19, 19, 31, 19, 31, 19, 37, 31, 19, 31, 79, 19, 31, 19, 37, 31, 43, 31, 73, 37, 19, 19, 61, 73, 19, 31, 37, 37, 31, 43, 37, 73, 43, 79, 61, 61, 67, 67, 61, 19, 67, 79, 73, 31]

def c4 : List ℕ := [79, 19, 19, 43, 19, 31, 31, 37, 31, 19, 37, 67, 19, 31, 193, 37, 31, 19, 37, 19, 43, 31, 19, 31, 79, 19, 31, 43, 37, 31, 19, 37, 79, 43, 19, 67, 37, 73, 31, 61, 37, 67, 43, 73, 19, 79, 67, 103, 31, 109, 37, 97, 43, 103, 19, 19, 97, 19, 31, 31, 37, 19, 43, 37, 79, 31, 19, 37, 61, 19, 31, 19, 19, 31, 43, 31, 31, 37, 37, 19, 19, 79, 19, 31, 31, 19, 31, 19, 37, 31, 19, 31, 19, 37, 31, 43, 19, 73, 37, 61]

def c5 : List ℕ := [19, 61, 19, 67, 31, 73, 31, 79, 37, 109, 43, 19, 67, 97, 61, 19, 61, 37, 67, 31, 19, 37, 79, 43, 19, 19, 37, 67, 31, 31, 19, 19, 43, 43, 19, 31, 19, 19, 31, 43, 31, 31, 19, 37, 43, 19, 19, 67, 37, 19, 31, 37, 37, 31, 43, 37, 19, 19, 67, 19, 31, 31, 19, 31, 43, 19, 31, 43, 37, 31, 43, 37, 67, 43, 19, 67, 19, 73, 31, 61, 19, 19, 37, 73, 19, 31, 37, 37, 31, 43, 37, 97, 43, 103, 61, 19, 67, 67, 61, 19]

def c6 : List ℕ := [67, 37, 19, 31, 79, 37, 19, 19, 37, 19, 31, 19, 19, 31, 43, 19, 31, 37, 37, 31, 43, 19, 67, 43, 73, 19, 61, 37, 67, 19, 19, 37, 19, 31, 19, 37, 31, 43, 31, 19, 37, 67, 19, 31, 61, 37, 31, 19, 37, 79, 19, 19, 73, 37, 31, 31, 19, 37, 43, 43, 31, 19, 19, 67, 19, 31, 31, 19, 31, 19, 37, 31, 19, 31, 73, 19, 31, 19, 37, 19, 43, 19, 73, 31, 79, 31, 19, 37, 67, 43, 19, 19, 19, 61, 31, 31, 31, 37, 37, 19]

def c7 : List ℕ := [43, 79, 67, 31, 61, 37, 19, 19, 67, 73, 19, 31, 37, 37, 19, 43, 19, 73, 31, 79, 31, 19, 37, 67, 43, 19, 67, 37, 61, 31, 19, 37, 67, 43, 19, 61, 37, 67, 31, 61, 19, 67, 43, 73, 19, 19, 37, 19, 31, 31, 37, 31, 19, 37, 61, 19, 31, 127, 37, 31, 43, 37, 19, 43, 79, 19, 31, 79, 37, 31, 43, 37, 79, 43, 109, 79, 61, 109, 67, 19, 19, 67, 79, 31, 31, 37, 19, 43, 43, 19, 31, 19, 37, 31, 19, 19, 67, 37, 31, 31]

def c8 : List ℕ := [37, 37, 43, 43, 73, 61, 79, 67, 61, 19, 67, 19, 19, 31, 79, 31, 19, 37, 37, 19, 31, 19, 37, 31, 43, 31, 61, 37, 67, 43, 19, 19, 19, 61, 31, 31, 31, 37, 37, 43, 43, 79, 97, 163, 19, 61, 19, 67, 31, 19, 19, 19, 37, 31, 19, 31, 19, 19, 31, 43, 19, 31, 37, 37, 31, 43, 37, 67, 43, 73, 61, 61, 67, 67, 19, 73, 67, 79, 31, 19, 37, 19, 19, 31, 19, 19, 19, 37, 31, 31, 31, 37, 37, 43, 43, 19, 61, 67, 61, 19]

def c9 : List ℕ := [19, 37, 67, 31, 31, 19, 37, 19, 43, 31, 19, 31, 97, 37, 31, 19, 37, 73, 43, 19, 19, 37, 127, 31, 31, 37, 37, 19, 43, 19, 79, 31, 157, 31, 61, 37, 19, 43, 73, 79, 31, 61, 37, 61, 19, 67, 97, 73, 31, 79, 37, 19, 43, 97, 19, 19, 79, 37, 31, 31, 37, 19, 19, 43, 19, 31, 19, 37, 31, 43, 31, 19, 19, 73, 43, 19, 19, 37, 37, 31, 19, 37, 37, 43, 31, 61, 19, 67, 43, 19, 31, 67, 19, 31, 43, 37, 19, 43, 37, 19]

def c10 : List ℕ := [19, 97, 37, 31, 31, 19, 37, 43, 43, 31, 19, 37, 67, 43, 19, 19, 37, 19, 31, 19, 19, 31, 19, 31, 19, 37, 19, 43, 31, 61, 31, 61, 37, 61, 43, 67, 19, 73, 61, 19, 31, 97, 19, 31, 43, 37, 31, 43, 37, 109, 43, 127, 19, 61, 73, 19, 31, 19, 37, 31, 43, 31, 79, 37, 19, 43, 61, 103, 31, 61, 19, 19, 43, 67, 19, 31, 37, 19, 31, 43, 19, 31, 43, 37, 31, 19, 37, 67, 43, 31, 67, 19, 73, 43, 61, 19, 67, 19, 73, 31]

def c11 : List ℕ := [79, 19, 19, 37, 19, 19, 19, 37, 31, 19, 19, 37, 37, 31, 31, 19, 19, 19, 43, 31, 19, 31, 37, 37, 19, 43, 19, 19, 31, 61, 31, 19, 19, 37, 19, 31, 31, 19, 31, 43, 19, 19, 43, 37, 31, 19, 19, 37, 43, 31, 19, 37, 19, 43, 31, 61, 31, 19, 37, 19, 19, 19, 67, 31, 31, 31, 37, 37, 43, 43, 73, 61, 79, 61, 61, 19, 19, 67, 73, 31, 31, 37, 19, 43, 43, 19, 31, 97, 37, 19, 43, 37, 67, 31, 19, 19, 61, 43, 31, 31]

def c12 : List ℕ := [19, 19, 19, 43, 19, 31, 31, 19, 31, 19, 37, 31, 43, 31, 19, 37, 61, 19, 31, 73, 19, 31, 43, 37, 19, 43, 37, 73, 31, 79, 19, 61, 43, 67, 31, 73, 19, 19, 43, 19, 31, 31, 37, 31, 43, 19, 19, 43, 73, 31, 31, 19, 37, 43, 43, 31, 79, 37, 103, 43, 19, 67, 67, 73, 31, 61, 37, 19, 43, 19, 19, 31, 19, 31, 19, 37, 31, 19, 31, 19, 37, 31, 43, 31, 19, 37, 19, 43, 31, 79, 31, 61, 37, 61, 43, 67, 97, 73, 61, 19]

def c13 : List ℕ := [61, 211, 67, 31, 73, 37, 19, 43, 127, 109, 31, 19, 37, 61, 19, 31, 19, 37, 31, 19, 31, 151, 37, 31, 43, 19, 79, 43, 61, 31, 19, 37, 19, 43, 31, 67, 19, 19, 37, 61, 31, 19, 37, 37, 43, 31, 61, 37, 67, 43, 61, 61, 67, 67, 19, 19, 19, 19, 31, 31, 31, 19, 19, 37, 43, 31, 31, 19, 37, 19, 19, 31, 67, 31, 19, 37, 19, 43, 31, 19, 31, 19, 19, 31, 19, 31, 31, 37, 31, 43, 19, 19, 19, 61, 31, 31, 31, 37, 37, 43]

def c14 : List ℕ := [19, 79, 73, 127, 19, 61, 19, 67, 31, 73, 19, 79, 37, 151, 31, 127, 37, 19, 43, 103, 61, 19, 67, 37, 61, 19, 67, 19, 73, 31, 79, 19, 19, 37, 103, 19, 31, 37, 37, 31, 43, 37, 127, 43, 19, 19, 19, 19, 31, 19, 31, 31, 37, 31, 43, 19, 19, 43, 61, 31, 19, 37, 37, 43, 31, 19, 19, 73, 43, 19, 31, 37, 37, 31, 43, 19, 67, 19, 73, 19, 61, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 61, 43, 61, 19, 19, 61, 19, 31, 31]

def c15 : List ℕ := [37, 31, 43, 37, 79, 43, 139, 97, 61, 61, 67, 19, 19, 67, 19, 31, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 19, 43, 61, 73, 19, 19, 19, 61, 31, 19, 19, 19, 37, 31, 31, 31, 19, 37, 19, 19, 31, 19, 31, 31, 19, 31, 43, 37, 31, 43, 37, 79, 43, 19, 19, 19, 73, 31, 31, 19, 37, 37, 43, 31, 19, 19, 103, 43, 31, 31, 37, 37, 43, 43, 79, 67, 139, 73, 61, 19, 67, 19, 73, 31, 79, 19, 163, 37, 19, 31, 19, 37, 31, 43]

def c16 : List ℕ := [19, 19, 37, 67, 31, 31, 37, 37, 43, 43, 19, 79, 67, 97, 31, 19, 19, 67, 43, 31, 19, 37, 19, 43, 31, 139, 19, 19, 37, 19, 31, 31, 37, 31, 19, 37, 61, 43, 31, 163, 37, 61, 43, 61, 73, 67, 79, 19, 61, 79, 67, 19, 73, 37, 19, 31, 109, 37, 31, 43, 37, 61, 43, 67, 109, 19, 19, 67, 61, 19, 31, 37, 37, 31, 43, 37, 181, 19, 151, 61, 61, 31, 19, 37, 73, 19, 19, 19, 37, 31, 31, 31, 19, 37, 43, 43, 19, 79, 37, 61]

def c17 : List ℕ := [31, 19, 37, 67, 19, 31, 19, 37, 31, 43, 31, 19, 37, 97, 19, 19, 79, 37, 31, 31, 37, 37, 19, 43, 73, 61, 19, 67, 37, 19, 31, 19, 19, 31, 19, 19, 31, 37, 31, 19, 37, 19, 43, 31, 73, 31, 19, 37, 61, 43, 19, 67, 19, 61, 19, 19, 19, 67, 31, 31, 31, 19, 37, 43, 43, 31, 19, 19, 61, 43, 19, 31, 37, 37, 19, 43, 37, 67, 31, 73, 19, 19, 43, 67, 31, 31, 37, 37, 43, 43, 19, 19, 19, 97, 31, 31, 31, 19, 37, 43]

def c18 : List ℕ := [43, 31, 19, 37, 61, 19, 19, 67, 37, 31, 31, 19, 19, 43, 43, 31, 31, 19, 37, 43, 19, 31, 67, 37, 19, 19, 37, 67, 31, 19, 37, 37, 43, 31, 19, 37, 19, 43, 31, 61, 31, 19, 37, 61, 43, 19, 97, 19, 61, 31, 61, 19, 67, 37, 19, 31, 79, 37, 31, 43, 37, 61, 43, 67, 19, 61, 109, 67, 31, 19, 37, 79, 19, 31, 19, 37, 19, 43, 31, 103, 19, 109, 37, 61, 31, 67, 37, 19, 43, 19, 61, 31, 67, 31, 19, 37, 19, 19, 31, 109]

def c19 : List ℕ := [31, 31, 37, 37, 19, 43, 19, 19, 31, 79, 19, 31, 37, 37, 31, 19, 37, 19, 43, 31, 19, 19, 67, 37, 31, 31, 37, 19, 43, 43, 19, 31, 97, 37, 31, 19, 37, 19, 43, 19, 79, 19, 19, 31, 61, 19, 31, 37, 37, 31, 43, 37, 19, 43, 151, 61, 19, 67, 37, 19, 31, 67, 19, 31, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 19, 43, 61, 19, 31, 61, 37, 31, 43, 37, 19, 43, 109, 19, 31, 109, 37, 31, 43, 37, 19, 19, 139, 79, 31, 19]

def c20 : List ℕ := [19, 37, 43, 31, 31, 19, 37, 43, 43, 31, 67, 19, 19, 43, 61, 19, 31, 37, 37, 31, 43, 37, 103, 43, 109, 61, 19, 19, 67, 19, 19, 31, 19, 31, 19, 37, 19, 43, 31, 103, 31, 19, 37, 61, 19, 31, 61, 37, 31, 19, 19, 19, 43, 31, 31, 19, 19, 37, 43, 31, 19, 37, 37, 43, 19, 61, 37, 19, 31, 19, 37, 31, 43, 31, 61, 37, 67, 19, 61, 103, 67, 31, 73, 37, 19, 43, 19, 73, 31, 19, 31, 19, 19, 31, 43, 19, 19, 19, 37, 31]

def c21 : List ℕ := [31, 31, 37, 37, 19, 43, 19, 67, 31, 61, 31, 61, 37, 67, 19, 73, 79, 79, 31, 103, 19, 19, 43, 97, 31, 31, 37, 19, 43, 43, 19, 31, 19, 37, 31, 43, 31, 67, 37, 73, 19, 61, 19, 67, 31, 73, 19, 19, 37, 103, 31, 31, 37, 37, 43, 19, 61, 109, 67, 31, 61, 37, 19, 43, 73, 73, 19, 79, 37, 19, 31, 67, 37, 31, 43, 37, 19, 43, 67, 193, 31, 19, 19, 61, 43, 31, 19, 19, 37, 43, 19, 31, 37, 37, 31, 43, 37, 19, 43, 73]

def c22 : List ℕ := [61, 31, 67, 37, 61, 43, 67, 79, 73, 19, 19, 61, 97, 31, 19, 19, 37, 43, 31, 19, 37, 37, 43, 31, 19, 19, 19, 43, 31, 31, 31, 19, 37, 43, 43, 31, 97, 37, 61, 19, 19, 67, 19, 31, 31, 19, 31, 19, 37, 19, 43, 31, 97, 31, 19, 37, 61, 19, 31, 19, 19, 19, 43, 31, 31, 31, 37, 19, 43, 43, 67, 19, 73, 37, 61, 19, 67, 37, 73, 31, 79, 37, 103, 43, 19, 19, 97, 67, 31, 31, 37, 37, 43, 43, 19, 79, 127, 97, 31, 61]

def c23 : List ℕ := [37, 67, 43, 73, 79, 19, 19, 19, 61, 31, 31, 31, 19, 37, 19, 43, 19, 19, 31, 61, 31, 31, 19, 37, 19, 43, 19, 79, 31, 151, 31, 61, 37, 67, 43, 19, 19, 79, 61, 31, 19, 19, 37, 43, 31, 19, 37, 37, 43, 19, 19, 19, 67, 31, 31, 19, 37, 19, 43, 31, 79, 31, 97, 37, 19, 43, 67, 67, 31, 61, 19, 61, 43, 67, 31, 19, 37, 19, 43, 19, 67, 31, 73, 31, 61, 19, 67, 43, 73, 31, 19, 19, 19, 43, 31, 31, 19, 37, 37, 43]

def c24 : List ℕ := [31, 19, 37, 73, 43, 31, 61, 37, 67, 43, 61, 19, 67, 103, 19, 19, 79, 19, 31, 31, 37, 19, 43, 37, 103, 31, 19, 19, 61, 19, 31, 31, 19, 31, 19, 37, 19, 43, 31, 73, 19, 61, 37, 61, 31, 19, 19, 73, 43, 31, 31, 37, 37, 43, 19, 19, 67, 19, 31, 19, 37, 31, 19, 31, 73, 37, 31, 43, 37, 19, 19, 19, 73, 31, 31, 31, 37, 37, 43, 43, 19, 97, 79, 61, 19, 19, 37, 67, 31, 19, 37, 19, 19, 31, 19, 31, 19, 37, 31, 43]

def c25 : List ℕ := [31, 19, 19, 61, 43, 19, 19, 37, 37, 19, 31, 37, 19, 31, 43, 19, 31, 43, 37, 31, 19, 37, 67, 43, 31, 19, 19, 73, 43, 31, 31, 37, 19, 43, 19, 79, 31, 19, 31, 19, 37, 31, 43, 31, 73, 37, 19, 43, 61, 139, 31, 19, 37, 61, 43, 31, 109, 19, 97, 19, 61, 31, 19, 31, 73, 19, 19, 19, 37, 31, 31, 31, 37, 37, 43, 43, 19, 73, 67, 19, 19, 61, 37, 31, 31, 37, 19, 19, 43, 19, 19, 31, 37, 31, 31, 19, 37, 19, 43, 19]

def c26 : List ℕ := [19, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 19, 43, 61, 61, 19, 19, 37, 61, 31, 31, 19, 19, 43, 43, 19, 31, 37, 37, 31, 19, 37, 67, 43, 31, 61, 19, 67, 43, 61, 31, 19, 37, 73, 19, 31, 67, 37, 31, 19, 37, 97, 19, 31, 73, 19, 31, 43, 37, 31, 43, 37, 73, 43, 19, 19, 19, 73, 31, 31, 19, 19, 37, 43, 19, 31, 37, 37, 31, 43, 19, 19, 43, 73, 31, 31, 19, 37, 43, 43, 31, 19, 19, 103, 43, 31, 31, 19, 37, 43]

def c27 : List ℕ := [19, 31, 67, 37, 31, 19, 37, 67, 43, 31, 73, 37, 19, 43, 61, 73, 31, 79, 37, 19, 19, 67, 19, 31, 31, 19, 31, 19, 37, 31, 43, 31, 79, 37, 19, 19, 61, 73, 31, 31, 37, 37, 43, 43, 19, 73, 97, 19, 31, 19, 37, 31, 43, 31, 79, 37, 127, 43, 61, 139, 67, 61, 73, 61, 79, 19, 151, 19, 157, 31, 97, 19, 103, 37, 19, 31, 181, 19, 31, 43, 37, 19, 43, 37, 19, 19, 211, 37, 31, 31, 19, 19, 43, 43, 31, 19, 37, 19, 43, 31]

def c28 : List ℕ := [19, 31, 73, 37, 19, 43, 19, 67, 31, 19, 31, 19, 19, 31, 19, 31, 31, 37, 31, 43, 37, 97, 43, 61, 73, 19, 19, 67, 61, 31, 31, 19, 19, 43, 19, 19, 31, 37, 31, 31, 37, 37, 19, 43, 73, 61, 19, 67, 37, 61, 31, 67, 19, 73, 43, 19, 19, 97, 37, 31, 31, 19, 19, 43, 43, 19, 19, 37, 37, 19, 31, 37, 19, 31, 43, 19, 31, 19, 37, 19, 43, 31, 67, 31, 73, 37, 61, 43, 67, 19, 73, 19, 79, 31, 103, 31, 19, 37, 97, 43]

def c29 : List ℕ := [19, 19, 37, 61, 31, 19, 37, 19, 43, 31, 61, 31, 19, 37, 19, 43, 31, 67, 31, 61, 37, 61, 19, 67, 19, 73, 31, 79, 31, 19, 37, 97, 43, 31, 79, 37, 61, 43, 61, 163, 19, 127, 19, 61, 19, 67, 31, 73, 31, 79, 19, 151, 19, 157, 31, 97, 19, 19, 37, 109, 19, 19, 37, 37, 31, 31, 37, 19, 43, 43, 61, 31, 19, 37, 61, 43, 31, 19, 37, 19, 19, 31, 97, 31, 31, 19, 19, 43, 43, 19, 31, 37, 37, 31, 43, 19, 67, 43, 73, 31]

def c30 : List ℕ := [61, 37, 19, 43, 73, 67, 31, 19, 37, 61, 43, 31, 19, 37, 103, 43, 19, 103, 37, 109, 19, 19, 19, 67, 19, 31, 19, 19, 31, 43, 31, 19, 37, 37, 43, 19, 61, 19, 61, 31, 61, 19, 67, 37, 19, 19, 79, 37, 31, 31, 37, 37, 43, 43, 103, 61, 109, 67, 61, 61, 67, 67, 73, 73, 19, 19, 139, 97, 31, 31, 19, 37, 43, 43, 31, 109, 19, 19, 43, 61, 31, 31, 19, 37, 19, 43, 19, 157, 31, 151, 19, 61, 19, 67, 19, 73, 19, 79, 31, 181]

def c31 : List ℕ := [31, 127, 37, 97, 19, 19, 61, 19, 31, 31, 19, 31, 19, 37, 31, 43, 31, 139, 37, 61, 43, 19, 19, 67, 61, 31, 31, 37, 37, 43, 43, 97, 19, 97, 19, 61, 31, 67, 31, 19, 37, 19, 19, 31, 139, 31, 31, 19, 37, 43, 19, 31, 19, 37, 31, 19, 19, 67, 37, 31, 19, 19, 19, 43, 31, 31, 31, 37, 37, 43, 43, 19, 67, 73, 19, 19, 19, 37, 31, 31, 19, 37, 37, 43, 31, 19, 37, 67, 43, 31, 61, 19, 67, 43, 19, 31, 19, 19, 31, 19]

def c32 : List ℕ := [31, 31, 19, 31, 43, 37, 19, 43, 37, 19, 19, 19, 37, 31, 31, 19, 19, 19, 43, 19, 31, 31, 19, 31, 43, 37, 31, 43, 37, 19, 43, 61, 67, 31, 73, 37, 61, 19, 67, 79, 73, 19, 79, 37, 103, 31, 19, 37, 97, 43, 19, 61, 19, 67, 19, 61, 31, 67, 31, 19, 37, 79, 19, 31, 61, 37, 31, 43, 37, 103, 43, 19, 73, 61, 19, 19, 61, 37, 31, 19, 19, 37, 19, 31, 31, 37, 31, 43, 37, 61, 43, 67, 19, 61, 61, 19, 31, 73, 37, 19]

def c33 : List ℕ := [43, 37, 79, 31, 109, 37, 61, 19, 67, 61, 73, 31, 79, 37, 19, 43, 19, 73, 31, 79, 19, 19, 37, 67, 19, 31, 37, 37, 31, 19, 19, 19, 19, 31, 31, 31, 19, 37, 37, 43, 31, 19, 19, 61, 43, 31, 19, 37, 37, 19, 31, 19, 37, 31, 43, 31, 61, 37, 67, 43, 61, 79, 19, 61, 73, 19, 31, 19, 37, 19, 19, 19, 97, 31, 31, 31, 19, 37, 43, 43, 31, 61, 37, 61, 43, 61, 19, 67, 73, 73, 19, 79, 37, 97, 19, 19, 37, 19, 31, 31]

def c34 : List ℕ := [37, 19, 19, 37, 19, 19, 19, 19, 31, 31, 31, 19, 37, 37, 19, 19, 19, 37, 31, 31, 19, 37, 19, 43, 31, 61, 31, 67, 37, 61, 43, 67, 67, 73, 19, 19, 61, 19, 31, 31, 37, 31, 43, 37, 103, 43, 19, 19, 61, 61, 19, 31, 37, 37, 31, 19, 19, 19, 43, 31, 19, 31, 37, 37, 19, 43, 37, 79, 31, 61, 19, 19, 43, 67, 31, 31, 37, 19, 43, 19, 67, 19, 19, 31, 61, 31, 31, 37, 37, 19, 43, 61, 103, 31, 109, 19, 19, 43, 67, 19]

def c35 : List ℕ := [19, 37, 19, 31, 31, 37, 19, 43, 37, 61, 31, 67, 37, 61, 19, 67, 19, 73, 31, 79, 31, 19, 37, 103, 43, 19, 79, 37, 61, 31, 61, 37, 19, 43, 73, 19, 31, 19, 37, 19, 19, 31, 97, 31, 31, 19, 37, 43, 43, 19, 73, 37, 79, 31, 19, 37, 67, 43, 31, 19, 37, 67, 43, 31, 163, 37, 97, 43, 61, 79, 67, 97, 19, 61, 19, 67, 31, 73, 31, 19, 37, 127, 43, 31, 109, 37, 61, 43, 61, 109, 67, 157, 73, 61, 79, 67, 19, 73, 97, 79]

def c36 : List ℕ := [31, 19, 19, 151, 19, 19, 31, 19, 31, 31, 19, 19, 43, 37, 19, 31, 37, 19, 31, 43, 37, 31, 43, 37, 19, 19, 67, 67, 31, 31, 37, 19, 19, 43, 79, 19, 19, 19, 37, 19, 31, 31, 37, 31, 43, 37, 61, 43, 67, 61, 19, 61, 67, 61, 19, 67, 37, 73, 31, 79, 37, 19, 43, 97, 19, 31, 19]

lemma c0_ok : go 0 c0 = true := by decide +kernel

lemma c1_ok : go 100 c1 = true := by decide +kernel

lemma c2_ok : go 200 c2 = true := by decide +kernel

lemma c3_ok : go 300 c3 = true := by decide +kernel

lemma c4_ok : go 400 c4 = true := by decide +kernel

lemma c5_ok : go 500 c5 = true := by decide +kernel

lemma c6_ok : go 600 c6 = true := by decide +kernel

lemma c7_ok : go 700 c7 = true := by decide +kernel

lemma c8_ok : go 800 c8 = true := by decide +kernel

lemma c9_ok : go 900 c9 = true := by decide +kernel

lemma c10_ok : go 1000 c10 = true := by decide +kernel

lemma c11_ok : go 1100 c11 = true := by decide +kernel

lemma c12_ok : go 1200 c12 = true := by decide +kernel

lemma c13_ok : go 1300 c13 = true := by decide +kernel

lemma c14_ok : go 1400 c14 = true := by decide +kernel

lemma c15_ok : go 1500 c15 = true := by decide +kernel

lemma c16_ok : go 1600 c16 = true := by decide +kernel

lemma c17_ok : go 1700 c17 = true := by decide +kernel

lemma c18_ok : go 1800 c18 = true := by decide +kernel

lemma c19_ok : go 1900 c19 = true := by decide +kernel

lemma c20_ok : go 2000 c20 = true := by decide +kernel

lemma c21_ok : go 2100 c21 = true := by decide +kernel

lemma c22_ok : go 2200 c22 = true := by decide +kernel

lemma c23_ok : go 2300 c23 = true := by decide +kernel

lemma c24_ok : go 2400 c24 = true := by decide +kernel

lemma c25_ok : go 2500 c25 = true := by decide +kernel

lemma c26_ok : go 2600 c26 = true := by decide +kernel

lemma c27_ok : go 2700 c27 = true := by decide +kernel

lemma c28_ok : go 2800 c28 = true := by decide +kernel

lemma c29_ok : go 2900 c29 = true := by decide +kernel

lemma c30_ok : go 3000 c30 = true := by decide +kernel

lemma c31_ok : go 3100 c31 = true := by decide +kernel

lemma c32_ok : go 3200 c32 = true := by decide +kernel

lemma c33_ok : go 3300 c33 = true := by decide +kernel

lemma c34_ok : go 3400 c34 = true := by decide +kernel

lemma c35_ok : go 3500 c35 = true := by decide +kernel

lemma c36_ok : go 3600 c36 = true := by decide +kernel

lemma len0 : c0.length = 100 := rfl

lemma len1 : c1.length = 100 := rfl

lemma len2 : c2.length = 100 := rfl

lemma len3 : c3.length = 100 := rfl

lemma len4 : c4.length = 100 := rfl

lemma len5 : c5.length = 100 := rfl

lemma len6 : c6.length = 100 := rfl

lemma len7 : c7.length = 100 := rfl

lemma len8 : c8.length = 100 := rfl

lemma len9 : c9.length = 100 := rfl

lemma len10 : c10.length = 100 := rfl

lemma len11 : c11.length = 100 := rfl

lemma len12 : c12.length = 100 := rfl

lemma len13 : c13.length = 100 := rfl

lemma len14 : c14.length = 100 := rfl

lemma len15 : c15.length = 100 := rfl

lemma len16 : c16.length = 100 := rfl

lemma len17 : c17.length = 100 := rfl

lemma len18 : c18.length = 100 := rfl

lemma len19 : c19.length = 100 := rfl

lemma len20 : c20.length = 100 := rfl

lemma len21 : c21.length = 100 := rfl

lemma len22 : c22.length = 100 := rfl

lemma len23 : c23.length = 100 := rfl

lemma len24 : c24.length = 100 := rfl

lemma len25 : c25.length = 100 := rfl

lemma len26 : c26.length = 100 := rfl

lemma len27 : c27.length = 100 := rfl

lemma len28 : c28.length = 100 := rfl

lemma len29 : c29.length = 100 := rfl

lemma len30 : c30.length = 100 := rfl

lemma len31 : c31.length = 100 := rfl

lemma len32 : c32.length = 100 := rfl

lemma len33 : c33.length = 100 := rfl

lemma len34 : c34.length = 100 := rfl

lemma len35 : c35.length = 100 := rfl

lemma len36 : c36.length = 67 := rfl

lemma spec0 (j : ℕ) (hj : j < 100) :
    11 ≤ c0.getD j 0 ∧ c0.getD j 0 ≤ 211 ∧ c0.getD j 0 % 6 = 1 ∧
      Nat.gcd (c0.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (0 + j) - 2 * (c0.getD j 0)) Lp = 1 := by
  have h := go_spec c0 0 c0_ok j (by rw [len0]; exact hj)
  simpa using h

lemma spec1 (j : ℕ) (hj : j < 100) :
    11 ≤ c1.getD j 0 ∧ c1.getD j 0 ≤ 211 ∧ c1.getD j 0 % 6 = 1 ∧
      Nat.gcd (c1.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (100 + j) - 2 * (c1.getD j 0)) Lp = 1 := by
  have h := go_spec c1 100 c1_ok j (by rw [len1]; exact hj)
  simpa using h

lemma spec2 (j : ℕ) (hj : j < 100) :
    11 ≤ c2.getD j 0 ∧ c2.getD j 0 ≤ 211 ∧ c2.getD j 0 % 6 = 1 ∧
      Nat.gcd (c2.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (200 + j) - 2 * (c2.getD j 0)) Lp = 1 := by
  have h := go_spec c2 200 c2_ok j (by rw [len2]; exact hj)
  simpa using h

lemma spec3 (j : ℕ) (hj : j < 100) :
    11 ≤ c3.getD j 0 ∧ c3.getD j 0 ≤ 211 ∧ c3.getD j 0 % 6 = 1 ∧
      Nat.gcd (c3.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (300 + j) - 2 * (c3.getD j 0)) Lp = 1 := by
  have h := go_spec c3 300 c3_ok j (by rw [len3]; exact hj)
  simpa using h

lemma spec4 (j : ℕ) (hj : j < 100) :
    11 ≤ c4.getD j 0 ∧ c4.getD j 0 ≤ 211 ∧ c4.getD j 0 % 6 = 1 ∧
      Nat.gcd (c4.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (400 + j) - 2 * (c4.getD j 0)) Lp = 1 := by
  have h := go_spec c4 400 c4_ok j (by rw [len4]; exact hj)
  simpa using h

lemma spec5 (j : ℕ) (hj : j < 100) :
    11 ≤ c5.getD j 0 ∧ c5.getD j 0 ≤ 211 ∧ c5.getD j 0 % 6 = 1 ∧
      Nat.gcd (c5.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (500 + j) - 2 * (c5.getD j 0)) Lp = 1 := by
  have h := go_spec c5 500 c5_ok j (by rw [len5]; exact hj)
  simpa using h

lemma spec6 (j : ℕ) (hj : j < 100) :
    11 ≤ c6.getD j 0 ∧ c6.getD j 0 ≤ 211 ∧ c6.getD j 0 % 6 = 1 ∧
      Nat.gcd (c6.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (600 + j) - 2 * (c6.getD j 0)) Lp = 1 := by
  have h := go_spec c6 600 c6_ok j (by rw [len6]; exact hj)
  simpa using h

lemma spec7 (j : ℕ) (hj : j < 100) :
    11 ≤ c7.getD j 0 ∧ c7.getD j 0 ≤ 211 ∧ c7.getD j 0 % 6 = 1 ∧
      Nat.gcd (c7.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (700 + j) - 2 * (c7.getD j 0)) Lp = 1 := by
  have h := go_spec c7 700 c7_ok j (by rw [len7]; exact hj)
  simpa using h

lemma spec8 (j : ℕ) (hj : j < 100) :
    11 ≤ c8.getD j 0 ∧ c8.getD j 0 ≤ 211 ∧ c8.getD j 0 % 6 = 1 ∧
      Nat.gcd (c8.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (800 + j) - 2 * (c8.getD j 0)) Lp = 1 := by
  have h := go_spec c8 800 c8_ok j (by rw [len8]; exact hj)
  simpa using h

lemma spec9 (j : ℕ) (hj : j < 100) :
    11 ≤ c9.getD j 0 ∧ c9.getD j 0 ≤ 211 ∧ c9.getD j 0 % 6 = 1 ∧
      Nat.gcd (c9.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (900 + j) - 2 * (c9.getD j 0)) Lp = 1 := by
  have h := go_spec c9 900 c9_ok j (by rw [len9]; exact hj)
  simpa using h

lemma spec10 (j : ℕ) (hj : j < 100) :
    11 ≤ c10.getD j 0 ∧ c10.getD j 0 ≤ 211 ∧ c10.getD j 0 % 6 = 1 ∧
      Nat.gcd (c10.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1000 + j) - 2 * (c10.getD j 0)) Lp = 1 := by
  have h := go_spec c10 1000 c10_ok j (by rw [len10]; exact hj)
  simpa using h

lemma spec11 (j : ℕ) (hj : j < 100) :
    11 ≤ c11.getD j 0 ∧ c11.getD j 0 ≤ 211 ∧ c11.getD j 0 % 6 = 1 ∧
      Nat.gcd (c11.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1100 + j) - 2 * (c11.getD j 0)) Lp = 1 := by
  have h := go_spec c11 1100 c11_ok j (by rw [len11]; exact hj)
  simpa using h

lemma spec12 (j : ℕ) (hj : j < 100) :
    11 ≤ c12.getD j 0 ∧ c12.getD j 0 ≤ 211 ∧ c12.getD j 0 % 6 = 1 ∧
      Nat.gcd (c12.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1200 + j) - 2 * (c12.getD j 0)) Lp = 1 := by
  have h := go_spec c12 1200 c12_ok j (by rw [len12]; exact hj)
  simpa using h

lemma spec13 (j : ℕ) (hj : j < 100) :
    11 ≤ c13.getD j 0 ∧ c13.getD j 0 ≤ 211 ∧ c13.getD j 0 % 6 = 1 ∧
      Nat.gcd (c13.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1300 + j) - 2 * (c13.getD j 0)) Lp = 1 := by
  have h := go_spec c13 1300 c13_ok j (by rw [len13]; exact hj)
  simpa using h

lemma spec14 (j : ℕ) (hj : j < 100) :
    11 ≤ c14.getD j 0 ∧ c14.getD j 0 ≤ 211 ∧ c14.getD j 0 % 6 = 1 ∧
      Nat.gcd (c14.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1400 + j) - 2 * (c14.getD j 0)) Lp = 1 := by
  have h := go_spec c14 1400 c14_ok j (by rw [len14]; exact hj)
  simpa using h

lemma spec15 (j : ℕ) (hj : j < 100) :
    11 ≤ c15.getD j 0 ∧ c15.getD j 0 ≤ 211 ∧ c15.getD j 0 % 6 = 1 ∧
      Nat.gcd (c15.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1500 + j) - 2 * (c15.getD j 0)) Lp = 1 := by
  have h := go_spec c15 1500 c15_ok j (by rw [len15]; exact hj)
  simpa using h

lemma spec16 (j : ℕ) (hj : j < 100) :
    11 ≤ c16.getD j 0 ∧ c16.getD j 0 ≤ 211 ∧ c16.getD j 0 % 6 = 1 ∧
      Nat.gcd (c16.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1600 + j) - 2 * (c16.getD j 0)) Lp = 1 := by
  have h := go_spec c16 1600 c16_ok j (by rw [len16]; exact hj)
  simpa using h

lemma spec17 (j : ℕ) (hj : j < 100) :
    11 ≤ c17.getD j 0 ∧ c17.getD j 0 ≤ 211 ∧ c17.getD j 0 % 6 = 1 ∧
      Nat.gcd (c17.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1700 + j) - 2 * (c17.getD j 0)) Lp = 1 := by
  have h := go_spec c17 1700 c17_ok j (by rw [len17]; exact hj)
  simpa using h

lemma spec18 (j : ℕ) (hj : j < 100) :
    11 ≤ c18.getD j 0 ∧ c18.getD j 0 ≤ 211 ∧ c18.getD j 0 % 6 = 1 ∧
      Nat.gcd (c18.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1800 + j) - 2 * (c18.getD j 0)) Lp = 1 := by
  have h := go_spec c18 1800 c18_ok j (by rw [len18]; exact hj)
  simpa using h

lemma spec19 (j : ℕ) (hj : j < 100) :
    11 ≤ c19.getD j 0 ∧ c19.getD j 0 ≤ 211 ∧ c19.getD j 0 % 6 = 1 ∧
      Nat.gcd (c19.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (1900 + j) - 2 * (c19.getD j 0)) Lp = 1 := by
  have h := go_spec c19 1900 c19_ok j (by rw [len19]; exact hj)
  simpa using h

lemma spec20 (j : ℕ) (hj : j < 100) :
    11 ≤ c20.getD j 0 ∧ c20.getD j 0 ≤ 211 ∧ c20.getD j 0 % 6 = 1 ∧
      Nat.gcd (c20.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2000 + j) - 2 * (c20.getD j 0)) Lp = 1 := by
  have h := go_spec c20 2000 c20_ok j (by rw [len20]; exact hj)
  simpa using h

lemma spec21 (j : ℕ) (hj : j < 100) :
    11 ≤ c21.getD j 0 ∧ c21.getD j 0 ≤ 211 ∧ c21.getD j 0 % 6 = 1 ∧
      Nat.gcd (c21.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2100 + j) - 2 * (c21.getD j 0)) Lp = 1 := by
  have h := go_spec c21 2100 c21_ok j (by rw [len21]; exact hj)
  simpa using h

lemma spec22 (j : ℕ) (hj : j < 100) :
    11 ≤ c22.getD j 0 ∧ c22.getD j 0 ≤ 211 ∧ c22.getD j 0 % 6 = 1 ∧
      Nat.gcd (c22.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2200 + j) - 2 * (c22.getD j 0)) Lp = 1 := by
  have h := go_spec c22 2200 c22_ok j (by rw [len22]; exact hj)
  simpa using h

lemma spec23 (j : ℕ) (hj : j < 100) :
    11 ≤ c23.getD j 0 ∧ c23.getD j 0 ≤ 211 ∧ c23.getD j 0 % 6 = 1 ∧
      Nat.gcd (c23.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2300 + j) - 2 * (c23.getD j 0)) Lp = 1 := by
  have h := go_spec c23 2300 c23_ok j (by rw [len23]; exact hj)
  simpa using h

lemma spec24 (j : ℕ) (hj : j < 100) :
    11 ≤ c24.getD j 0 ∧ c24.getD j 0 ≤ 211 ∧ c24.getD j 0 % 6 = 1 ∧
      Nat.gcd (c24.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2400 + j) - 2 * (c24.getD j 0)) Lp = 1 := by
  have h := go_spec c24 2400 c24_ok j (by rw [len24]; exact hj)
  simpa using h

lemma spec25 (j : ℕ) (hj : j < 100) :
    11 ≤ c25.getD j 0 ∧ c25.getD j 0 ≤ 211 ∧ c25.getD j 0 % 6 = 1 ∧
      Nat.gcd (c25.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2500 + j) - 2 * (c25.getD j 0)) Lp = 1 := by
  have h := go_spec c25 2500 c25_ok j (by rw [len25]; exact hj)
  simpa using h

lemma spec26 (j : ℕ) (hj : j < 100) :
    11 ≤ c26.getD j 0 ∧ c26.getD j 0 ≤ 211 ∧ c26.getD j 0 % 6 = 1 ∧
      Nat.gcd (c26.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2600 + j) - 2 * (c26.getD j 0)) Lp = 1 := by
  have h := go_spec c26 2600 c26_ok j (by rw [len26]; exact hj)
  simpa using h

lemma spec27 (j : ℕ) (hj : j < 100) :
    11 ≤ c27.getD j 0 ∧ c27.getD j 0 ≤ 211 ∧ c27.getD j 0 % 6 = 1 ∧
      Nat.gcd (c27.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2700 + j) - 2 * (c27.getD j 0)) Lp = 1 := by
  have h := go_spec c27 2700 c27_ok j (by rw [len27]; exact hj)
  simpa using h

lemma spec28 (j : ℕ) (hj : j < 100) :
    11 ≤ c28.getD j 0 ∧ c28.getD j 0 ≤ 211 ∧ c28.getD j 0 % 6 = 1 ∧
      Nat.gcd (c28.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2800 + j) - 2 * (c28.getD j 0)) Lp = 1 := by
  have h := go_spec c28 2800 c28_ok j (by rw [len28]; exact hj)
  simpa using h

lemma spec29 (j : ℕ) (hj : j < 100) :
    11 ≤ c29.getD j 0 ∧ c29.getD j 0 ≤ 211 ∧ c29.getD j 0 % 6 = 1 ∧
      Nat.gcd (c29.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (2900 + j) - 2 * (c29.getD j 0)) Lp = 1 := by
  have h := go_spec c29 2900 c29_ok j (by rw [len29]; exact hj)
  simpa using h

lemma spec30 (j : ℕ) (hj : j < 100) :
    11 ≤ c30.getD j 0 ∧ c30.getD j 0 ≤ 211 ∧ c30.getD j 0 % 6 = 1 ∧
      Nat.gcd (c30.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3000 + j) - 2 * (c30.getD j 0)) Lp = 1 := by
  have h := go_spec c30 3000 c30_ok j (by rw [len30]; exact hj)
  simpa using h

lemma spec31 (j : ℕ) (hj : j < 100) :
    11 ≤ c31.getD j 0 ∧ c31.getD j 0 ≤ 211 ∧ c31.getD j 0 % 6 = 1 ∧
      Nat.gcd (c31.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3100 + j) - 2 * (c31.getD j 0)) Lp = 1 := by
  have h := go_spec c31 3100 c31_ok j (by rw [len31]; exact hj)
  simpa using h

lemma spec32 (j : ℕ) (hj : j < 100) :
    11 ≤ c32.getD j 0 ∧ c32.getD j 0 ≤ 211 ∧ c32.getD j 0 % 6 = 1 ∧
      Nat.gcd (c32.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3200 + j) - 2 * (c32.getD j 0)) Lp = 1 := by
  have h := go_spec c32 3200 c32_ok j (by rw [len32]; exact hj)
  simpa using h

lemma spec33 (j : ℕ) (hj : j < 100) :
    11 ≤ c33.getD j 0 ∧ c33.getD j 0 ≤ 211 ∧ c33.getD j 0 % 6 = 1 ∧
      Nat.gcd (c33.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3300 + j) - 2 * (c33.getD j 0)) Lp = 1 := by
  have h := go_spec c33 3300 c33_ok j (by rw [len33]; exact hj)
  simpa using h

lemma spec34 (j : ℕ) (hj : j < 100) :
    11 ≤ c34.getD j 0 ∧ c34.getD j 0 ≤ 211 ∧ c34.getD j 0 % 6 = 1 ∧
      Nat.gcd (c34.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3400 + j) - 2 * (c34.getD j 0)) Lp = 1 := by
  have h := go_spec c34 3400 c34_ok j (by rw [len34]; exact hj)
  simpa using h

lemma spec35 (j : ℕ) (hj : j < 100) :
    11 ≤ c35.getD j 0 ∧ c35.getD j 0 ≤ 211 ∧ c35.getD j 0 % 6 = 1 ∧
      Nat.gcd (c35.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3500 + j) - 2 * (c35.getD j 0)) Lp = 1 := by
  have h := go_spec c35 3500 c35_ok j (by rw [len35]; exact hj)
  simpa using h

lemma spec36 (j : ℕ) (hj : j < 67) :
    11 ≤ c36.getD j 0 ∧ c36.getD j 0 ≤ 211 ∧ c36.getD j 0 % 6 = 1 ∧
      Nat.gcd (c36.getD j 0) Lq = 1 ∧
      Nat.gcd (22005 + 6 * (3600 + j) - 2 * (c36.getD j 0)) Lp = 1 := by
  have h := go_spec c36 3600 c36_ok j (by rw [len36]; exact hj)
  simpa using h

lemma finish (n k b j q : ℕ) (hneq : n = 22005 + 6 * k) (hk : k = b + j) (hklt : k < 3667)
    (hmod : n % 6 = 3) (hq11 : 11 ≤ q) (hq211 : q ≤ 211) (hq6 : q % 6 = 1)
    (hgq : Nat.gcd q Lq = 1)
    (hgp : Nat.gcd (22005 + 6 * (b + j) - 2 * q) Lp = 1) :
    ∃ p q' : ℕ, p.Prime ∧ q'.Prime ∧ 11 ≤ p ∧ 11 ≤ q' ∧ p % 6 = q' % 6 ∧ p + 2 * q' = n := by
  have hkp : 22005 + 6 * k = 22005 + 6 * (b + j) := by rw [hk]
  have hpe : 22005 + 6 * k - 2 * q = 22005 + 6 * (b + j) - 2 * q := by rw [hkp]
  have hq2 : 2 ≤ q := by omega
  have hqprime : q.Prime := prime_of_gcd_Lq q hq2 (by omega) hgq
  have hp11 : 11 ≤ 22005 + 6 * k - 2 * q := by omega
  have hp2 : 2 ≤ 22005 + 6 * k - 2 * q := by omega
  have hple : 22005 + 6 * k - 2 * q ≤ 44521 := by omega
  have hpprime : (22005 + 6 * k - 2 * q).Prime :=
    prime_of_gcd_Lp _ hp2 hple (by rwa [hpe])
  have h2q : 2 * q ≤ 22005 + 6 * k := by omega
  refine ⟨22005 + 6 * k - 2 * q, q, hpprime, hqprime, hp11, hq11, ?_, by omega⟩
  omega

end Aux

theorem OMA.solution :
    OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod h4 h6 h10 h14 h3 h5 h7
  set k := (n - 22005) / 6 with hk
  have hklt : k < 3667 := by omega
  have hneq : n = 22005 + 6 * k := by omega
  obtain ⟨i, j, hi, hj, hkij⟩ : ∃ i j, i < 37 ∧ j < 100 ∧ k = 100 * i + j :=
    ⟨k / 100, k % 100, by omega, by omega, by omega⟩
  interval_cases i
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec0 j hj
    exact Aux.finish n k 0 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec1 j hj
    exact Aux.finish n k 100 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec2 j hj
    exact Aux.finish n k 200 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec3 j hj
    exact Aux.finish n k 300 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec4 j hj
    exact Aux.finish n k 400 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec5 j hj
    exact Aux.finish n k 500 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec6 j hj
    exact Aux.finish n k 600 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec7 j hj
    exact Aux.finish n k 700 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec8 j hj
    exact Aux.finish n k 800 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec9 j hj
    exact Aux.finish n k 900 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec10 j hj
    exact Aux.finish n k 1000 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec11 j hj
    exact Aux.finish n k 1100 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec12 j hj
    exact Aux.finish n k 1200 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec13 j hj
    exact Aux.finish n k 1300 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec14 j hj
    exact Aux.finish n k 1400 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec15 j hj
    exact Aux.finish n k 1500 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec16 j hj
    exact Aux.finish n k 1600 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec17 j hj
    exact Aux.finish n k 1700 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec18 j hj
    exact Aux.finish n k 1800 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec19 j hj
    exact Aux.finish n k 1900 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec20 j hj
    exact Aux.finish n k 2000 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec21 j hj
    exact Aux.finish n k 2100 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec22 j hj
    exact Aux.finish n k 2200 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec23 j hj
    exact Aux.finish n k 2300 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec24 j hj
    exact Aux.finish n k 2400 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec25 j hj
    exact Aux.finish n k 2500 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec26 j hj
    exact Aux.finish n k 2600 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec27 j hj
    exact Aux.finish n k 2700 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec28 j hj
    exact Aux.finish n k 2800 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec29 j hj
    exact Aux.finish n k 2900 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec30 j hj
    exact Aux.finish n k 3000 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec31 j hj
    exact Aux.finish n k 3100 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec32 j hj
    exact Aux.finish n k 3200 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec33 j hj
    exact Aux.finish n k 3300 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec34 j hj
    exact Aux.finish n k 3400 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec35 j hj
    exact Aux.finish n k 3500 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp
  · obtain ⟨hq11, hq211, hq6, hgq, hgp⟩ := Aux.spec36 j (by omega : j < 67)
    exact Aux.finish n k 3600 j _ hneq (by omega) hklt hmod hq11 hq211 hq6 hgq hgp

