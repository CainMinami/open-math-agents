import OMAReductions.R_oeis_a293663_R1

/-!
Reduce proper circular primes to a covering question for words over
four digits. A word with at most one exceptional letter has every
permutation among its rotations. For any other word, the divisor
test for a rotation can be made on the original value and a prefix.
-/

namespace OMA.R_oeis_a293663_R1_H3_R1

open OMA.S_oeis_a293663

def H1 : Prop :=
  ∀ w : List ℕ, 2 ≤ w.length → (∀ d ∈ w, d < 10) →
    (∀ j : ℕ, (Nat.ofDigits 10 (w.rotate j)).Prime) →
    ∀ d ∈ w, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9

def H2 : Prop :=
  ∀ (w v : List ℕ) (a b t : ℕ),
    w.Perm (b :: List.replicate t a) → v.Perm w → ∃ j : ℕ, w.rotate j = v

def H3 : Prop :=
  ∀ (w : List ℕ) (j p : ℕ), (∀ d ∈ w, d ≠ 0) → j < w.length →
    1 < p → p.Coprime 10 → 10*p < 10^w.length →
    p ∣ Nat.ofDigits 10 w + (10^w.length - 1) * Nat.ofDigits 10 (w.take j) →
    ¬ (Nat.ofDigits 10 (w.rotate j)).Prime

def H4 : Prop :=
  ∃ M : ℕ, ∀ w : List ℕ, M < w.length →
    (∀ d ∈ w, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) →
    (∀ a b t : ℕ, ¬ w.Perm (b :: List.replicate t a)) →
    ∃ j < w.length, ∃ p : ℕ, 1 < p ∧ p.Coprime 10 ∧ 10*p < 10^w.length ∧
      p ∣ Nat.ofDigits 10 w + (10^w.length - 1) * Nat.ofDigits 10 (w.take j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a293663_R1.H3 := by
  intro digits perm cover bounds
  obtain ⟨M,hM⟩ := bounds
  apply (Set.finite_Iio (10 ^ (M+2) : ℕ)).subset
  rintro n ⟨hc, v, hv, hbad⟩
  let w := Nat.digits 10 n
  change n < 10^(M+2)
  by_cases h : w.length ≤ M+2
  · exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10) (m := n)).trans_le
      (Nat.pow_le_pow_right (by decide) h)
  have alpha := digits w (by omega) (fun _ hd => Nat.digits_lt_base (by decide) hd) hc
  have far (a b t : ℕ) (hw : w.Perm (b :: List.replicate t a)) : False := by
    obtain ⟨j,hj⟩ := perm w v a b t hw hv
    exact hbad (hj ▸ (show (Nat.ofDigits 10 (w.rotate j)).Prime from hc j))
  obtain ⟨j,hj,p,hp,hc10,hsmall,hd⟩ := hM w (by omega) alpha far
  have hn (d : ℕ) (hmem : d ∈ w) : d ≠ 0 := by
    have := alpha d hmem
    omega
  exact (cover w j p hn hj hp hc10 hsmall hd (hc j)).elim

end OMA.R_oeis_a293663_R1_H3_R1
