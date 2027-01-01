import OMAReductions.R_oeis_a054906_R2
import Mathlib

namespace OMA.R_oeis_a054906_R2_H4_R1

/-- The cofactor of the least prime is bounded by the cototient. -/
def H1 : Prop :=
  ∀ y : ℕ, 1 < y → ¬ y.Prime →
    ∃ q r : ℕ, q.Prime ∧ 1 < r ∧ q ≤ r.minFac ∧ y = q*r ∧ r ≤ y-y.totient

/-- The cototient and cofactor uniquely determine the missing prime. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → 1 < r → q ≤ r.minFac →
    let D := q*r-(q*r).totient
    let E := r-r.totient
    q = if D = r.minFac*E then r.minFac else (D-r.totient)/E

/-- Prime pairs for the finite list of candidate gaps attached to x. -/
def H3 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime →
    let D := x-x.totient
    ∀ r : ℕ, 1 < r → r ≤ D →
      let E := r-r.totient
      let q := if D = r.minFac*E then r.minFac else (D-r.totient)/E
      q.Prime → q ≤ r.minFac → x < q*r → ¬ x ∣ q*r → Even (q*r-x) →
        ∃ p < x, p.Prime ∧ (p+(q*r-x)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a054906_R2.H4 := by
  intro hfac hrec hpairs n x hn hx hc hy hnd _ _ _ he
  obtain ⟨q,r,hp,hr,hl,hqr,hb⟩ := hfac (x+2*n) (by omega) hy
  rw [he] at hb
  have eq := hrec q r hp hr hl
  dsimp only at eq
  rw [← hqr,he] at eq
  have h := hpairs x hx hc r hr hb
  dsimp only at h
  rw [← eq] at h
  have hd : q*r-x = 2*n := by omega
  have ht := h hp hl (by omega) (by rwa [←hqr]) (by rw [hd]; exact even_two_mul _)
  rwa [hd] at ht

end OMA.R_oeis_a054906_R2_H4_R1
