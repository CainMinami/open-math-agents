import OMAReductions.R_oeis_a054906_R2
import Mathlib
namespace OMA.R_oeis_a054906_R2_H3_R1
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime →
    (∑ d ∈ (q*r).properDivisors, d) = if q = r then 1+q else 1+q+r

def H2 : Prop :=
  ∀ y : ℕ, 1 < y → ¬ y.Prime →
    let D := (∑ d ∈ y.properDivisors, d)-1
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ y = q*r) ∨
      (y^2 ≤ D^3 ∧ (Even y → y ≤ 2*D))

/-- The semiprime case reduces to one variable q for each fixed x. -/
def H3 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime →
    let D := (∑ d ∈ x.properDivisors, d)-1
    ∀ q : ℕ, q.Prime →
      let r := if q = D then q else D-q
      q ≤ r → r.Prime → x < q*r → Even (q*r-x) →
        ∃ p < x, p.Prime ∧ (p+(q*r-x)).Prime

/-- A short prime-pair estimate, without an equal aliquot sum hypothesis. -/
def H4 : Prop :=
  ∀ n x : ℕ, 0 < n → 1 < x → ¬ x.Prime →
    let D := (∑ d ∈ x.properDivisors, d)-1
    (x+2*n)^2 ≤ D^3 → (Even x → x+2*n ≤ 2*D) →
      ∃ p < x, p.Prime ∧ (p+2*n).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a054906_R2.H3 := by
  intro hs hfac hpairs hshort n x hn hx hc hy _ _ _ _ he
  let D := (∑ d ∈ x.properDivisors, d)-1
  rcases hfac (x+2*n) (by omega) hy with ⟨q,r,hq,hr,hle,hqr⟩|⟨hb,heven⟩
  · have hh := hs q r hq hr
    rw [← hqr,he] at hh
    have eq : (if q = D then q else D-q) = r := by
      unfold D
      have := hr.one_lt
      split at hh <;> split <;> omega
    have hv := hpairs x hx hc q hq
    dsimp only [D] at eq
    dsimp only at hv
    rw [eq] at hv
    have hd : q*r-x = 2*n := by omega
    have hp := hv hle hr (by omega) (by rw [hd];exact even_two_mul _)
    rwa [hd] at hp
  · rw [he] at hb heven
    exact hshort n x hn hx hc hb (fun h => heven (h.add (even_two_mul _)))

end OMA.R_oeis_a054906_R2_H3_R1
