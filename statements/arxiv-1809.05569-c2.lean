-- corrects: arxiv-1809.05569
import Mathlib

/-!
# Prime order automorphisms of generalized quadrangles: the dual case and the corollaries

Source: Santana F. Afton and Eric Swartz, *On prime order automorphisms of generalized
quadrangles*, arXiv:1809.05569 (2018), https://arxiv.org/abs/1809.05569 (Theorem 1.1,
Corollaries 1.3 and 1.4, and the line half of Theorem 1.6).
Credit: @pankajarm

The site's problem text for `arxiv-1809.05569` is the paper's abstract, with the sentence

  These results apply to numerous potential orders for which it is still unknown whether or not
  generalized quadrangles exist, showing that any examples would necessarily be somewhat
  asymmetric.

The abstract: if Q is a thick generalized quadrangle of order (s,t), where s > t and s+1 is
prime, and Q has an automorphism of order s+1, then
s ⌈⌈t^2/(s+1)⌉ (s+1)/t⌉ ≤ t(s+t), with a similar inequality holding in the dual case when
t > s, t+1 is prime, and Q has an automorphism of order t+1. In particular, if s+1 is prime and
there exists a natural number n such that t^2/(n+1) + t ≤ s+1 < t^2/n, then a thick generalized
quadrangle Q cannot have an automorphism of order s+1, and hence the automorphism group of Q
cannot be transitive on points. [...] Finally, the automorphism group of a potential generalized
quadrangle of order (4,12) must necessarily be intransitive on both points and lines.

Earlier edition. The edition `arxiv-1809.05569` (statement by max-otc, pull request 69628 of
lefttosolve2/open-math-agents, merged 2026-11-29; the proof on main came from the proof pull
requests 86154 by rodolfoquint, merged 2026-11-29, and 171263 by hafidh561, merged 2026-12-02)
states the first inequality (Theorem 1.1) and says that the dual case and the later corollaries
(the condition with n, and non-transitivity) are not stated. The "asymmetric" sentence of the
site text is about exactly these corollaries. This edition completes it. `main` has five parts:
1. the earlier edition's `main` word for word (Theorem 1.1; its proof is reused with credit);
2. the dual case (the inequality of Corollary 1.3): if t > s ≥ 2, t+1 is prime and Q has an
   automorphism of order t+1, then t ⌈⌈s^2/(t+1)⌉ (t+1)/s⌉ ≤ s(s+t);
3. Corollary 1.4, first half: if s, t ≥ 2, s+1 is prime and t^2/(n+1) + t ≤ s+1 < t^2/n for some
   natural number n, then Q has no automorphism of order s+1;
4. Corollary 1.4, second half: under the same conditions, if Q has a point, its automorphism
   group is not transitive on points;
5. the line half of Theorem 1.6: if Q has order (4,12) and a line, its automorphism group is not
   transitive on lines.

Conventions, as in the earlier edition (the definition `IsGQ` is copied word for word): a GQ is a
point type, a line type and an incidence relation; thick means s ≥ 2 and t ≥ 2; an automorphism
is a pair of permutations of points and lines preserving incidence in both directions, and its
order is `orderOf` in the product group. The automorphism group is transitive on points when any
point can be sent to any other by an automorphism (likewise for lines). Ceilings and the
condition with n are computed in ℚ (for n = 0 the condition s+1 < t^2/0 = 0 is false, so n = 0
never applies). The hypotheses "Q has a point" and "Q has a line" exclude the empty incidence
structure, which satisfies the four axioms of `IsGQ` vacuously.

Scope: `main` states Theorem 1.1, the dual inequality, Corollary 1.4 (both halves) and the
line-intransitivity of a GQ of order (4,12). It does not state the point-intransitivity of a GQ
of order (4,12) (the other half of Theorem 1.6, which the paper proves with further theory), nor
Corollaries 1.2, 1.3 as separately stated, nor 1.5, and it does not decide whether any of these
quadrangles exists.

Earlier work:
- Afton and Swartz (2018) prove all of these statements; parts 2 to 5 are derived here from
  Theorem 1.1 as in their Section 5 (duality; ⌈t^2/(s+1)⌉ = n+1 under the condition with n;
  s+1 divides the number (s+1)(st+1) of points, resp. t+1 = 13 divides the number of lines, and
  Cauchy's theorem gives an automorphism of that prime order).
- max-otc (statement, PR 69628); rodolfoquint (PR 86154) and hafidh561 (PR 171263) for the
  proof of part 1, which is reused here.
- Dylan Plummer and Anton Kovaľ, *There is no generalized quadrangle of order (4,12)*, note
  dated 17 December 2026 (github.com/dylan-plummer/gq412), claim that no GQ of order (4,12) or
  (12,4) exists. If that is right, part 5 holds vacuously; it is stated here because the paper's
  abstract states it, and its proof here does not use that note.
- We found no earlier Lean statement of parts 2 to 5 (code search, 2027-01-01). We claim only the
  Lean 4 formulation and proof of parts 2 to 5.
-/

namespace OMA.S_arxiv_1809_05569_c2

/-- `IsGQ s t I`: the incidence relation `I` between points and lines is a generalized quadrangle of order (s,t). -/
def IsGQ (s t : ℕ) {P L : Type} (I : P → L → Prop) : Prop :=
  (∀ l : L, {p : P | I p l}.ncard = s + 1) ∧
  (∀ p : P, {l : L | I p l}.ncard = t + 1) ∧
  (∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m) ∧
  (∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m : L, I p m ∧ I q m)

theorem main :
    (∀ (s t : ℕ), t < s → 2 ≤ t → (s + 1).Prime →
      ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsGQ s t I →
      ∀ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
        (∀ p l, I (σ p) (τ l) ↔ I p l) → orderOf (σ, τ) = s + 1 →
        s * ⌈(⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))⌉₊ ≤ t * (s + t)) ∧
    (∀ (s t : ℕ), s < t → 2 ≤ s → (t + 1).Prime →
      ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsGQ s t I →
      ∀ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
        (∀ p l, I (σ p) (τ l) ↔ I p l) → orderOf (σ, τ) = t + 1 →
        t * ⌈(⌈((s : ℚ) ^ 2) / ((t : ℚ) + 1)⌉ : ℚ) * (((t : ℚ) + 1) / (s : ℚ))⌉₊ ≤ s * (s + t)) ∧
    (∀ (s t n : ℕ), 2 ≤ s → 2 ≤ t → (s + 1).Prime →
      (t : ℚ) ^ 2 / ((n : ℚ) + 1) + t ≤ (s : ℚ) + 1 → (s : ℚ) + 1 < (t : ℚ) ^ 2 / (n : ℚ) →
      ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsGQ s t I →
      ∀ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
        (∀ p l, I (σ p) (τ l) ↔ I p l) → orderOf (σ, τ) ≠ s + 1) ∧
    (∀ (s t n : ℕ), 2 ≤ s → 2 ≤ t → (s + 1).Prime →
      (t : ℚ) ^ 2 / ((n : ℚ) + 1) + t ≤ (s : ℚ) + 1 → (s : ℚ) + 1 < (t : ℚ) ^ 2 / (n : ℚ) →
      ∀ (P L : Type) [Finite P] [Finite L] [Nonempty P] (I : P → L → Prop), IsGQ s t I →
      ¬ ∀ p q : P, ∃ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
        (∀ x l, I (σ x) (τ l) ↔ I x l) ∧ σ p = q) ∧
    (∀ (P L : Type) [Finite P] [Finite L] [Nonempty L] (I : P → L → Prop), IsGQ 4 12 I →
      ¬ ∀ l m : L, ∃ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
        (∀ x k, I (σ x) (τ k) ↔ I x k) ∧ τ l = m) := by
  sorry

end OMA.S_arxiv_1809_05569_c2
