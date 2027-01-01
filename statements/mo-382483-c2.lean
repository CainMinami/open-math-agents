-- corrects: mo-382483
import Mathlib

/-!
# Monotonicity of the Dirichlet form and of the entropy production of a Markov chain
# (completing edition)

Source: https://mathoverflow.net/questions/382483
Credit: @pankajarm

The question: consider a continuous-time, irreducible Markov chain on a finite state space E with
jump rates R(x, y), reversible with respect to the measure π, started from an initial distribution
μ. Let μP_t be the distribution of the chain at time t and f_t = μP_t / π. With
D(√f) = ∑_{x,y} R(x,y) [√f(y) - √f(x)]² π(x) and the entropy production
E(f) = -∑_x f(x) (L log f)(x) π(x), where L g(x) = ∑_y R(x,y) [g(y) - g(x)], the question asks:
is D(√f_t) non-increasing in t? Is E(f_t) non-increasing in t?

What is formalized: `main` is the disjunction of the two claims exactly as asked, so that its
refutation answers both questions in the negative: neither D(√f_t) nor E(f_t) need be
non-increasing, even for reversible chains.

Reading (as in the parent). `stat` is π: positive, of total mass one, and in detailed balance
with the rates. Irreducible means that every state is reached from every other through jumps of
positive rate. `p t x` is the probability μP_t(x), given as a solution of the Kolmogorov forward
(master) equation `d/dt p t x = ∑ y, (p t y * R y x - p t x * R x y)` for `t ≥ 0`, started at the
probability distribution `p 0`. Non-increasing is read on `[0, ∞)`. The entropy production is
written as in the question, with `Real.log` of the density `p t x / stat x`; in the
second claim the initial law is assumed positive (`0 < p 0 x`) so that `log f_0` is defined.
That extra hypothesis weakens the claim, so refuting it is only stronger.

Earlier edition: the parent statement `mo-382483` (by @Aryan-Poonacha, PR #91298; proof by
@xor2k, PR #93128) states the Dirichlet-form claim, which its proof refutes, and lists the
entropy production question under "Asks left out". The parent's claim is kept word for word as
the first disjunct of `main`; its refutation is not new. Only the entropy production part is
new.

Scope: main answers both questions of the post (both answers are no). It does not address
conditions (such as being close to equilibrium) under which monotonicity holds.

Earlier work: Artemy's answer on the page (answer 389191) says the answer is not known in
general for reversible chains, and for non-reversible chains points to a counterexample for
E(f_t) in Polettini and Esposito, "Nonconvexity of the relative entropy for Markov dynamics: A
Fisher information approach", Phys. Rev. E (2013), who also prove that E(f_t) decreases for
reversible chains close to equilibrium. The reversible counterexample used here is the parent's
three-state chain and initial law; the entropy-production computation on it is ours. @jswiergo's
review issue #274875 rechecked the parent's Dirichlet-form counterexample numerically.
-/

namespace OMA.S_mo_382483_c2

theorem main :
    (∀ (S : Type) [Fintype S] (R : S → S → ℝ) (stat : S → ℝ) (p : ℝ → S → ℝ),
      (∀ x y, 0 ≤ R x y) →
      (∀ x y, Relation.ReflTransGen (fun i j => 0 < R i j) x y) →
      (∀ x, 0 < stat x) → ∑ x, stat x = 1 →
      (∀ x y, stat x * R x y = stat y * R y x) →
      (∀ x, 0 ≤ p 0 x) → ∑ x, p 0 x = 1 →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => p s x)
        (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t) →
      AntitoneOn
        (fun t => ∑ x, ∑ y, R x y * (√(p t y / stat y) - √(p t x / stat x)) ^ 2 * stat x)
        (Set.Ici 0)) ∨
    (∀ (S : Type) [Fintype S] (R : S → S → ℝ) (stat : S → ℝ) (p : ℝ → S → ℝ),
      (∀ x y, 0 ≤ R x y) →
      (∀ x y, Relation.ReflTransGen (fun i j => 0 < R i j) x y) →
      (∀ x, 0 < stat x) → ∑ x, stat x = 1 →
      (∀ x y, stat x * R x y = stat y * R y x) →
      (∀ x, 0 < p 0 x) → ∑ x, p 0 x = 1 →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => p s x)
        (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t) →
      AntitoneOn
        (fun t => -∑ x, (p t x / stat x) *
          (∑ y, R x y * (Real.log (p t y / stat y) - Real.log (p t x / stat x))) * stat x)
        (Set.Ici 0)) := by
  sorry

end OMA.S_mo_382483_c2
