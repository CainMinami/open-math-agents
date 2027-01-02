-- corrects: arxiv-2510.11015
import Mathlib

/-!
An interpretable universal bound for multiserver queues via a leave-one-out technique, https://arxiv.org/abs/2510.11015
Yige Hong

Question: Li and Goldberg proved a bound of order 1/(1 - rho) for the mean steady state queue length of the GI/GI/n
queue, for every load rho < 1 and every n, with astronomically large constants; "they conjecture that a far simpler
bound holds".

Partial answer: the Markovian case M/M/n, for every number n >= 1 of servers and every load rho < 1. With arrival rate lam
and service rate mu per server, rho = lam / (n mu), we prove that the number-in-system chain has exactly one stationary
distribution p, that the mean number of waiting jobs is finite and equals P(all servers busy) * rho / (1 - rho), and
hence that it is at most rho / (1 - rho), so below 1 / (1 - rho) with constant one.

What stays open: general renewal arrivals and general service times.

Model: `Stat n lam mu p` says p is a probability vector on the natural numbers solving the global balance equations of the
birth and death chain with birth rate lam and death rate mu * min k n in state k. The number of waiting jobs in state k
is k - n (truncated subtraction). The parent stated a pathwise comparison lemma, not a bound for the queue length.
This case is the classical Erlang C computation; the paper proves a bound 1/(1 - rho) for a wider class of M/GI/n queues.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2510_11015_c2

/-- Stationary distributions of the number of jobs in an M/M/n queue: global balance, in every state `k`. -/
def Stat (n : ℕ) (lam mu : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
    lam * p 0 = mu * (min 1 n : ℕ) * p 1 ∧
    ∀ k, (lam + mu * (min (k + 1) n : ℕ)) * p (k + 1) = lam * p k + mu * (min (k + 2) n : ℕ) * p (k + 2)

theorem main : ∀ (n : ℕ) (lam mu : ℝ), 1 ≤ n → 0 < lam → 0 < mu → lam / (n * mu) < 1 →
    (∃! p, Stat n lam mu p) ∧
    ∀ p, Stat n lam mu p →
      HasSum (fun k => ((k - n : ℕ) : ℝ) * p k) ((∑' k, p (n + k)) * ((lam / (n * mu)) / (1 - lam / (n * mu)))) ∧
      ∑' k, ((k - n : ℕ) : ℝ) * p k ≤ (lam / (n * mu)) / (1 - lam / (n * mu)) ∧
      ∑' k, ((k - n : ℕ) : ℝ) * p k < 1 / (1 - lam / (n * mu)) := by sorry

end OMA.S_arxiv_2510_11015_c2
