import OMAReductions.R_arxiv_2303_09513_R1_H2_R1

-- Step arxiv-2303.09513.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2303.09513.R1.H2.R1
-- Credit: @zhoubobby
-- H1 := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → Squarefree (2*k) → k%4 = 3 →   (∀ p : ℕ, p.Prime → p ∣ k → p%3 ≠ 2) → RhombusPath (2*k)

/-!
Proof idea.
1. If no prime factor of `k` is `2 mod 3`, then `k = 9 (x^2 + x*y + y^2)` with `x, y` rational:
   primes `p ≡ 1 mod 3` via a cube root of unity mod `p` and Thue's pigeonhole, `3 = 1 + 1 + 1`,
   and the product identity of the norm form of `ℤ[ω]`.
2. Four rhombi (given by their two apexes, linear in `x, y`) have long diagonals whose sum is a
   lattice vector of squared length `2k`.
-/

namespace OMA.P_arxiv_2303_09513_R1_H2_R1_H1

lemma rep_of (k : ℕ) (hk : ∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 2) :
    ∃ x y : ℚ, 9 * (x ^ 2 + x * y + y ^ 2) = k := by
  induction k using induction_on_primes with
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1 / 3, 0, by norm_num⟩
  | prime_mul p a hp ih =>
    obtain ⟨x, y, hxy⟩ := ih fun q hq h => hk q hq (h.mul_left p)
    obtain ⟨u, v, huv⟩ : ∃ u v : ℚ, u ^ 2 + u * v + v ^ 2 = p := by
      by_cases h3 : p = 3
      · exact ⟨1, 1, by norm_num [h3]⟩
      have := hk p hp (dvd_mul_right p a)
      have := hp.eq_one_or_self_of_dvd 3
      have := Fact.mk hp
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3
        (by rw [ZMod.card_units]; omega)
      have hw := (IsPrimitiveRoot.coe_units_iff.2
        (hg ▸ IsPrimitiveRoot.orderOf g)).geom_sum_eq_zero (by decide)
      simp [Finset.sum_range_succ] at hw
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun q : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) => (q.1.1 - g * q.2.1 : ZMod p))
        (by simpa using Nat.lt_succ_sqrt p)
      have hm : (p.sqrt : ℤ) ^ 2 < p := mod_cast
        (Nat.sqrt_le' p).lt_of_ne fun h => hp.prime.not_isSquare (h ▸ IsSquare.sq _)
      obtain ⟨s, hs⟩ : ∃ s : ℤ, s = a.1 - c.1 := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = b.1 - d.1 := ⟨_, rfl⟩
      obtain ⟨n, hn⟩ : (p : ℤ) ∣ s ^ 2 + s * t + t ^ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [sub_eq_iff_eq_add] at heq
        push_cast [hs, ht, heq]
        linear_combination (b.1 - d.1 : ZMod p) ^ 2 * hw
      simp [Fin.ext_iff] at hne
      have hQ : 0 < s ^ 2 + s * t + t ^ 2 := by
        rcases (by omega : s ≠ 0 ∨ t ≠ 0) with h | h <;>
          nlinarith [sq_pos_of_ne_zero h, sq_nonneg (s + t)]
      have : 0 < n := pos_of_mul_pos_right (hn ▸ hQ) (by positivity)
      have : n < 3 := by
        by_contra! h
        nlinarith [sq_le_sq' (a := s) (b := p.sqrt) (by omega) (by omega),
          sq_le_sq' (a := t) (b := p.sqrt) (by omega) (by omega), sq_nonneg (s - t)]
      interval_cases n
      · exact ⟨s, t, by qify at hn; linear_combination hn⟩
      · have := hp.eq_two_or_odd
        rcases Int.even_or_odd' s, Int.even_or_odd' t with ⟨⟨i, rfl | rfl⟩, j, rfl | rfl⟩ <;>
          ring_nf at hn <;> omega
    exact ⟨u * x - v * y, u * y + v * x + v * y, by push_cast [← huv, ← hxy]; ring⟩

end OMA.P_arxiv_2303_09513_R1_H2_R1_H1

open OMA.P_arxiv_2303_09513_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2303_09513_R1_H2_R1.H1 := by
  intro k _ _ _ _ hk
  obtain ⟨u, v, h⟩ := rep_of k hk
  refine ⟨[(![-3*u-3*v, -3*u, 3*v], ![-3*u, 3*v, 3*u+3*v]),
    (![-3*u, 3*v, 3*u+3*v], ![3*v, 3*u+3*v, 3*u]),
    (![u, u-3*v, -4*u-3*v], ![u+v, 4*u+v, -u-4*v]),
    (![3*u-v, -3*u-4*v, v], ![4*u+3*v, u-3*v, -u])].map fun q => q.1 + q.2, List.forall_mem_map.2 fun q hq => ⟨q.1, q.2, ?_⟩, ?_⟩
  fin_cases hq <;> and_intros
  all_goals
    show _ + _ = _
    simp [← h]
    ring
