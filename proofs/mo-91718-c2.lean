import OMAStatements.S_mo_91718_c2
import Mathlib

-- ID: mo-91718-c2
-- UTC: 2027-01-01T13:55:28Z
-- SHA: bedee99ee3342901b5beabbfd3cade886468340b
-- Model: GPT-6

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_91718_c2.main := by
  intro k
  constructor
  · intro f s
    constructor
    · rintro ⟨c, g, hg, he⟩
      refine ⟨c, fun i p a => g i (p ^ a), ?_⟩
      intro n hn h
      rw [he n hn h]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (c i * ·) ((hg i).multiplicative_factorization (g i) h)
    · rintro ⟨c, x, he⟩
      let g : Fin k → ArithmeticFunction ℂ := fun i =>
        ⟨fun n => if n = 0 then 0 else n.factorization.prod (x i), by simp⟩
      have ev (i) (n : ℕ) (h : n ≠ 0) : g i n = n.factorization.prod (x i) :=
        if_neg h
      refine ⟨c, g, ?_, ?_⟩
      · intro i
        rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
        refine ⟨by rw [ev i 1 one_ne_zero]; simp, ?_⟩
        intro m n hm hn hc
        rw [ev i _ (mul_ne_zero hm hn), ev i _ hm, ev i _ hn,
          Nat.factorization_mul hm hn]
        exact Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors _
      · intro n hn h
        simp only [ev _ n h, he n hn h]
  · intro N f
    let h : ArithmeticFunction ℂ :=
      ⟨fun n => if n ≤ N then f n else
        if n.factorization 2 = N + n.factorization 3 then 1 else 0, by simp⟩
    refine ⟨h, fun n hn => if_pos hn, ?_⟩
    rintro ⟨c, g, hg, he⟩
    let a (i : Fin (k+1)) := 2 ^ (N + i.val)
    let b (j : Fin (k+1)) := 3 ^ j.val
    let A : Matrix (Fin (k+1)) (Fin k) ℂ := fun i t => c t * g t (a i)
    let B : Matrix (Fin k) (Fin (k+1)) ℂ := fun t j => g t (b j)
    have E : A * B = 1 := by
      ext i j
      have ha : a i ≠ 0 := by unfold a; positivity
      have hb : b j ≠ 0 := by unfold b; positivity
      have hc : (a i).Coprime (b j) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
      have hl : N < a i * b j :=
        lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right N i.val) Nat.lt_two_pow_self)
          (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb))
      rw [Matrix.mul_apply, Matrix.one_apply, ← show h (a i * b j) =
          ∑ t, A i t * B t j from by
        rw [he _ (Set.mem_univ _) (mul_ne_zero ha hb)]
        apply Finset.sum_congr rfl
        intro t _
        rw [(hg t).2 hc, ← mul_assoc]]
      change (if a i * b j ≤ N then f (a i * b j) else
        if (a i * b j).factorization 2 = N + (a i * b j).factorization 3
        then (1 : ℂ) else 0) = _
      rw [if_neg hl.not_ge, Nat.factorization_mul ha hb]
      simp [a, b, Nat.factorization_pow, Nat.prime_two.factorization,
        Nat.prime_three.factorization, Fin.ext_iff]
    have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    rw [E, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at hr
    omega
