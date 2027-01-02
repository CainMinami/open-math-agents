import OMAStatements.S_oeis_a263687_c2

-- Problem: oeis-a263687-c2

-- Upstream: open-math-agents statements/oeis-a263687-c2.lean (declaration OMA.S_oeis_a263687_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`Equiv.Perm.decomposeFin` gives the recursion for the number of cycles, hence
`∏_{i < n} (x + i) = ∑ σ, x ^ cycles σ` in any commutative ring. Evaluating it at `x = √2` in `ℤ√2`
gives the integer pair; the embeddings `√2 ↦ ±√2` give uniqueness and the closed forms.
-/

namespace OMA.P1

open OMA.S_oeis_a263687_c2 Equiv Equiv.Perm Real

private lemma key {α β : Type*} [Finite α] {σ : Perm α} {e : Perm β} (f : α → β)
    (h : ∀ x, e.SameCycle (f x) (f (σ x))) {x y : α} (hxy : σ.SameCycle x y) :
    e.SameCycle (f x) (f y) := by
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  rw [coe_pow]
  exact Function.Iterate.rec (fun z => e.SameCycle (f x) (f z)) .rfl (fun z hz => hz.trans (h z)) i

private lemma cycles_zero {n : ℕ} (e : Perm (Fin n)) :
    cycles (decomposeFin.symm (0, e)) = cycles e + 1 := by
  let σ := decomposeFin.symm (0, e)
  let p : Fin (n + 1) → Option (Quotient (SameCycle.setoid e)) := Fin.cases none fun u => some ⟦u⟧
  have h : ∀ w, SameCycle 1 (p w) (p (σ w)) := by
    refine Fin.cases (by simp [σ, p]) fun u => ?_
    simpa [σ, p] using Quotient.sound (s := SameCycle.setoid e) (sameCycle_apply_right.2 (.refl e u))
  rw [cycles, cycles, ← Finite.card_option]
  exact Nat.card_congr
    { toFun := Quotient.lift p fun _ _ hw => sameCycle_one.1 (key p h hw)
      invFun := fun o => o.elim ⟦0⟧ (Quotient.map Fin.succ fun _ _ =>
        key Fin.succ fun u => ⟨1, by simp⟩)
      left_inv := by
        rintro ⟨w⟩
        cases w using Fin.cases <;> rfl
      right_inv := by rintro (_ | ⟨⟨_⟩⟩) <;> rfl }

private lemma cycles_succ {n : ℕ} (a : Fin n) (e : Perm (Fin n)) :
    cycles (decomposeFin.symm (a.succ, e)) = cycles e := by
  let σ := decomposeFin.symm (a.succ, e)
  let p : Fin (n + 1) → Fin n := Fin.cases a id
  have hp : ∀ w, p (swap 0 a.succ w) = p w := fun w => by
    rw [swap_apply_def]
    split_ifs <;> simp [p, *]
  have h : ∀ w, e.SameCycle (p w) (p (σ w)) := by
    refine Fin.cases (by simp [σ, p, SameCycle.rfl]) fun u => ?_
    simp only [σ, decomposeFin_symm_apply_succ, hp]
    exact sameCycle_apply_right.2 (.refl e u)
  exact Nat.card_congr
    { toFun := Quotient.map p fun _ _ => key p h
      invFun := Quotient.map Fin.succ fun _ _ => key Fin.succ fun u => by
        by_cases he : e u = a
        · exact ⟨2, by simp [sq, he]⟩
        · exact ⟨1, by simp [swap_apply_of_ne_of_ne, he]⟩
      left_inv := Quotient.ind <|
        Fin.cases (Quotient.sound <| SameCycle.symm ⟨1, by simp [p]⟩) fun _ => rfl
      right_inv := Quotient.ind fun _ => rfl }

private lemma rising {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x + i) = ∑ σ : Perm (Fin n), x ^ cycles σ := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp [cycles_zero, cycles_succ, pow_succ', ← Finset.mul_sum]
    ring

theorem sol_aux : type_of% @OMA.S_oeis_a263687_c2.main := by
  intro n
  let z : ℤ√2 := ∏ i ∈ Finset.range n, (.sqrtd + i)
  let φ (r : ℝ) (hr : r * r = (2 : ℤ)) := Zsqrtd.lift ⟨r, hr⟩
  have hφ (r hr) : φ r hr z = ∏ i ∈ Finset.range n, (r + i) := by simp [φ, z, add_comm]
  have h2 : √2 * √2 = (2 : ℤ) := by simp
  have h3 : -√2 * -√2 = (2 : ℤ) := by simp
  have flip (y : ℝ) : (-1) ^ n * binom y n * n.factorial = ∏ i ∈ Finset.range n, (-y + i) := by
    have := Finset.prod_neg (s := .range n) fun i : ℕ => y - i
    simp [binom, mul_assoc, Nat.factorial_ne_zero, neg_add_eq_sub] at this ⊢
    exact this.symm
  refine ⟨z.re, z.im, fun u v => ?_, ?_, ?_⟩
  · rw [← hφ _ h2, eq_comm]
    exact ((Zsqrtd.lift_injective ⟨_, h2⟩ fun m h => Int.prime_two.not_isSquare ⟨m, h⟩).eq_iff
      (a := ⟨u, v⟩)).trans Zsqrtd.ext_iff
  · rw [mul_add, add_mul, flip, flip, neg_neg, ← hφ _ h2, ← hφ _ h3]
    simp [φ]
    ring
  · have hre : ∀ m ≤ n, (Zsqrtd.sqrtd (d := 2) ^ m).re =
        ∑ k ∈ Finset.range (n / 2 + 1), if m = 2 * k then 2 ^ k else 0 := fun m hm => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · rw [pow_mul, sq, Zsqrtd.dmuld, ← Int.cast_pow, Zsqrtd.re_intCast]
        simp
        omega
      · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega), pow_succ, pow_mul, sq, Zsqrtd.dmuld,
          ← Int.cast_pow, Zsqrtd.re_smul, Zsqrtd.re_sqrtd, mul_zero]
    calc z.re = ∑ σ : Perm (Fin n), (Zsqrtd.sqrtd (d := 2) ^ cycles σ).re := by
          simp only [z, rising]
          exact map_sum (AddMonoidHom.mk' Zsqrtd.re Zsqrtd.re_add) _ _
      _ = ∑ k ∈ Finset.range (n / 2 + 1), ∑ σ : Perm (Fin n), if cycles σ = 2 * k then 2 ^ k else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => hre _ <|
            (Nat.card_le_card_of_surjective _ Quot.mk_surjective).trans_eq (Nat.card_fin n)
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp at hk
          rw [Stirling1, ← mul_assoc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n - k, by omega⟩]
          simp [Finset.sum_ite]

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a263687_c2.main := OMA.P1.sol_aux
