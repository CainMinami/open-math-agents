import OMAStatements.S_oeis_a252505_c2
open ArithmeticFunction OMA.S_oeis_a252505_c2 Finset

namespace A252505Proof

private def U (k : ℕ) : ℤ := if k % 4 ≤ 1 then 1 else 0
private def V (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 1 then -1 else 0
private def T (k : ℕ) : ℤ := ((k : ℤ) + 1) * (k + 2) / 2
private def S (k : ℕ) : ℤ := ↑(k / 2) + 1

private def Good (t s u v : ℤ) : Prop :=
  (u = 0 ∧ v = 0 ∨ u = 1 ∧ (v = 1 ∨ v = -1)) ∧
  ∃ x y z : ℤ, s = u + 2*x ∧ t = v + 2*x + 4*y ∧ v = u - 2*z

private lemma combine {t s u v a b c d : ℤ}
    (h : Good t s u v) (g : Good a b c d) : Good (t*a) (s*b) (u*c) (v*d) := by
  obtain ⟨hv,x,y,z,hs,ht,hv'⟩ := h
  obtain ⟨hd,i,j,k,hb,ha,hd'⟩ := g
  constructor
  · rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ <;>
      rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> norm_num
  · refine ⟨x*c+u*i+2*x*i, y*a+v*j+2*x*j-x*k-z*i, z*c+v*k, ?_, ?_, ?_⟩
    · rw [hs,hb]; ring
    · rw [ht,ha,hv',hd']; ring
    · rw [hv',hd']; ring

private lemma goodLocal (k : ℕ) : Good (T k) (S k) (U k) (V k) := by
  let q := k / 4
  have h : k = 4*q ∨ k = 4*q+1 ∨ k = 4*q+2 ∨ k = 4*q+3 := by dsimp [q]; omega
  rcases h with h|h|h|h <;> rw [h] <;> unfold Good T S U V
  · refine ⟨by split_ifs <;> omega, q, 2*(q:ℤ)^2+q, 0, by split_ifs <;> omega, ?_, by split_ifs <;> omega⟩
    split_ifs <;> push_cast <;> ring_nf <;> omega
  · refine ⟨by split_ifs <;> omega, q, 2*(q:ℤ)^2+2*q+1, 1, by split_ifs <;> omega, ?_, by split_ifs <;> omega⟩
    split_ifs <;> push_cast <;> ring_nf <;> omega
  · refine ⟨by split_ifs <;> omega, (q:ℤ)+1, 2*(q:ℤ)^2+3*q+1, 0, by split_ifs <;> omega, ?_, by split_ifs <;> omega⟩
    split_ifs <;> push_cast <;> ring_nf <;> omega
  · refine ⟨by split_ifs <;> omega, (q:ℤ)+1, 2*(q:ℤ)^2+4*q+2, 0, by split_ifs <;> omega, ?_, by split_ifs <;> omega⟩
    split_ifs <;> push_cast <;> ring_nf <;> omega

private lemma parity : a369255 + a369255 = eulerProd U + eulerProd V := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  have aux (l : Finset ℕ) :
      Good (∏ p ∈ l, T (n.factorization p)) (∏ p ∈ l, S (n.factorization p))
        (∏ p ∈ l, U (n.factorization p)) (∏ p ∈ l, V (n.factorization p)) := by
    induction l using Finset.induction_on with
    | empty => simp only [prod_empty]; exact ⟨Or.inr ⟨rfl, Or.inl rfl⟩,0,0,0,by norm_num⟩
    | @insert p l hp ih =>
      simp only [prod_insert hp]
      exact combine (goodLocal _) ih
  have h : Good (eulerProd T n) (eulerProd S n) (eulerProd U n) (eulerProd V n) := by
    simp only [eulerProd, coe_mk, if_neg hn, Finsupp.prod]
    exact aux _
  obtain ⟨h,x,y,z,hs,ht,hv⟩ := h
  change ((eulerProd T n + eulerProd S n) / 2 % 2) +
    ((eulerProd T n + eulerProd S n) / 2 % 2) = eulerProd U n + eulerProd V n
  omega

private lemma mult (f : ℕ → ℤ) : (eulerProd f).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [eulerProd], ?_⟩
  intro a b ha hb hab
  simp only [eulerProd, coe_mk, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb),
    Nat.factorization_mul_of_coprime hab]
  rw [Finsupp.prod_add_index_of_disjoint]
  exact hab.disjoint_primeFactors

private lemma pp {f : ℕ → ℤ} (hf : f 0 = 1) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    eulerProd f (p^k) = f k := by
  simp only [eulerProd, coe_mk, if_neg (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index hf

private def A (k : ℕ) : ℤ := ↑(min k 3) + 1

private lemma conv {f g : ℕ → ℤ} (hf : f 0 = 1) (hg : g 0 = 1)
    (period : ∀ j, f (4+j) = f j)
    (step : ∀ j, g (j+4) = 4*f 0 + 4*f 1 + g j)
    (zero2 : f 2 = 0) (zero3 : f 3 = 0)
    (base : ∀ j < 4, ∑ i ∈ range (j+1), f i * A (j-i) = g j) :
    eulerProd f * a252505 = eulerProd g := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((mult f).mul (mult A)) _ (mult g)).mpr
  intro p k hp
  change (eulerProd f * eulerProd A) (p^k) = _
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => eulerProd f x * eulerProd A y),
    Nat.sum_divisors_prime_pow hp, pp hg hp]
  trans ∑ i ∈ range (k+1), f i * A (k-i)
  · apply sum_congr rfl
    intro i hi
    rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos, pp hf hp,
      pp (f := A) (by decide) hp]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · exact base k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    rw [show 4+j+1 = 4+(j+1) by omega, sum_range_add]
    have tail : (∑ i ∈ range (j+1), f (4+i) * A (4+j-(4+i))) = g j := by
      simp only [period, Nat.add_sub_add_left]
      exact ih j (by omega)
    rw [tail, show 4+j = j+4 by omega, step]
    have h0 : A (j+4-0) = 4 := by unfold A; omega
    have h1 : A (j+4-1) = 4 := by unfold A; omega
    simp only [sum_range_succ, sum_range_zero, zero2, zero3, h0, h1]
    ring

private def B (k : ℕ) : ℤ := 2*k+1

private lemma forward : a369255 * a252505 = a018892 := by
  have hu : eulerProd U * a252505 = eulerProd B := by
    apply conv (by decide) (by decide) _ _ (by decide) (by decide)
    · intro j hj; interval_cases j <;> decide
    · intro j; unfold U; rw [Nat.add_comm, Nat.add_mod_right]
    · intro j; norm_num [B,U]; ring
  have hv : eulerProd V * a252505 = eulerProd (fun _ => 1) := by
    apply conv (by decide) (by decide) _ _ (by decide) (by decide)
    · intro j hj; interval_cases j <;> decide
    · intro j; unfold V; rw [Nat.add_comm, Nat.add_mod_right]
    · intro j; norm_num [V]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f * a252505) parity
  change (a369255 + a369255) * a252505 = (eulerProd U + eulerProd V) * a252505 at h
  rw [add_mul, add_mul, hu, hv] at h
  ext n
  by_cases hn : n = 0
  · simp [hn]
  have one : eulerProd (fun _ => 1) n = 1 := by simp [eulerProd, hn, Finsupp.prod]
  have odd : Odd (eulerProd B n) := by
    simp only [eulerProd, coe_mk, if_neg hn, Finsupp.prod]
    induction n.factorization.support using Finset.induction_on with
    | empty => simp
    | @insert p l hp ih =>
      rw [prod_insert hp]
      exact Odd.mul ⟨(n.factorization p : ℤ), rfl⟩ ih
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f n) h
  simp only [ArithmeticFunction.add_apply, one] at hh
  change _ = (eulerProd B n + 1) / 2
  obtain ⟨x,hx⟩ := odd
  omega

end A252505Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a252505_c2.main := by
  intro n _
  have hi : a369255 * a378214 = 1 := self_mul_dirichletInverse _ _
  have h : a252505 = a018892 * a378214 := by
    rw [← A252505Proof.forward, mul_comm a369255, mul_assoc, hi, mul_one]
  rw [h, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => a018892 x * a378214 y)]
