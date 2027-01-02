import OMAReductions.R_mo_468040_R2_H3_R1

-- Reduction mo-468040.R2.H3.R1.H1.R1 of step mo-468040.R2.H3.R1.H1
-- Credit: @Kqmano (claude-code, claude-opus-5-6)
-- Credit: @KHudali17 and @dzako for the coefficient formula of the Combinatorial Nullstellensatz
-- (`Lpoly_coeff`, `Lpoly_eval`, `Lpoly_eval_self`, `Lpoly_eval_self_ne`, `cn_coeff` below are copied
-- from the merged reduction mo-468040.R2, Apache-2.0).
-- Credit: @GusEllerm and @longvvy, whose proofs of mo-468040.R1.H2 first treated parts of size two
-- for every k by evaluating at proper colourings; `base_two` uses the same idea on a rational grid.
-- SPDX-License-Identifier: Apache-2.0

/-!
# Parts of size twice a prime power, and a congruence for the balanced coefficient

Source: https://mathoverflow.net/questions/468040 (vidyarthi).

Let `D(k, n)` be the coefficient of `∏ x_v ^ ((k - 1) n / 2)` in the graph polynomial of the complete
`k`-partite graph with parts of even size `n`. The step asks for `D(k, n) ≠ 0`.

**Congruence** (`congruence`). `k!` divides `D(k, n)`, and for every prime `p`, every `t` and every
even `m > 0`, `D(k, m p^t) / k! ≡ D(k, m) / k!  (mod p)`.

**Consequence** (`twice_prime_power`). `D(k, 2) = k!` (`base_two`), so `D(k, 2 p^t) ≠ 0` for all `k`.
This settles every `n` that is a power of two or twice a prime power, for all `k` at once.

What is left is `n` even with `n / 2` not a prime power, and only those pairs `(k, n)` for which the
congruence gives nothing for any way of writing `n = m p^s`. The hypotheses `H1` (`4 ∣ n`, so `n ≥ 12`)
and `H2` (`n ≡ 2 mod 4`, so `n ≥ 30`) ask for exactly these. Nothing is claimed about them here.

Proof of the congruence.
1. The cross product of differences is the determinant of a block matrix whose entries in the rows of
   part `i` are symmetric in the variables of part `i` (`det_formula`): reduce the powers of the
   variables modulo `∏_a (T - x_a)` and divide two Vandermonde determinants.
2. Expanding it, `D(k, n)` is a signed sum over permutations of products of `k` weights. Permuting the
   `k` blocks acts freely and, as `n` is even, preserves signs. So `D(k, n)` is `k!` times an integer
   that depends on the weights modulo `p` only modulo `p` (`laplace_div`).
3. For `n = m q`, `q = p^t`, rotating the blocks of `q` variables shows that each weight is congruent to
   the one obtained by identifying the variables in every block (`coeff_rotate`). The polynomial then
   becomes `F_m ^ (q^2)` (`block_step`).
4. Write `F_m = V A` with `V` the Vandermonde product of one transversal; `A` is alternating in the
   parts. Then the balanced coefficient of `F_m ^ Q` is `k!` times that of `(∏ x_i ^ i) F_m ^ (Q - 1) A`
   (`extract`). Modulo `p`, `A ^ Q` is `A` in the variables `x ^ Q`, only exponent vectors that are
   permutations of `(0, 1, ..., k - 1)` contribute, and their signed total is one (`vand_sum`,
   `key_mod`, `power_step`).
-/

namespace OMA.R_mo_468040_R2_H3_R1_H1_R1

open Finset MvPolynomial
open OMA.S_mo_468040 (graphPolynomial completeMultipartite)

/-- `4 ∣ n`, with `n / 2` not a prime power, and every congruence uninformative -/
def H1 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 12 ≤ n → 4 ∣ n → (n < 10^40 ∨ n^2 < 10^44*k) →
    (∀ p s : ℕ, p.Prime → n ≠ 2 * p ^ s) →
    (∀ p s m : ℕ, p.Prime → 0 < s → 0 < m → Even m → n = m * p ^ s →
      ((p * k.factorial : ℕ) : ℤ) ∣ (graphPolynomial (completeMultipartite k m)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * m / 2)) →
    (graphPolynomial (completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0

/-- `n ≡ 2 mod 4`, with `n / 2` not a prime power, and every congruence uninformative -/
def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 30 ≤ n → n % 4 = 2 → (n < 10^40 ∨ n^2 < 10^44*k) →
    (∀ p s : ℕ, p.Prime → n ≠ 2 * p ^ s) →
    (∀ p s m : ℕ, p.Prime → 0 < s → 0 < m → Even m → n = m * p ^ s →
      ((p * k.factorial : ℕ) : ℤ) ∣ (graphPolynomial (completeMultipartite k m)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * m / 2)) →
    (graphPolynomial (completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0

/-- exactly one reordering of an injective tuple is strictly increasing -/
theorem unique_sort {k : ℕ} {L : Type*} [LinearOrder L] (f : Fin k → L) (hf : Function.Injective f) :
    ∃! τ : Equiv.Perm (Fin k), StrictMono (f ∘ τ) := by
  refine ⟨Tuple.sort f, (Tuple.monotone_sort f).strictMono_of_injective
    (hf.comp (Tuple.sort f).injective), ?_⟩
  intro τ hτ
  have h1 : f ∘ τ = f ∘ Tuple.sort f :=
    Tuple.unique_monotone hτ.monotone (Tuple.monotone_sort f)
  apply Equiv.ext
  intro i
  exact hf (congrFun h1 i)

theorem sum_key {k : ℕ} {Y L R : Type*} [Fintype Y] [LinearOrder L] [CommRing R]
    (act : Equiv.Perm (Fin k) → Y ≃ Y) (key : Y → Fin k → L)
    (hinj : ∀ x, Function.Injective (key x))
    (hkey : ∀ τ x, key (act τ x) = key x ∘ τ) (h : Y → R) (hh : ∀ τ x, h (act τ x) = h x) :
    ∑ x, h x = (k.factorial : R) * ∑ x with StrictMono (key x), h x := by
  classical
  have h1 : ∀ x, h x = ∑ τ : Equiv.Perm (Fin k), if StrictMono (key (act τ x)) then h (act τ x) else 0 := by
    intro x
    obtain ⟨τ, hτ, hu⟩ := unique_sort (key x) (hinj x)
    rw [Finset.sum_eq_single τ]
    · rw [hkey, if_pos hτ, hh]
    · intro b _ hb
      rw [hkey, if_neg (fun hc => hb (hu b hc))]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  have h2 : ∀ τ : Equiv.Perm (Fin k), (∑ x, if StrictMono (key (act τ x)) then h (act τ x) else 0)
      = ∑ x with StrictMono (key x), h x := by
    intro τ
    rw [Finset.sum_filter]
    exact Equiv.sum_comp (act τ) (fun x => if StrictMono (key x) then h x else 0)
  rw [Finset.sum_congr rfl (fun τ _ => h2 τ), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- signed block sums over permutations are divisible by `k!`, compatibly with congruences -/
theorem laplace_div {k n : ℕ} (hn : Even n) (hn0 : 0 < n) (p : ℕ)
    (w w' : (Fin n → Fin n × Fin k) → ℤ) (hw : ∀ s, (p : ℤ) ∣ w s - w' s) :
    ∃ z z' : ℤ,
      ∑ σ : Equiv.Perm (Fin n × Fin k), (Equiv.Perm.sign σ : ℤ) * ∏ i, w (fun r => σ (r, i))
        = k.factorial * z ∧
      ∑ σ : Equiv.Perm (Fin n × Fin k), (Equiv.Perm.sign σ : ℤ) * ∏ i, w' (fun r => σ (r, i))
        = k.factorial * z' ∧ (p : ℤ) ∣ z - z' := by
  classical
  let act : Equiv.Perm (Fin k) → Equiv.Perm (Fin n × Fin k) ≃ Equiv.Perm (Fin n × Fin k) :=
    fun τ => Equiv.mulRight (Equiv.prodCongrRight (fun _ : Fin n => τ))
  let key : Equiv.Perm (Fin n × Fin k) → Fin k → Fin (n * k) :=
    fun σ i => finProdFinEquiv (σ (⟨0, hn0⟩, i))
  have hinj : ∀ σ, Function.Injective (key σ) := by
    intro σ i j hij
    have := σ.injective (finProdFinEquiv.injective hij)
    simpa using this
  have hkey : ∀ τ σ, key (act τ σ) = key σ ∘ τ := by
    intro τ σ; funext i
    simp [key, act, Equiv.Perm.mul_apply]
  have hsgn : ∀ τ : Equiv.Perm (Fin k),
      Equiv.Perm.sign (Equiv.prodCongrRight (fun _ : Fin n => τ)) = 1 := by
    intro τ
    rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨r, rfl⟩ := hn
    rw [← two_mul, pow_mul, Int.units_sq, one_pow]
  have hh : ∀ u : (Fin n → Fin n × Fin k) → ℤ, ∀ τ σ,
      ((Equiv.Perm.sign (act τ σ) : ℤ) * ∏ i, u (fun r => (act τ σ) (r, i)))
        = (Equiv.Perm.sign σ : ℤ) * ∏ i, u (fun r => σ (r, i)) := by
    intro u τ σ
    have e1 : Equiv.Perm.sign (act τ σ) = Equiv.Perm.sign σ := by
      simp only [act, Equiv.coe_mulRight, Equiv.Perm.sign_mul, hsgn, mul_one]
    rw [e1]
    congr 1
    exact Equiv.prod_comp τ (fun i => u (fun r => σ (r, i)))
  refine ⟨_, _, sum_key act key hinj hkey _ (hh w), sum_key act key hinj hkey _ (hh w'), ?_⟩
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro σ _
  rw [← mul_sub]
  apply Dvd.dvd.mul_left
  have : ∀ s : Finset (Fin k), (p : ℤ) ∣ ∏ i ∈ s, w (fun r => σ (r, i)) - ∏ i ∈ s, w' (fun r => σ (r, i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have e : ∀ a b c d : ℤ, a * b - c * d = a * (b - d) + (a - c) * d := by intros; ring
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left ih _) (Dvd.dvd.mul_right (hw _) _)
  exact this _

/-- symmetric polynomials `m r s` with `x_a ^ s = ∑_r x_a ^ r * m r s` -/
theorem exists_reduce {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) (hA : Fintype.card A = n) :
    ∃ m : Fin n → ℕ → MvPolynomial A ℤ,
      (∀ (ρ : Equiv.Perm A) r s, rename ρ (m r s) = m r s) ∧
      (∀ a s, (X a : MvPolynomial A ℤ) ^ s = ∑ r : Fin n, X a ^ (r : ℕ) * m r s) := by
  classical
  let f : Polynomial (MvPolynomial A ℤ) := ∏ a : A, (Polynomial.X - Polynomial.C (X a))
  have hf : f.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)
  have hdeg : f.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
    simp [hA]
  refine ⟨fun r s => ((Polynomial.X ^ s) %ₘ f).coeff r, ?_, ?_⟩
  · intro ρ r s
    have h1 : f.map (rename ρ : MvPolynomial A ℤ →ₐ[ℤ] MvPolynomial A ℤ).toRingHom = f := by
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      exact Equiv.prod_comp ρ (fun a => (Polynomial.X - Polynomial.C (X a) : Polynomial (MvPolynomial A ℤ)))
    have h2 := Polynomial.map_modByMonic (f := (rename ρ : MvPolynomial A ℤ →ₐ[ℤ] MvPolynomial A ℤ).toRingHom)
      (p := Polynomial.X ^ s) hf
    rw [h1, Polynomial.map_pow, Polynomial.map_X] at h2
    have h3 := congrArg (fun q => Polynomial.coeff q (r : ℕ)) h2
    simpa [Polynomial.coeff_map] using h3
  · intro a s
    have hroot : f.eval (X a) = 0 := by
      simp only [f, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    have h1 : ((Polynomial.X ^ s) %ₘ f).eval (X a : MvPolynomial A ℤ) = X a ^ s := by
      have := congrArg (Polynomial.eval (X a : MvPolynomial A ℤ))
        (Polynomial.modByMonic_add_div (Polynomial.X ^ s) f)
      simpa [hroot] using this
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ((Fintype.card_eq_zero_iff.mp hA).false a).elim
    have hlt : ((Polynomial.X ^ s) %ₘ f).natDegree < n := by
      rw [← hdeg]
      exact Polynomial.natDegree_modByMonic_lt _ hf (by
        intro h; rw [h] at hdeg; simp at hdeg; omega)
    rw [← h1, Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range
      (fun r => ((Polynomial.X ^ s) %ₘ f).coeff r * (X a : MvPolynomial A ℤ) ^ r) n]
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)

/-- the Vandermonde product over all pairs, split into parts and cross pairs -/
theorem vand_split {R : Type*} [CommRing R] {k n : ℕ} (x : Fin k → Fin n → R) :
    (Matrix.vandermonde (fun t : Fin (k * n) => x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)).det =
      (∏ i, (Matrix.vandermonde (x i)).det) *
        ∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (x j b - x i a) := by
  classical
  have hI : ∀ {N : ℕ} (i : Fin N) (g : Fin N → R), ∏ j ∈ Ioi i, g j = ∏ j, if i < j then g j else 1 := by
    intro N i g
    rw [← Finset.prod_filter]
    congr 1; ext j; simp
  rw [Matrix.det_vandermonde]
  simp_rw [Matrix.det_vandermonde, hI]
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin k × Fin n ≃ Fin (k * n)), Fintype.prod_prod_type]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hlex : ∀ (i j : Fin k) (a b : Fin n),
      (finProdFinEquiv (i, a) < finProdFinEquiv (j, b)) ↔ (i < j ∨ (i = j ∧ a < b)) := by
    intro i j a b
    rw [Fin.lt_def]
    simp only [finProdFinEquiv_apply_val]
    constructor
    · intro h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact Or.inl h1
      · subst h1; exact Or.inr ⟨rfl, by rw [Fin.lt_def]; omega⟩
      · exfalso
        have h2 : n * ((j : ℕ) + 1) ≤ n * (i : ℕ) := Nat.mul_le_mul_left n h1
        have := b.2
        rw [Nat.mul_add] at h2; omega
    · rintro (h1 | ⟨rfl, h1⟩)
      · have h2 : n * ((i : ℕ) + 1) ≤ n * (j : ℕ) := Nat.mul_le_mul_left n h1
        have := a.2
        rw [Nat.mul_add] at h2; omega
      · rw [Fin.lt_def] at h1; omega
  have hs : ∀ a : Fin n, (∏ t, if finProdFinEquiv (i, a) < t then
      x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 -
        x (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 else 1)
      = (∏ b, if a < b then x i b - x i a else 1) * ∏ j, if i < j then ∏ b, (x j b - x i a) else 1 := by
    intro a
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin k × Fin n ≃ Fin (k * n)), Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply, hlex]
    have e : ∀ j, (∏ b, if i < j ∨ i = j ∧ a < b then x j b - x i a else 1) =
        (if j = i then ∏ b, (if a < b then x i b - x i a else 1) else 1) *
          (if i < j then ∏ b, (x j b - x i a) else 1) := by
      intro j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne', h.ne]
      · subst h; simp
      · simp [h.ne, h.ne', not_lt.mpr h.le]
    rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_mul_distrib]
    congr 1
    simp
  rw [Finset.prod_congr rfl (fun a _ => hs a), Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · simp

theorem prod_mono {ι S : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → S →₀ ℕ) (c : ι → ℤ) :
    ∏ i ∈ s, (monomial (d i) (c i) : MvPolynomial S ℤ) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih, monomial_mul]

/-- coefficient of a product of polynomials in disjoint blocks of variables -/
theorem coeff_blocks {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (f : Fin k → MvPolynomial A ℤ) (c : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × A => c)
        (∏ i, rename (fun a => (i, a)) (f i)) =
      ∏ i, coeff (Finsupp.equivFunOnFinite.symm fun _ : A => c) (f i) := by
  classical
  have h1 : ∀ i, rename (fun a => (i, a)) (f i) =
      ∑ e ∈ (f i).support, monomial (Finsupp.mapDomain (fun a => (i, a)) e) (coeff e (f i)) := by
    intro i
    conv_lhs => rw [(f i).as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun e _ => rename_monomial _ _ _)
  simp_rw [h1]
  rw [Finset.prod_univ_sum, coeff_sum]
  have h2 : ∀ q : Fin k → A →₀ ℕ,
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × A => c)
        (∏ i, (monomial (Finsupp.mapDomain (fun a => (i, a)) (q i)) (coeff (q i) (f i)) : MvPolynomial (Fin k × A) ℤ))
      = if q = (fun _ => Finsupp.equivFunOnFinite.symm fun _ : A => c) then ∏ i, coeff (q i) (f i) else 0 := by
    intro q
    rw [prod_mono, coeff_monomial]
    have hval : ∀ j a, (∑ i, Finsupp.mapDomain (fun a => (i, a)) (q i)) (j, a) = q j a := by
      intro j a
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · exact Finsupp.mapDomain_apply (fun x y h => (Prod.mk.inj h).2) _ _
      · intro b _ hb
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, hy⟩
        exact hb (Prod.mk.inj hy).1
      · simp
    have hiff : (∑ i, Finsupp.mapDomain (fun a => (i, a)) (q i) =
        Finsupp.equivFunOnFinite.symm fun _ : Fin k × A => c) ↔
        q = (fun _ => Finsupp.equivFunOnFinite.symm fun _ : A => c) := by
      constructor
      · intro h; funext j; ext a
        have := DFunLike.congr_fun h (j, a)
        rw [hval] at this; simpa using this
      · intro h; ext ⟨j, a⟩
        rw [hval, h]; simp
    simp only [hiff]
  rw [Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Fintype.mem_piFinset] at hmem
    push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [notMem_support_iff] at hi
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

/-- the cross product of differences is a determinant with symmetric entries in each part -/
theorem det_formula {k n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (hA : Fintype.card A = n)
    (m : Fin n → ℕ → MvPolynomial A ℤ)
    (hm : ∀ a s, (X a : MvPolynomial A ℤ) ^ s = ∑ r : Fin n, X a ^ (r : ℕ) * m r s) :
    (Matrix.of fun q c : Fin n × Fin k => rename (fun a => (q.2, a))
        (m q.1 (finProdFinEquiv (c.2, c.1) : Fin (k * n)))).det =
      ∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × A) ℤ) := by
  classical
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq hA).symm
  set M := (Matrix.of fun q c : Fin n × Fin k => rename (fun a => (q.2, a))
        (m q.1 (finProdFinEquiv (c.2, c.1) : Fin (k * n)))) with hM
  let x : Fin k → Fin n → MvPolynomial (Fin k × A) ℤ := fun i a => X (i, e a)
  let B := Matrix.blockDiagonal (fun i => Matrix.vandermonde (x i))
  let E : Fin n × Fin k ≃ Fin (k * n) := (Equiv.prodComm _ _).trans finProdFinEquiv
  have hV : B * M = (Matrix.vandermonde (fun t : Fin (k * n) =>
      x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)).submatrix E E := by
    ext1 ⟨a, i⟩ c
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
    · have h := congrArg (rename (fun a => (i, a)) : MvPolynomial A ℤ →ₐ[ℤ] MvPolynomial (Fin k × A) ℤ)
        (hm (e a) (finProdFinEquiv (c.2, c.1) : Fin (k * n)))
      simp only [map_pow, rename_X, map_sum, map_mul] at h
      simp only [B, Matrix.blockDiagonal_apply, if_true, Matrix.vandermonde_apply, hM, Matrix.of_apply,
        Matrix.submatrix_apply, E, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Equiv.symm_apply_apply, x]
      exact h.symm
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro r _
      simp [B, Matrix.blockDiagonal_apply, hj.symm]
    · simp
  have hdet := congrArg Matrix.det hV
  rw [Matrix.det_mul, Matrix.det_blockDiagonal, Matrix.det_submatrix_equiv_self, vand_split] at hdet
  have hne : (∏ i, (Matrix.vandermonde (x i)).det) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have := X_injective hab
    simpa using this
  rw [mul_left_cancel₀ hne hdet]
  apply Finset.prod_congr rfl; intro i _
  apply Finset.prod_congr rfl; intro j _
  rw [Equiv.prod_comp e (fun a => ∏ b, (x j b - X (i, a)))]
  apply Finset.prod_congr rfl; intro a _
  exact Equiv.prod_comp e (fun b => (X (j, b) - X (i, a) : MvPolynomial (Fin k × A) ℤ))

/-- the balanced coefficient as a signed block sum -/
theorem coeff_laplace {k n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (m : Fin n → ℕ → MvPolynomial A ℤ) (c : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × A => c)
      (Matrix.of fun q c : Fin n × Fin k => rename (fun a => (q.2, a))
        (m q.1 (finProdFinEquiv (c.2, c.1) : Fin (k * n)))).det =
    ∑ σ : Equiv.Perm (Fin n × Fin k), (Equiv.Perm.sign σ : ℤ) *
      ∏ i, coeff (Finsupp.equivFunOnFinite.symm fun _ : A => c)
        (∏ r, m r (finProdFinEquiv ((σ (r, i)).2, (σ (r, i)).1) : Fin (k * n))) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply', coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h1 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × A) ℤ) = C (Equiv.Perm.sign σ : ℤ) := by
    simp
  rw [h1, coeff_C_mul, ← coeff_blocks]
  congr 2
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  apply Finset.prod_congr rfl; intro i _
  rw [map_prod]
  rfl

/-- a sum of an invariant weight is congruent to its sum over fixed points, for a map of order `p ^ t` -/
theorem sum_fixed {Y : Type*} [Fintype Y] [DecidableEq Y] {p t : ℕ} (hp : p.Prime)
    (T : Y → Y) (hT : ∀ y, T^[p ^ t] y = y) (w : Y → ℤ) (hw : ∀ y, w (T y) = w y) :
    (p : ℤ) ∣ ∑ y, w y - ∑ y with T y = y, w y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ y, w y = ∑ v ∈ univ.image w, v * (#{y | w y = v} : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image w) (g := w)
      (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ y with T y = y, w y = ∑ v ∈ univ.image w, v * (#{y | T y = y ∧ w y = v} : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun y => T y = y)) (t := univ.image w) (g := w)
      (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2), Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.filter_filter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro v _
  rw [← mul_sub]
  apply Dvd.dvd.mul_left
  let T' : Function.End {y // w y = v} := fun y => ⟨T y.1, by rw [hw]; exact y.2⟩
  have hit : ∀ (i : ℕ) (y : {y // w y = v}), ((T' ^ i) y).1 = T^[i] y.1 := by
    intro i
    induction i with
    | zero => intro y; rfl
    | succ i ih =>
      intro y
      rw [pow_succ', Function.iterate_succ_apply']
      change T ((T' ^ i) y).1 = _
      rw [ih]
  have hT' : T' ^ p ^ t = 1 := by
    funext y
    exact Subtype.ext ((hit _ y).trans (hT y.1))
  have hc := Equiv.Perm.card_fixedPoints_modEq hT'
  have c1 : Fintype.card {y // w y = v} = #{y | w y = v} := Fintype.card_subtype _
  have c2 : Fintype.card (Function.fixedPoints T') = #{y | T y = y ∧ w y = v} := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ⟨fun z => ⟨z.1.1, congrArg Subtype.val z.2, z.1.2⟩,
      fun z => ⟨⟨z.1, z.2.2⟩, Subtype.ext z.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  rw [c1, c2] at hc
  have := (Nat.modEq_iff_dvd.mp hc.symm)
  exact_mod_cast this

/-- collapsing blocks of size `q = p ^ t` changes the balanced coefficient of a symmetric
polynomial by a multiple of `p` -/
theorem coeff_rotate {B : Type*} [Fintype B] [DecidableEq B] {p t q : ℕ} (hp : p.Prime) (hq : q = p ^ t)
    (f : MvPolynomial (B × Fin q) ℤ) (hsym : ∀ ρ : Equiv.Perm (B × Fin q), rename ρ f = f) (c : ℕ) :
    (p : ℤ) ∣ coeff (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c) f -
      coeff (Finsupp.equivFunOnFinite.symm fun _ : B => c * q) (rename Prod.fst f) := by
  classical
  have hq0 : 0 < q := hq ▸ pow_pos hp.pos t
  have : NeZero q := ⟨hq0.ne'⟩
  let ρ : Equiv.Perm (B × Fin q) := Equiv.prodCongr (Equiv.refl B) (Equiv.addRight (⟨1 % q, Nat.mod_lt _ hq0⟩ : Fin q))
  have hρ : ∀ i x, ρ^[i] x = (x.1, (⟨((x.2 : ℕ) + i) % q, Nat.mod_lt _ hq0⟩ : Fin q)) := by
    intro i
    induction i with
    | zero =>
      intro x
      refine Prod.ext rfl (Fin.ext ?_)
      simp [Nat.mod_eq_of_lt x.2.2]
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext rfl (Fin.ext ?_)
      change ((((x.2 : ℕ) + i) % q : ℕ) + 1 % q) % q = ((x.2 : ℕ) + (i + 1)) % q
      rw [← Nat.add_mod, add_assoc]
  let S : Finset (B × Fin q →₀ ℕ) := f.support.filter
    (fun d => Finsupp.mapDomain Prod.fst d = Finsupp.equivFunOnFinite.symm fun _ : B => c * q)
  have hR : coeff (Finsupp.equivFunOnFinite.symm fun _ : B => c * q) (rename Prod.fst f) = ∑ d : S, coeff d.1 f := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, coeff_sum, Finset.sum_coe_sort S (fun d => coeff d f), Finset.sum_filter]
    apply Finset.sum_congr rfl; intro d _
    rw [rename_monomial, coeff_monomial]
  have hinv : ∀ d, coeff (Finsupp.mapDomain ρ d) f = coeff d f := by
    intro d
    conv_lhs => rw [← hsym ρ]
    exact coeff_rename_mapDomain ρ ρ.injective f d
  have hfst : ∀ d : B × Fin q →₀ ℕ, Finsupp.mapDomain Prod.fst (Finsupp.mapDomain ρ d) = Finsupp.mapDomain Prod.fst d := by
    intro d
    rw [← Finsupp.mapDomain_comp]
    rfl
  let T : S → S := fun d => ⟨Finsupp.mapDomain ρ d.1, by
    have h := Finset.mem_filter.mp d.2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_support_iff, hinv]; exact mem_support_iff.mp h.1
    · rw [hfst]; exact h.2⟩
  have hTi : ∀ (i : ℕ) (d : S), (T^[i] d).1 = Finsupp.mapDomain (ρ^[i]) d.1 := by
    intro i
    induction i with
    | zero => intro d; simp
    | succ i ih =>
      intro d
      rw [Function.iterate_succ_apply']
      change Finsupp.mapDomain ρ (T^[i] d).1 = _
      rw [ih, ← Finsupp.mapDomain_comp, Function.iterate_succ']
  have hTp : ∀ d, T^[p ^ t] d = d := by
    intro d
    apply Subtype.ext
    rw [hTi]
    have : ρ^[p ^ t] = id := by
      funext x
      rw [hρ, ← hq]
      refine Prod.ext rfl (Fin.ext ?_)
      simp [Nat.mod_eq_of_lt x.2.2]
    rw [this, Finsupp.mapDomain_id]
  have hsum := sum_fixed hp T hTp (fun d => coeff d.1 f) (fun d => hinv d.1)
  rw [← hR] at hsum
  have hfix : ∑ d with T d = d, coeff d.1 f = coeff (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c) f := by
    have hconst : ∀ d : S, T d = d → d.1 = Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c := by
      intro d hd
      have h0 : Finsupp.mapDomain ρ d.1 = d.1 := congrArg Subtype.val hd
      have h1 : ∀ x, d.1 (ρ x) = d.1 x := by
        intro x
        conv_lhs => rw [← h0]
        exact Finsupp.mapDomain_apply ρ.injective _ _
      have h2 : ∀ (i : ℕ) x, d.1 (ρ^[i] x) = d.1 x := by
        intro i
        induction i with
        | zero => intro x; rfl
        | succ i ih => intro x; rw [Function.iterate_succ_apply', h1, ih]
      have h3 : ∀ b r, d.1 (b, r) = d.1 (b, 0) := by
        intro b r
        have := h2 (r : ℕ) (b, 0)
        rw [hρ] at this
        simpa [Nat.mod_eq_of_lt r.2] using this
      have h4 := (Finset.mem_filter.mp d.2).2
      ext ⟨b, r⟩
      have h5 := DFunLike.congr_fun h4 b
      have h6 : Finsupp.mapDomain Prod.fst d.1 b = ∑ r : Fin q, d.1 (b, r) := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
          Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · simp
      rw [h6, Finset.sum_congr rfl (fun r _ => h3 b r), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h5
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h5 ⊢
      rw [h3]
      rw [mul_comm] at h5
      exact Nat.eq_of_mul_eq_mul_right hq0 h5
    by_cases h0 : coeff (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c) f = 0
    · rw [h0]
      apply Finset.sum_eq_zero
      intro d hd
      rw [hconst d (Finset.mem_filter.mp hd).2, h0]
    · have hmem : (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c) ∈ S := by
        refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr h0, ?_⟩
        ext b
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
          Finset.sum_eq_single b]
        · simp [mul_comm]
        · intro b' _ hb'; simp [hb']
        · simp
      rw [Finset.sum_eq_single (⟨_, hmem⟩ : S)]
      · intro d hd hne
        exact (hne (Subtype.ext (hconst d (Finset.mem_filter.mp hd).2))).elim
      · intro hn
        exfalso
        apply hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        change Finsupp.mapDomain ρ (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c) = _
        ext x
        obtain ⟨y, rfl⟩ := ρ.surjective x
        rw [Finsupp.mapDomain_apply ρ.injective]
        simp
  rw [hfix] at hsum
  have := (dvd_neg (α := ℤ)).mpr hsum
  rwa [neg_sub] at this

/-- collapsing the blocks turns the cross product into a power -/
theorem collapse_prod {k q : ℕ} {B : Type*} [Fintype B] :
    rename (fun v : Fin k × (B × Fin q) => (v.1, v.2.1))
      (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × (B × Fin q)) ℤ)) =
    (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) ^ (q * q) := by
  classical
  simp only [map_prod, map_sub, rename_X, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, ← pow_mul]

theorem block_step {k q p t : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (hp : p.Prime) (hq : q = p ^ t)
    (hB : Even (Fintype.card B * q)) (hB0 : 0 < Fintype.card B) (c : ℕ) :
    ∃ z z' : ℤ,
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × (B × Fin q) => c)
        (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × (B × Fin q)) ℤ))
          = k.factorial * z ∧
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c * q)
        ((∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) ^ (q * q))
          = k.factorial * z' ∧ (p : ℤ) ∣ z - z' := by
  classical
  have hq0 : 0 < q := hq ▸ pow_pos hp.pos t
  have hA : Fintype.card (B × Fin q) = Fintype.card B * q := by simp
  obtain ⟨m, hm1, hm2⟩ := exists_reduce _ hA
  have h1 := det_formula (k := k) hA m hm2
  have h2 := coeff_laplace (k := k) m c
  have h3 := coeff_laplace (k := k) (fun r s => rename Prod.fst (m r s)) (c * q)
  have h4 : (Matrix.of fun q_1 c : Fin (Fintype.card B * q) × Fin k => rename (fun a => (q_1.2, a))
      ((fun r s => rename Prod.fst (m r s)) q_1.1 (finProdFinEquiv (c.2, c.1) : Fin (k * (Fintype.card B * q))))).det
      = (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) ^ (q * q) := by
    rw [← collapse_prod, ← h1, AlgHom.map_det]
    congr 1
    ext1 x y
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, rename_rename]
    rfl
  rw [h4] at h3
  rw [h1] at h2
  obtain ⟨z, z', e1, e2, e3⟩ := laplace_div (k := k) hB (Nat.mul_pos hB0 hq0) p
    (fun s => coeff (Finsupp.equivFunOnFinite.symm fun _ : B × Fin q => c)
      (∏ r, m r (finProdFinEquiv ((s r).2, (s r).1) : Fin (k * (Fintype.card B * q)))))
    (fun s => coeff (Finsupp.equivFunOnFinite.symm fun _ : B => c * q)
      (∏ r, rename Prod.fst (m r (finProdFinEquiv ((s r).2, (s r).1) : Fin (k * (Fintype.card B * q))))))
    (fun s => by
      have := coeff_rotate hp hq
        (∏ r, m r (finProdFinEquiv ((s r).2, (s r).1) : Fin (k * (Fintype.card B * q))))
        (fun ρ => by rw [map_prod]; exact Finset.prod_congr rfl (fun r _ => hm1 ρ r _)) c
      rwa [map_prod] at this)
  exact ⟨z, z', h2.trans e1, h3.trans e2, e3⟩

theorem perm_of_sum {k : ℕ} (g : Fin k → ℕ) (hg : Function.Injective g) (hs : ∑ i, g i = ∑ i : Fin k, (i : ℕ)) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i, g i = (τ i : ℕ) := by
  obtain ⟨σ, hσ, _⟩ := unique_sort g hg
  have hle : ∀ i ∈ (univ : Finset (Fin k)), (i : ℕ) ≤ (g ∘ σ) i := fun i _ => by
    have : ∀ (n : ℕ) (hn : n < k), n ≤ g (σ ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 : (g ∘ σ) ⟨n, by omega⟩ < (g ∘ σ) ⟨n + 1, hn⟩ := hσ (by rw [Fin.lt_def]; simp)
        simp only [Function.comp_apply] at h2
        omega
    exact this i i.2
  have hsum : ∑ i : Fin k, (i : ℕ) = ∑ i, (g ∘ σ) i := by
    rw [← hs]; exact (Equiv.sum_comp σ g).symm
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  refine ⟨σ⁻¹, fun i => ?_⟩
  have := heq (σ⁻¹ i) (Finset.mem_univ _)
  simpa using this.symm

theorem pow_expand {S : Type*} {p t : ℕ} [Fact p.Prime] (f : MvPolynomial S (ZMod p)) :
    f ^ (p ^ t) = expand (p ^ t) f := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, ← expand_zmod, mul_comm, expand_mul]

theorem prod_X_perm {k : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin k)) :
    (∏ i : Fin k, (X (σ i) : MvPolynomial (Fin k) R) ^ (i : ℕ)) =
      monomial (Finsupp.equivFunOnFinite.symm fun i => ((σ⁻¹ i : Fin k) : ℕ)) 1 := by
  classical
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  refine Eq.trans ?_ (Equiv.prod_comp σ _)
  simp

/-- the signed sum of the relevant coefficients of `∏ X_i ^ i * V ^ (Q - 1)` is one modulo `p` -/
theorem vand_sum {k p t : ℕ} [Fact p.Prime] :
    ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ZMod p) *
      coeff (p ^ t • (Finsupp.equivFunOnFinite.symm fun i => ((τ i : Fin k) : ℕ)))
        ((∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ)) *
          (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).det ^ (p ^ t - 1)) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  set V := (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).det with hV
  have hVs : V = ∑ τ : Equiv.Perm (Fin k), C ((Equiv.Perm.sign τ : ℤ) : ZMod p) *
      ∏ i : Fin k, (X (τ i) : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ) := by
    rw [hV, Matrix.det_apply']
    apply Finset.sum_congr rfl; intro τ _
    simp [Matrix.vandermonde_apply]
  have hVr : ∀ τ : Equiv.Perm (Fin k), rename τ V = C ((Equiv.Perm.sign τ : ℤ) : ZMod p) * V := by
    intro τ
    rw [hV, AlgHom.map_det]
    have : (rename τ : MvPolynomial (Fin k) (ZMod p) →ₐ[ZMod p] _).mapMatrix (Matrix.vandermonde X)
        = (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).submatrix τ id := by
      ext1 i j
      simp [Matrix.vandermonde_apply]
    rw [this, Matrix.det_permute]
    simp
  have hQ : p ^ t - 1 + 1 = p ^ t := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  have hsgn : ∀ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ZMod p) ^ (p ^ t) = ((Equiv.Perm.sign τ : ℤ) : ZMod p) := by
    intro τ; exact ZMod.pow_card_pow _
  have hterm : ∀ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ZMod p) *
      coeff (p ^ t • (Finsupp.equivFunOnFinite.symm fun i => ((τ i : Fin k) : ℕ)))
        ((∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ)) * V ^ (p ^ t - 1)) =
      coeff (p ^ t • (Finsupp.equivFunOnFinite.symm fun i : Fin k => (i : ℕ)))
        ((C ((Equiv.Perm.sign τ : ℤ) : ZMod p) * ∏ i : Fin k, (X (τ i) : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ))
          * V ^ (p ^ t - 1)) := by
    intro τ
    have h1 := coeff_rename_mapDomain τ τ.injective
      ((∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ)) * V ^ (p ^ t - 1))
      (p ^ t • (Finsupp.equivFunOnFinite.symm fun i => ((τ i : Fin k) : ℕ)))
    have h2 : Finsupp.mapDomain τ (p ^ t • (Finsupp.equivFunOnFinite.symm fun i => ((τ i : Fin k) : ℕ)))
        = p ^ t • (Finsupp.equivFunOnFinite.symm fun i : Fin k => (i : ℕ)) := by
      ext j
      obtain ⟨i, rfl⟩ := τ.surjective j
      rw [Finsupp.mapDomain_apply τ.injective]
      simp
    rw [h2] at h1
    rw [← h1, map_mul, map_pow, hVr, map_prod, ← coeff_C_mul, mul_pow]
    congr 1
    simp only [map_pow, rename_X]
    have h3 : (C ((Equiv.Perm.sign τ : ℤ) : ZMod p) : MvPolynomial (Fin k) (ZMod p)) =
        C ((Equiv.Perm.sign τ : ℤ) : ZMod p) * C ((Equiv.Perm.sign τ : ℤ) : ZMod p) ^ (p ^ t - 1) := by
      rw [← pow_succ', hQ, ← C_pow, hsgn]
    conv_rhs => rw [h3]
    ring
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← coeff_sum, ← Finset.sum_mul, ← hVs, ← pow_succ', hQ,
    pow_expand, coeff_expand_smul _ (pow_pos hp.pos t).ne', hVs, coeff_sum, Finset.sum_eq_single 1]
  · rw [coeff_C_mul, prod_X_perm, coeff_monomial]
    simp
  · intro τ _ hτ
    rw [coeff_C_mul, prod_X_perm, coeff_monomial, if_neg, mul_zero]
    intro h
    apply hτ
    have h4 : τ⁻¹ = 1 := by
      ext i
      have := DFunLike.congr_fun h i
      simpa using this
    simpa using h4
  · simp

/-- pulling the Vandermonde factor out of an alternating product costs exactly `k!` -/
theorem extract {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (j0 : B)
    (U : MvPolynomial (Fin k × B) ℤ)
    (hU : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) U = C (Equiv.Perm.sign τ : ℤ) * U)
    (c : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c)
      ((Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ))).det * U) =
    k.factorial * coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c)
      ((∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) * U) := by
  classical
  rw [Matrix.det_apply', Finset.sum_mul, coeff_sum]
  have h : ∀ τ : Equiv.Perm (Fin k), coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c)
      (((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k × B) ℤ) *
        (∏ i, Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ)) (τ i) i) * U) =
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c)
        ((∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) * U) := by
    intro τ
    have hinj : Function.Injective (fun v : Fin k × B => (τ v.1, v.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simpa using h
    have h1 := coeff_rename_mapDomain _ hinj
      ((∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) * U)
      (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c)
    have h2 : Finsupp.mapDomain (fun v : Fin k × B => (τ v.1, v.2))
        (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c) =
        Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c := by
      ext ⟨a, b⟩
      have := Finsupp.mapDomain_apply hinj (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => c) (τ⁻¹ a, b)
      simpa using this
    rw [h2] at h1
    rw [← h1, map_mul, hU, map_prod]
    congr 1
    simp only [map_pow, rename_X, Matrix.vandermonde_apply]
    have : (C (Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k × B) ℤ) = ((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k × B) ℤ) := by
      simp
    rw [this]; ring
  rw [Finset.sum_congr rfl (fun τ _ => h τ), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- the cross product without the edges of one transversal is alternating in the parts -/
theorem cross_alt {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (hB : Even (Fintype.card B)) (j0 : B)
    (τ : Equiv.Perm (Fin k)) :
    rename (fun v : Fin k × B => (τ v.1, v.2))
      (∏ i, ∏ j ∈ Ioi i, ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0),
        (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ)) =
    C (Equiv.Perm.sign τ : ℤ) * ∏ i, ∏ j ∈ Ioi i, ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0),
        (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ) := by
  classical
  have hf : ∀ i j : Fin k, (∏ x ∈ (univ : Finset (B × B)).erase (j0, j0),
        (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ)) =
      -∏ x ∈ (univ : Finset (B × B)).erase (j0, j0), (X (i, x.2) - X (j, x.1) : MvPolynomial (Fin k × B) ℤ) := by
    intro i j
    have h1 : ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0), (X (i, x.2) - X (j, x.1) : MvPolynomial (Fin k × B) ℤ) =
        ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0), (-1) * (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ) := by
      refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢; tauto
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢; tauto
      · intro _ _; simp
      · intro _ _; simp
      · rintro ⟨a, b⟩ _; simp
    have hodd : Odd ((univ : Finset (B × B)).erase (j0, j0)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
      have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨j0⟩
      exact Nat.Even.sub_odd (Nat.mul_pos hpos hpos) (hB.mul_right _) odd_one
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hodd.neg_one_pow]
    ring
  have h := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod τ hf
  simp only [map_prod, map_sub, rename_X]
  rw [h]
  simp

/-- splitting off one transversal -/
theorem cross_split {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (j0 : B) :
    (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) =
    (Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ))).det *
      ∏ i, ∏ j ∈ Ioi i, ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0),
        (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ) := by
  classical
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  rw [← Finset.mul_prod_erase (univ : Finset (B × B))
      (fun x => (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ)) (Finset.mem_univ (j0, j0)) |>.symm,
    Fintype.prod_prod_type]

/-- the key reduction modulo `p`: only permutations of the staircase contribute -/
theorem key_mod {k p t e : ℕ} [Fact p.Prime] {B : Type*} [Fintype B] [DecidableEq B] (j0 : B)
    (A : MvPolynomial (Fin k × B) ℤ) (N : ℕ)
    (hA : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) A = C (Equiv.Perm.sign τ : ℤ) * A)
    (hN : A.IsHomogeneous N) (hke : ∀ i : Fin k, (i : ℕ) ≤ e)
    (hdeg : N + ∑ i : Fin k, (i : ℕ) = Fintype.card (Fin k × B) * e) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => p ^ t * e)
      (rename (fun i : Fin k => (i, j0))
        ((∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ)) *
          (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).det ^ (p ^ t - 1)) *
        expand (p ^ t) (map (Int.castRingHom (ZMod p)) A)) =
    ((coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => e)
      ((∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) * A) : ℤ) : ZMod p) := by
  classical
  have hp : p.Prime := Fact.out
  have hQ0 : p ^ t ≠ 0 := (pow_pos hp.pos t).ne'
  have hQpos : 0 < p ^ t := pow_pos hp.pos t
  set u := (∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p)) ^ (i : ℕ)) *
          (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).det ^ (p ^ t - 1) with hu
  set z := coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => e)
      ((∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) * A) with hz
  have hinj0 : Function.Injective (fun i : Fin k => (i, j0)) := fun a b h => (Prod.mk.inj h).1
  -- exponents
  let st : Equiv.Perm (Fin k) → Fin k →₀ ℕ := fun τ => Finsupp.equivFunOnFinite.symm fun i => ((τ i : Fin k) : ℕ)
  let co : Equiv.Perm (Fin k) → Fin k × B →₀ ℕ := fun τ =>
    Finsupp.equivFunOnFinite.symm fun v => if v.2 = j0 then e - ((τ v.1 : Fin k) : ℕ) else e
  have hst : ∀ τ i b, Finsupp.mapDomain (fun i : Fin k => (i, j0)) (st τ) (i, b) = if b = j0 then ((τ i : Fin k) : ℕ) else 0 := by
    intro τ i b
    split_ifs with h
    · subst h
      rw [Finsupp.mapDomain_apply hinj0 (st τ) i]
      simp [st]
    · apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨y, hy⟩
      exact h (Prod.mk.inj hy).2.symm
  -- coefficients of `A` under permutation of parts
  have hperm : ∀ (τ : Equiv.Perm (Fin k)) (d d' : Fin k × B →₀ ℕ), (∀ i b, d' (τ i, b) = d (i, b)) →
      coeff d' A = (Equiv.Perm.sign τ : ℤ) * coeff d A := by
    intro τ d d' h
    have hinj : Function.Injective (fun v : Fin k × B => (τ v.1, v.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simpa using h
    have h1 := coeff_rename_mapDomain _ hinj A d
    have h2 : Finsupp.mapDomain (fun v : Fin k × B => (τ v.1, v.2)) d = d' := by
      ext ⟨a, b⟩
      obtain ⟨a, rfl⟩ := τ.surjective a
      exact (Finsupp.mapDomain_apply hinj d (a, b)).trans (h a b).symm
    rw [h2, hA, coeff_C_mul] at h1
    have h4 : ((Equiv.Perm.sign τ : ℤ)) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    rw [← h1, ← mul_assoc, h4, one_mul]
  have hz1 : z = coeff (co 1) A := by
    have hM : (∏ i : Fin k, (X (i, j0) : MvPolynomial (Fin k × B) ℤ) ^ (i : ℕ)) =
        monomial (Finsupp.mapDomain (fun i : Fin k => (i, j0)) (st 1)) 1 := by
      have h1 := congrArg (rename (fun i : Fin k => (i, j0))) (prod_X_perm (R := ℤ) (1 : Equiv.Perm (Fin k)))
      rw [rename_monomial] at h1
      simpa [st] using h1
    rw [hz, hM, coeff_monomial_mul', if_pos, one_mul]
    · congr 1
      ext ⟨i, b⟩
      rw [Finsupp.tsub_apply, hst]
      simp only [co, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs <;> simp
    · intro ⟨i, b⟩
      rw [hst]
      split_ifs
      · simpa using hke i
      · simp
  have hco : ∀ τ, coeff (co τ) A = (Equiv.Perm.sign τ : ℤ) * z := by
    intro τ
    rw [hz1, hperm τ⁻¹ (co 1) (co τ), Equiv.Perm.sign_inv]
    intro i b
    simp [co]
  have hnoninj : ∀ g : Fin k × B →₀ ℕ, (∀ i b, b ≠ j0 → g (i, b) = e) → coeff g A ≠ 0 →
      Function.Injective (fun i => g (i, j0)) := by
    intro g hg hne i i' hii
    by_contra hne'
    apply hne
    have h1 := hperm (Equiv.swap i i') g g (by
      intro a b
      by_cases hb : b = j0
      · subst hb
        rcases Equiv.swap_apply_eq_iff.mp (rfl : Equiv.swap i i' a = Equiv.swap i i' a) with _
        by_cases h1 : a = i
        · subst h1; rw [Equiv.swap_apply_left]; exact hii.symm
        · by_cases h2 : a = i'
          · subst h2; rw [Equiv.swap_apply_right]; exact hii
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [hg _ _ hb, hg _ _ hb])
    rw [Equiv.Perm.sign_swap hne'] at h1
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h1
    omega
  rw [coeff_mul]
  have hsum := vand_sum (k := k) (p := p) (t := t)
  rw [← hu] at hsum
  have hzz : (z : ZMod p) = ∑ τ : Equiv.Perm (Fin k), coeff (p ^ t • st τ) u * (((Equiv.Perm.sign τ : ℤ) : ZMod p) * (z : ZMod p)) := by
    conv_lhs => rw [← one_mul (z : ZMod p), ← hsum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro τ _
    simp only [st]; ring
  rw [hzz]
  symm
  have hle : ∀ τ : Equiv.Perm (Fin k), ∀ i : Fin k, ((τ i : Fin k) : ℕ) ≤ e := fun τ i => hke _
  apply Finset.sum_of_injOn (fun τ : Equiv.Perm (Fin k) =>
    (Finsupp.mapDomain (fun i : Fin k => (i, j0)) (p ^ t • st τ), p ^ t • co τ))
  · intro τ _ τ' _ h
    have h1 := (Prod.mk.inj h).1
    ext i
    have h2 := DFunLike.congr_fun h1 (i, j0)
    rw [Finsupp.mapDomain_apply hinj0 _ i, Finsupp.mapDomain_apply hinj0 _ i] at h2
    simpa [st, hp.ne_zero] using h2
  · intro τ _
    rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
    change Finsupp.mapDomain (fun i : Fin k => (i, j0)) (p ^ t • st τ) + p ^ t • co τ = _
    ext ⟨i, b⟩
    rw [Finsupp.add_apply, Finsupp.mapDomain_smul, Finsupp.smul_apply, Finsupp.smul_apply, hst]
    simp only [co, Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, ← mul_add]
    congr 1
    have := hle τ i
    split_ifs <;> omega
  · rintro ⟨d, d'⟩ hd hni
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
    by_contra hne
    have hd1 := left_ne_zero_of_mul hne
    have hd2 := right_ne_zero_of_mul hne
    simp only at hd1 hd2 hd
    obtain ⟨u', hu', _⟩ : ∃ u', Finsupp.mapDomain (fun i : Fin k => (i, j0)) u' = d ∧ coeff u' u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd1 (coeff_rename_eq_zero _ _ _ hcon)
    have hdvd : ∀ v, p ^ t ∣ d' v := by
      intro v
      by_contra hcon
      exact hd2 (coeff_expand_of_not_dvd _ hcon)
    choose g0 hg0 using hdvd
    let g : Fin k × B →₀ ℕ := Finsupp.equivFunOnFinite.symm g0
    have hgd : d' = p ^ t • g := by
      ext v; simp [g, hg0 v]
    rw [hgd, coeff_expand_smul _ hQ0, coeff_map] at hd2
    have hgA : coeff g A ≠ 0 := by
      intro h; apply hd2; rw [h]; simp
    have hdv : ∀ v, d v + p ^ t * g v = p ^ t * e := by
      intro v
      have := DFunLike.congr_fun hd v
      rw [hgd] at this
      simpa using this
    have hgb : ∀ i b, b ≠ j0 → g (i, b) = e := by
      intro i b hb
      have h1 := hdv (i, b)
      have h2 : d (i, b) = 0 := by
        rw [← hu']
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, hy⟩
        exact hb (Prod.mk.inj hy).2.symm
      rw [h2, zero_add] at h1
      exact Nat.eq_of_mul_eq_mul_left hQpos h1
    have hgle : ∀ v, g v ≤ e := by
      intro v
      have h1 := hdv v
      exact Nat.le_of_mul_le_mul_left (by omega : p ^ t * g v ≤ p ^ t * e) hQpos
    have hgi := hnoninj g hgb hgA
    have hginj : Function.Injective (fun i => e - g (i, j0)) := by
      intro i i' h
      apply hgi
      have h1 := hgle (i, j0); have h2 := hgle (i', j0)
      simp only at h ⊢
      omega
    have hgsum : ∑ v, g v = N := by
      have h1 : Finsupp.weight (fun _ : Fin k × B => (1 : ℕ)) g = N := hN hgA
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h1
      exact h1
    have hsum2 : ∑ i : Fin k, (e - g (i, j0)) = ∑ i : Fin k, (i : ℕ) := by
      have h1 : ∑ v : Fin k × B, (e - g v) + ∑ v, g v = Fintype.card (Fin k × B) * e := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hgle v)),
          Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h2 : ∑ v : Fin k × B, (e - g v) = ∑ i : Fin k, (e - g (i, j0)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single j0]
        · intro b _ hb; rw [hgb i b hb, Nat.sub_self]
        · simp
      rw [h2, hgsum] at h1
      omega
    obtain ⟨τ, hτ⟩ := perm_of_sum _ hginj hsum2
    apply hni
    refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    refine Prod.ext ?_ ?_
    · ext ⟨i, b⟩
      simp only
      rw [Finsupp.mapDomain_smul, Finsupp.smul_apply, hst, smul_eq_mul]
      have h1 := hdv (i, b)
      split_ifs with hb
      · subst hb
        rw [← hτ i, Nat.mul_sub]
        omega
      · rw [hgb i b hb] at h1
        omega
    · simp only
      rw [hgd]
      congr 1
      ext ⟨i, b⟩
      simp only [co, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with hb
      · subst hb
        have := hτ i; have := hgle (i, b)
        omega
      · exact (hgb i b hb).symm
  · intro τ _
    simp only
    rw [coeff_rename_mapDomain _ hinj0, coeff_expand_smul _ hQ0, coeff_map, hco]
    simp

theorem two_mul_sum_fin (k : ℕ) : 2 * ∑ i : Fin k, (i : ℕ) = k * (k - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) k, mul_comm]
  exact Finset.sum_range_id_mul_two k

/-- raising the cross product to the power `p ^ t` does not change the balanced coefficient
modulo `p`, even after division by `k!` -/
theorem power_step {k p t e : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (hp : p.Prime)
    (hB : Even (Fintype.card B)) (hB0 : 0 < Fintype.card B) (he : 2 * e = (k - 1) * Fintype.card B) :
    ∃ z z' : ℤ,
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => e)
        (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) = k.factorial * z ∧
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × B => p ^ t * e)
        ((∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) ^ (p ^ t))
          = k.factorial * z' ∧ (z' : ZMod p) = (z : ZMod p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j0⟩ : Nonempty B := Fintype.card_pos_iff.mp hB0
  set F := (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × B) ℤ)) with hF
  set A := (∏ i, ∏ j ∈ Ioi i, ∏ x ∈ (univ : Finset (B × B)).erase (j0, j0),
        (X (j, x.2) - X (i, x.1) : MvPolynomial (Fin k × B) ℤ)) with hA
  set V := (Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ))).det with hV
  have hFVA : F = V * A := cross_split j0
  have hAalt : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) A = C (Equiv.Perm.sign τ : ℤ) * A :=
    cross_alt hB j0
  have hsq : ∀ τ : Equiv.Perm (Fin k), (C (Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k × B) ℤ) * C (Equiv.Perm.sign τ : ℤ) = 1 := by
    intro τ
    rw [← C_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, C_1]
  have hValt : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) V = C (Equiv.Perm.sign τ : ℤ) * V := by
    intro τ
    rw [hV, AlgHom.map_det]
    have : (rename (fun v : Fin k × B => (τ v.1, v.2)) : MvPolynomial (Fin k × B) ℤ →ₐ[ℤ] _).mapMatrix
        (Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ)))
        = (Matrix.vandermonde (fun i : Fin k => (X (i, j0) : MvPolynomial (Fin k × B) ℤ))).submatrix τ id := by
      ext1 i j
      simp [Matrix.vandermonde_apply]
    rw [this, Matrix.det_permute]
    simp
  have hFsym : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) F = F := by
    intro τ
    rw [hFVA, map_mul, hValt, hAalt]
    linear_combination (V * A) * hsq τ
  have hQ : p ^ t - 1 + 1 = p ^ t := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  have hU : ∀ τ : Equiv.Perm (Fin k), rename (fun v : Fin k × B => (τ v.1, v.2)) (F ^ (p ^ t - 1) * A)
      = C (Equiv.Perm.sign τ : ℤ) * (F ^ (p ^ t - 1) * A) := by
    intro τ
    rw [map_mul, map_pow, hFsym, hAalt]; ring
  have hFQ : F ^ (p ^ t) = V * (F ^ (p ^ t - 1) * A) := by
    conv_lhs => rw [← hQ, pow_succ]
    conv_lhs => enter [2]; rw [hFVA]
    ring
  refine ⟨_, _, (congrArg _ hFVA).trans (extract j0 A hAalt e),
    (congrArg _ hFQ).trans (extract j0 (F ^ (p ^ t - 1) * A) hU (p ^ t * e)), ?_⟩
  -- homogeneity of `A`
  have hhom : A.IsHomogeneous (∑ i : Fin k, ∑ j ∈ Ioi i, ∑ x ∈ (univ : Finset (B × B)).erase (j0, j0), 1) := by
    refine IsHomogeneous.prod _ _ _ (fun i _ => IsHomogeneous.prod _ _ _ (fun j _ => IsHomogeneous.prod _ _ _ (fun x _ => ?_)))
    exact (isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _)
  set mm := Fintype.card B with hmm
  have hmm2 : 2 ≤ mm := by
    obtain ⟨r, hr⟩ := hB
    omega
  have hT := two_mul_sum_fin k
  have hN : (∑ i : Fin k, ∑ j ∈ Ioi i, ∑ x ∈ (univ : Finset (B × B)).erase (j0, j0), 1) + ∑ i : Fin k, (i : ℕ)
      = Fintype.card (Fin k × B) * e := by
    have h1 : ∀ i : Fin k, ∑ j ∈ Ioi i, ∑ x ∈ (univ : Finset (B × B)).erase (j0, j0), 1 = (k - 1 - (i : ℕ)) * (mm * mm - 1) := by
      intro i
      rw [Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fin.card_Ioi, ← hmm]
      simp
    have h2 : ∑ i : Fin k, (k - 1 - (i : ℕ)) = ∑ i : Fin k, (i : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, Fin.sum_univ_eq_sum_range (fun i => i) k]
      exact Finset.sum_range_reflect (fun i => i) k
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, h2, Fintype.card_prod, Fintype.card_fin, ← hmm]
    set T := ∑ i : Fin k, (i : ℕ)
    obtain ⟨w, hw⟩ : ∃ w, mm * mm = w + 1 := ⟨mm * mm - 1, by
      have : 1 ≤ mm * mm := Nat.mul_pos hB0 hB0
      omega⟩
    have h3 : 2 * (T * (mm * mm)) = 2 * (k * mm * e) := by
      calc 2 * (T * (mm * mm)) = (2 * T) * (mm * mm) := by ring
        _ = k * (k - 1) * (mm * mm) := by rw [hT]
        _ = k * mm * ((k - 1) * mm) := by ring
        _ = k * mm * (2 * e) := by rw [he]
        _ = _ := by ring
    have h4 : T * (mm * mm) = k * mm * e := by omega
    rw [← h4, hw, Nat.add_sub_cancel]; ring
  have hke : ∀ i : Fin k, (i : ℕ) ≤ e := by
    intro i
    have h1 := i.2
    have h2 : (k - 1) * 2 ≤ (k - 1) * mm := Nat.mul_le_mul_left _ hmm2
    omega
  have hkey := key_mod (p := p) (t := t) j0 A _ hAalt hhom hke hN
  rw [← hkey]
  change (Int.castRingHom (ZMod p)) _ = _
  rw [← coeff_map]
  congr 1
  have hVm : map (Int.castRingHom (ZMod p)) V = rename (fun i : Fin k => (i, j0))
      (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) (ZMod p))).det := by
    rw [hV, Matrix.det_vandermonde, Matrix.det_vandermonde]
    simp
  rw [hFVA]
  simp only [map_mul, map_pow, map_prod, map_X, rename_X, hVm, mul_pow]
  rw [← pow_expand (p := p) (t := t)]
  have hpw : ∀ f : MvPolynomial (Fin k × B) (ZMod p), f ^ (p ^ t) = f ^ (p ^ t - 1) * f := by
    intro f
    conv_lhs => rw [← hQ, pow_succ]
  rw [hpw]
  ring

/-- `D(k, m p^t) / k!` and `D(k, m) / k!` are congruent modulo `p` for even `m > 0` -/
theorem congruence {k m p t e : ℕ} (hp : p.Prime) (hm : Even m) (hm0 : 0 < m) (he : 2 * e = (k - 1) * m) :
    ∃ z z' : ℤ,
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin (m * p ^ t) => p ^ t * e)
        (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin (m * p ^ t)) ℤ))
          = k.factorial * z ∧
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin m => e)
        (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin m) ℤ))
          = k.factorial * z' ∧ (p : ℤ) ∣ z - z' := by
  classical
  obtain ⟨z1, z2, h1, h2, h3⟩ := block_step (k := k) (B := Fin m) (t := t) hp rfl
    (by rw [Fintype.card_fin]; exact hm.mul_right _) (by rwa [Fintype.card_fin]) (p ^ t * e)
  obtain ⟨z3, z4, h4, h5, h6⟩ := power_step (k := k) (B := Fin m) (t := 2 * t) (e := e) hp
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  have e1 : p ^ (2 * t) = p ^ t * p ^ t := by rw [two_mul, pow_add]
  have e2 : p ^ (2 * t) * e = p ^ t * e * p ^ t := by rw [e1]; ring
  rw [e2, e1, h2] at h5
  have hk : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h7 : z2 = z4 := mul_left_cancel₀ hk h5
  refine ⟨z1, z3, ?_, h4, ?_⟩
  · rw [← h1]
    let φ : Fin k × (Fin m × Fin (p ^ t)) ≃ Fin k × Fin (m * p ^ t) := Equiv.prodCongr (Equiv.refl _) finProdFinEquiv
    have h8 := coeff_rename_mapDomain φ φ.injective
      (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × (Fin m × Fin (p ^ t))) ℤ))
      (Finsupp.equivFunOnFinite.symm fun _ => p ^ t * e)
    rw [← h8]
    congr 1
    · ext x
      obtain ⟨y, rfl⟩ := φ.surjective x
      rw [Finsupp.mapDomain_apply φ.injective]
      simp
    · simp only [map_prod, map_sub, rename_X]
      apply Finset.prod_congr rfl; intro i _
      apply Finset.prod_congr rfl; intro j _
      rw [← Equiv.prod_comp (finProdFinEquiv : Fin m × Fin (p ^ t) ≃ Fin (m * p ^ t))]
      apply Finset.prod_congr rfl; intro a _
      rw [← Equiv.prod_comp (finProdFinEquiv : Fin m × Fin (p ^ t) ≃ Fin (m * p ^ t))]
      rfl
  · have h8 : (p : ℤ) ∣ z4 - z3 := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact h6.symm
    have : z1 - z3 = (z1 - z2) + (z4 - z3) := by rw [h7]; ring
    rw [this]
    exact dvd_add h3 h8

/-- the site's graph polynomial, with the two orders of writing each edge reconciled -/
theorem graph_cross {k n : ℕ} (hn : Even n) (c : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k ×ₗ Fin n => c) (graphPolynomial (completeMultipartite k n)) =
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin n => c)
      (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin n) ℤ)) := by
  classical
  have hinj : Function.Injective (toLex : Fin k × Fin n → Fin k ×ₗ Fin n) := toLex.injective
  rw [← coeff_rename_mapDomain toLex hinj]
  congr 1
  · ext x
    obtain ⟨y, rfl⟩ := toLex.surjective x
    rw [Finsupp.mapDomain_apply hinj]
    simp
  · have hadj : ∀ p : (Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n),
        (p.1 < p.2 ∧ (completeMultipartite k n).Adj p.1 p.2) ↔ (ofLex p.1).1 < (ofLex p.2).1 := by
      rintro ⟨v, w⟩
      simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.lt_iff]
      constructor
      · rintro ⟨h1, _, h2⟩
        rcases h1 with h1 | ⟨h1, _⟩
        · exact h1
        · exact (h2.elim (fun h => h h1) (fun h => h h1.symm)).elim
      · intro h
        exact ⟨Or.inl h, fun hvw => h.ne (by rw [hvw]), Or.inl h.ne⟩
    unfold graphPolynomial
    rw [Finset.prod_filter]
    simp only [hadj]
    rw [Fintype.prod_prod_type, ← Equiv.prod_comp toLex, Fintype.prod_prod_type]
    simp only [map_prod, map_sub, rename_X]
    apply Finset.prod_congr rfl; intro i _
    have h1 : ∀ a : Fin n, (∏ y : Fin k ×ₗ Fin n, if (ofLex (toLex (i, a))).1 < (ofLex y).1 then
        (X (toLex (i, a)) - X y : MvPolynomial (Fin k ×ₗ Fin n) ℤ) else 1) =
        ∏ j ∈ Ioi i, ∏ b : Fin n, (X (toLex (i, a)) - X (toLex (j, b))) := by
      intro a
      rw [← Equiv.prod_comp toLex, Fintype.prod_prod_type]
      have h2 : Ioi i = univ.filter (fun j => i < j) := by ext j; simp
      rw [h2, Finset.prod_filter]
      apply Finset.prod_congr rfl; intro j _
      by_cases h : i < j
      · rw [if_pos h]
        exact Finset.prod_congr rfl (fun b _ => if_pos h)
      · rw [if_neg h]
        exact Finset.prod_eq_one (fun b _ => if_neg h)
    rw [Finset.prod_congr rfl (fun a _ => h1 a), Finset.prod_comm]
    apply Finset.prod_congr rfl; intro j _
    apply Finset.prod_congr rfl; intro a _
    have h3 : ∀ b : Fin n, (X (toLex (i, a)) - X (toLex (j, b)) : MvPolynomial (Fin k ×ₗ Fin n) ℤ) =
        (-1) * (X (toLex (j, b)) - X (toLex (i, a))) := by intro b; ring
    rw [Finset.prod_congr rfl (fun b _ => h3 b), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hn.neg_one_pow, one_mul]

theorem Lpoly_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (S : σ → Finset ℚ) (t : σ →₀ ℕ)
    (y : σ → ℚ) (hy : ∀ i, y i ∈ S i) (ht : ∀ i, t i + 1 = (S i).card) :
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).coeff t = 1 ∧
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).totalDegree ≤ t.degree := by
  have hm : MonomialOrder.degLex.Monic
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) :=
    MonomialOrder.Monic.prod (fun i _ => MonomialOrder.Monic.prod
      (fun s _ => MonomialOrder.monic_X_sub_C _ i s))
  have hd : MonomialOrder.degLex.degree
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = t := by
    rw [MonomialOrder.degree_prod_of_regular]
    · simp only [fun i => MonomialOrder.degree_prod_of_regular (m := MonomialOrder.degLex)
        (P := fun s => (X i - C s : MvPolynomial σ ℚ)) (s := (S i).erase (y i))
        (fun s _ => by rw [(MonomialOrder.monic_X_sub_C _ i s).leadingCoeff_eq_one];
                       exact isRegular_one),
        MonomialOrder.degree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (hy _)]
      ext j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp; have := ht j; omega
      · intro b _ hb; simp [hb]
      · simp
    · intro i _
      rw [(MonomialOrder.Monic.prod (fun s _ => MonomialOrder.monic_X_sub_C _ i s)
        : MonomialOrder.degLex.Monic (∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ))).leadingCoeff_eq_one]
      exact isRegular_one
  refine ⟨?_, ?_⟩
  · have := hm.coeff_degree; rwa [hd] at this
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => totalDegree_finsetProd _ _)).trans ?_
    have h1 : ∀ i (s : ℚ), (X i - C s : MvPolynomial σ ℚ).totalDegree ≤ 1 := by
      intro i s
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_C]; simp
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun s _ => h1 i s))).trans ?_
    rw [Finsupp.degree_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    simp [Finset.card_erase_of_mem (hy i)]
    have := ht i; omega

theorem Lpoly_eval {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y z : σ → ℚ)
    (hz : ∀ i, z i ∈ S i) (hyz : z ≠ y) :
    eval z (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
    exact Function.ne_iff.1 hyz
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, hz i⟩)
  simp

theorem Lpoly_eval_self {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    eval y (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) =
      ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  simp [map_prod]

theorem Lpoly_eval_self_ne {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; intro i _
  rw [Finset.prod_ne_zero_iff]; intro s hs
  exact sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hs))

theorem cn_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (f : MvPolynomial σ ℚ)
    (S : σ → Finset ℚ) (t : σ →₀ ℕ) (ht : ∀ i, t i + 1 = (S i).card)
    (hdeg : f.totalDegree ≤ t.degree) :
    f.coeff t = ∑ y ∈ Fintype.piFinset S,
      eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  classical
  set g := f - ∑ y ∈ Fintype.piFinset S,
    C (eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s)) *
      ∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ) with hg
  have hgdeg : g.totalDegree ≤ t.degree := by
    refine (totalDegree_sub _ _).trans (max_le hdeg ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun y hy => ?_))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).2
  have hgev : ∀ z : σ → ℚ, (∀ i, z i ∈ S i) → eval z g = 0 := by
    intro z hz
    rw [hg, map_sub, map_sum, Finset.sum_eq_single z]
    · rw [map_mul, eval_C, Lpoly_eval_self, div_mul_cancel₀ _ (Lpoly_eval_self_ne S z), sub_self]
    · intro y _ hyz
      rw [map_mul, Lpoly_eval S y z hz (Ne.symm hyz), mul_zero]
    · intro h; exact absurd (Fintype.mem_piFinset.2 hz) h
  have hg0 : g.coeff t = 0 := by
    by_contra hne
    have hle : t.degree ≤ g.totalDegree := by
      have := le_totalDegree (mem_support_iff.2 hne)
      rwa [Finsupp.degree_apply]
    obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero g t hne
      (le_antisymm hgdeg hle) S (fun i => by have := ht i; omega)
    exact hev (hgev s hs)
  rw [hg, coeff_sub, coeff_sum] at hg0
  rw [sub_eq_zero] at hg0
  rw [hg0]
  apply Finset.sum_congr rfl
  intro y hy
  rw [coeff_C_mul, (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).1, mul_one]

/-- the exact value of the balanced coefficient for parts of size two -/
theorem base_two (k : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin 2 => k - 1)
      (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin 2) ℤ)) = k.factorial := by
  classical
  set F := (∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin 2) ℤ)) with hF
  have hFr : map (Int.castRingHom ℚ) F =
      ∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (X (j, b) - X (i, a) : MvPolynomial (Fin k × Fin 2) ℚ) := by
    simp [hF]
  have hev : ∀ y : Fin k × Fin 2 → ℚ, eval y (map (Int.castRingHom ℚ) F) =
      ∏ i, ∏ j ∈ Ioi i, ∏ a, ∏ b, (y (j, b) - y (i, a)) := by
    intro y; rw [hFr]; simp [map_prod]
  let φ : Fin k × Fin 2 ≃ Fin k ×ₗ Fin 2 := toLex
  let S0 : Finset ℚ := univ.image (fun i : Fin k => ((i : ℕ) : ℚ))
  have hcast : Function.Injective (fun i : Fin k => ((i : ℕ) : ℚ)) := fun a b h => by
    simpa [Fin.ext_iff] using h
  have hS0 : S0.card = k := by
    rw [Finset.card_image_of_injective _ hcast, Finset.card_univ, Fintype.card_fin]
  have hhom : (map (Int.castRingHom ℚ) F).IsHomogeneous
      (∑ i : Fin k, ∑ j ∈ Ioi i, ∑ a : Fin 2, ∑ b : Fin 2, 1) := by
    rw [hFr]
    refine IsHomogeneous.prod _ _ _ (fun i _ => IsHomogeneous.prod _ _ _ (fun j _ =>
      IsHomogeneous.prod _ _ _ (fun a _ => IsHomogeneous.prod _ _ _ (fun b _ => ?_))))
    exact (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)
  have hdeg : ∑ i : Fin k, ∑ j ∈ Ioi i, ∑ a : Fin 2, ∑ b : Fin 2, 1 = k * 2 * (k - 1) := by
    have h1 : ∀ i : Fin k, ∑ j ∈ Ioi i, ∑ a : Fin 2, ∑ b : Fin 2, 1 = (k - 1 - (i : ℕ)) * 4 := by
      intro i; simp [Fin.card_Ioi]
    have h2 : ∑ i : Fin k, (k - 1 - (i : ℕ)) = ∑ i : Fin k, (i : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, Fin.sum_univ_eq_sum_range (fun i => i) k]
      exact Finset.sum_range_reflect (fun i => i) k
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, h2]
    have := two_mul_sum_fin k
    calc _ = 2 * (2 * ∑ i : Fin k, (i : ℕ)) := by ring
      _ = _ := by rw [this]; ring
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp [hF]
    rw [← C_1, coeff_C, if_pos (Subsingleton.elim _ _)]
  have hcn := cn_coeff (σ := Fin k ×ₗ Fin 2) (rename φ (map (Int.castRingHom ℚ) F)) (fun _ => S0)
    (Finsupp.equivFunOnFinite.symm fun _ => k - 1)
    (fun i => by rw [hS0]; simp; omega)
    (by
      refine (totalDegree_rename_le _ _).trans (hhom.totalDegree_le.trans ?_)
      rw [hdeg, Finsupp.degree_eq_sum]
      simp [Fintype.card_prod, Finset.card_univ])
  have hL : coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k ×ₗ Fin 2 => k - 1) (rename φ (map (Int.castRingHom ℚ) F))
      = ((coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin 2 => k - 1) F : ℤ) : ℚ) := by
    have h1 := coeff_rename_mapDomain φ φ.injective (map (Int.castRingHom ℚ) F)
      (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin 2 => k - 1)
    have h2 : Finsupp.mapDomain φ (Finsupp.equivFunOnFinite.symm fun _ : Fin k × Fin 2 => k - 1) =
        Finsupp.equivFunOnFinite.symm fun _ : Fin k ×ₗ Fin 2 => k - 1 := by
      ext x
      obtain ⟨y, rfl⟩ := φ.surjective x
      rw [Finsupp.mapDomain_apply φ.injective]
      simp
    rw [h2, coeff_map] at h1
    exact h1
  rw [hL] at hcn
  have hsum : ∑ y ∈ Fintype.piFinset (fun _ : Fin k ×ₗ Fin 2 => S0),
      eval y (rename φ (map (Int.castRingHom ℚ) F)) / ∏ v, ∏ s ∈ S0.erase (y v), (y v - s) =
      ∑ _σ : Equiv.Perm (Fin k), (1 : ℚ) := by
    symm
    apply Finset.sum_of_injOn (fun (σ : Equiv.Perm (Fin k)) (v : Fin k ×ₗ Fin 2) => (((σ (φ.symm v).1 : Fin k) : ℕ) : ℚ))
    · intro σ _ τ _ h
      apply Equiv.ext; intro i
      have := congrFun h (φ (i, 0))
      simp only [Equiv.symm_apply_apply] at this
      exact hcast this
    · intro σ _
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro v
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro y hy hni
      rw [Fintype.mem_piFinset] at hy
      rw [eval_rename, hev]
      by_contra hne
      apply hni
      have hne1 := (div_ne_zero_iff.mp hne).1
      have hcol : ∀ i j a b, i ≠ j → y (φ (i, a)) ≠ y (φ (j, b)) := by
        have h0 : ∀ i j a b, i < j → y (φ (j, b)) - y (φ (i, a)) ≠ 0 := by
          intro i j a b hij
          have h1 := Finset.prod_ne_zero_iff.mp hne1 i (Finset.mem_univ _)
          have h2 := Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_Ioi.mpr hij)
          have h3 := Finset.prod_ne_zero_iff.mp h2 a (Finset.mem_univ _)
          exact Finset.prod_ne_zero_iff.mp h3 b (Finset.mem_univ _)
        intro i j a b hij h
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact h0 i j a b h1 (by rw [h, sub_self])
        · exact h0 j i b a h1 (by rw [h, sub_self])
      have hex : ∀ v, ∃ i : Fin k, ((i : ℕ) : ℚ) = y v := by
        intro v
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hy v)
        exact ⟨i, hi⟩
      choose g hg using hex
      have hinj : Function.Injective (fun i => g (φ (i, 0))) := by
        intro i j hij
        by_contra hne'
        apply hcol i j 0 0 hne'
        rw [← hg, ← hg]
        exact congrArg (fun i : Fin k => ((i : ℕ) : ℚ)) hij
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
      refine ⟨σ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext v
      obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective v
      simp only [Equiv.symm_apply_apply]
      obtain ⟨j, hj⟩ := σ.surjective (g (φ (i, a)))
      have hj' : g (φ (j, 0)) = g (φ (i, a)) := hj
      by_cases hij : j = i
      · subst hij
        rw [hj, hg]
      · exact (hcol j i 0 a hij (by rw [← hg, ← hg, hj'])).elim
    · intro σ _
      let c : Fin k → ℚ := fun i => (((σ i : Fin k) : ℕ) : ℚ)
      have hc : Function.Injective c := hcast.comp σ.injective
      rw [eval_rename, hev]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      have hden : ∏ v : Fin k ×ₗ Fin 2, ∏ s ∈ S0.erase (((σ (φ.symm v).1 : Fin k) : ℕ) : ℚ),
          ((((σ (φ.symm v).1 : Fin k) : ℕ) : ℚ) - s) = ∏ i, ∏ j ∈ Ioi i, ∏ _a : Fin 2, ∏ _b : Fin 2, (c j - c i) := by
        rw [← Equiv.prod_comp φ, Fintype.prod_prod_type]
        simp only [Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : ∀ i, ∏ s ∈ S0.erase (((σ i : Fin k) : ℕ) : ℚ), ((((σ i : Fin k) : ℕ) : ℚ) - s) =
            ∏ j ∈ ({i}ᶜ : Finset (Fin k)), (c i - c j) := by
          intro i
          have h2 : S0.erase (((σ i : Fin k) : ℕ) : ℚ) = ({i}ᶜ : Finset (Fin k)).image c := by
            ext s
            simp only [S0, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
              Finset.mem_singleton, c]
            constructor
            · rintro ⟨hs, j, rfl⟩
              refine ⟨σ.symm j, fun h => hs ?_, by simp⟩
              rw [← h]; simp
            · rintro ⟨j, hj, rfl⟩
              exact ⟨fun h => hj (hc h), σ j, rfl⟩
          rw [h2, Finset.prod_image (fun a _ b _ h => hc h)]
        rw [Finset.prod_pow, Finset.prod_congr rfl (fun i _ => h1 i),
          ← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => c i - c j), ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro i _
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro j _
        ring
      rw [hden]
      symm
      apply div_self
      refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj =>
        Finset.prod_ne_zero_iff.mpr (fun _ _ => Finset.prod_ne_zero_iff.mpr (fun _ _ => ?_))))
      exact sub_ne_zero.mpr (fun h => (Finset.mem_Ioi.mp hj).ne' (hc h))
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcn
  exact_mod_cast hcn

/-- if the balanced coefficient vanishes for `n = m p^t`, then `p k!` divides the one for `m` -/
theorem graph_step {k m p t : ℕ} (hp : p.Prime) (hm : Even m) (hm0 : 0 < m)
    (h0 : (graphPolynomial (completeMultipartite k (m * p ^ t))).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * (m * p ^ t) / 2) = 0) :
    ((p * k.factorial : ℕ) : ℤ) ∣ (graphPolynomial (completeMultipartite k m)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * m / 2) := by
  obtain ⟨r, hr⟩ := hm
  have he : 2 * ((k - 1) * r) = (k - 1) * m := by rw [hr]; ring
  have e1 : (k - 1) * m / 2 = (k - 1) * r := by omega
  have e2 : (k - 1) * (m * p ^ t) / 2 = p ^ t * ((k - 1) * r) := by
    have : (k - 1) * (m * p ^ t) = 2 * (p ^ t * ((k - 1) * r)) := by rw [hr]; ring
    omega
  have hm' : Even m := ⟨r, hr⟩
  obtain ⟨z, z', h1, h2, h3⟩ := congruence (k := k) (t := t) hp hm' hm0 he
  rw [e2, graph_cross (hm'.mul_right _), h1] at h0
  rw [e1, graph_cross hm', h2]
  have hk : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hz : z = 0 := (mul_eq_zero.mp h0).resolve_left hk
  rw [hz, zero_sub, dvd_neg] at h3
  obtain ⟨w, hw⟩ := h3
  exact ⟨w, by rw [hw]; push_cast; ring⟩

/-- the balanced coefficient is nonzero for every `k` when `n` is twice a prime power -/
theorem twice_prime_power {k p t : ℕ} (hp : p.Prime) :
    (graphPolynomial (completeMultipartite k (2 * p ^ t))).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * (2 * p ^ t) / 2) ≠ 0 := by
  intro h0
  have h := graph_step hp even_two two_pos h0
  rw [graph_cross even_two, Nat.mul_div_cancel _ two_pos, base_two] at h
  have h1 : p * k.factorial ∣ k.factorial := by exact_mod_cast h
  have h2 := Nat.le_of_dvd k.factorial_pos h1
  have h3 := hp.two_le
  have h4 := k.factorial_pos
  nlinarith

theorem main : H1 → H2 → OMA.R_mo_468040_R2_H3_R1.H1 := by
  intro h1 h2 k n hk hn he hbd h0
  have hpp : ∀ p s : ℕ, p.Prime → n ≠ 2 * p ^ s := by
    rintro p s hp rfl
    exact twice_prime_power hp h0
  have hst : ∀ p s m : ℕ, p.Prime → 0 < s → 0 < m → Even m → n = m * p ^ s →
      ((p * k.factorial : ℕ) : ℤ) ∣ (graphPolynomial (completeMultipartite k m)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * m / 2) := by
    rintro p s m hp _ hm0 hm rfl
    exact graph_step hp hm hm0 h0
  have n4 := hpp 2 1 Nat.prime_two
  have n8 := hpp 2 2 Nat.prime_two
  have n6 := hpp 3 1 Nat.prime_three
  have n10 := hpp 5 1 Nat.prime_five
  have n14 := hpp 7 1 (by norm_num)
  have n18 := hpp 3 2 Nat.prime_three
  have n22 := hpp 11 1 (by norm_num)
  have n26 := hpp 13 1 (by norm_num)
  norm_num at n4 n8 n6 n10 n14 n18 n22 n26
  obtain ⟨r, hr⟩ := he
  by_cases h4 : 4 ∣ n
  · exact h1 k n hk (by omega) h4 hbd hpp hst h0
  · exact h2 k n hk (by omega) (by omega) hbd hpp hst h0

end OMA.R_mo_468040_R2_H3_R1_H1_R1
