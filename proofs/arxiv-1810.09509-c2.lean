import OMAStatements.S_arxiv_1810_09509_c2
import Mathlib

/-!
Proof of arxiv-1810.09509-c2: for all decomposable plane curves `g(x) = f(y)`, the Hopf algebra
`A(g, f)` of Brown and Tabiri (https://arxiv.org/abs/1810.09509) contains the coordinate ring of
the curve as a quantum homogeneous space.

The construction of `A(g, f)` is theirs, as is the theorem when `g` and `f` have degree at most 5
or are powers of the variable (they use the Diamond Lemma). The argument below is our own.

1. Generating function. The relations of `A(x, a, g)` say exactly that
   `g(x + t a) = g(x) + g(t) a^n` for a central variable `t` (`Rl.gen`, `Rl.of_eval`). Substituting
   elements that commute with `x` and `a` gives the comultiplication (`Rl.delta`), a variant gives
   the antipode (`Rl.antiv`).
2. A representation (`key`). Over a finite free extension `S` of `k[c]` in which
   `g(z) - c = ∏ (z - x_i)`, let `ρ_i` be the value of `x_i` at a point of `S` over `c = 0`, so that
   `g(z) = ∏ (z - ρ_i)` (for monic `g`). On `S^n` let `a` be the cyclic shift and let `x` act by
   `x e_i = x_i e_i - ρ_i e_{i+1}`. Then `(x + t a - x_i) e_i = (t - ρ_i) e_{i+1}`, so going once round
   the cycle gives `g(x + t a) - c = g(t)`. As a module over `k[x]` this is finitely generated and
   torsion free, hence free, and the sum of the coordinates at the chosen point is an invariant form.
3. Tensoring the representations for `g` and `f` gives an `O(C)`-linear map `π : A(g, f) → O(C)`
   with `π(1) = 1` and `ε π = ε` (`exists_proj`).
4. `h ↦ π(h_1)_0 ⊗ S(π(h_1)_1) h_2` is an `O(C)`-linear section of the multiplication map
   `O(C) ⊗ A(g, f) → A(g, f)` (`left_ff`). So `A(g, f)` is projective over `O(C)`, and it is faithfully
   flat because of `π`. The right-hand side follows by the anti-automorphism fixing the generators.
-/

open Polynomial TensorProduct OMA.S_arxiv_1810_09509_c2

namespace QHS

universe u v w

/-- The relations `σ_j`, in any algebra. -/
def Rl {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (g : k[X]) (x a : A) : Prop :=
  ∀ j, 1 ≤ j → j + 1 ≤ g.natDegree →
    ∑ i ∈ Finset.Icc j g.natDegree, g.coeff i • P x a j (i - j) = g.coeff j • a ^ g.natDegree

lemma P_map {A : Type v} {B : Type w} [Semiring A] [Semiring B] (φ : A →+* B) (x a : A) (j i : ℕ) :
    φ (P x a j i) = P (φ x) (φ a) j i := by
  unfold P
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_list_prod, List.map_map]
  congr 2
  funext b
  cases b <;> simp

lemma Rl.map {k : Type u} [Field k] {A : Type v} {B : Type w} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {g : k[X]} {x a : A} (h : Rl g x a) (φ : A →ₐ[k] B) : Rl g (φ x) (φ a) := by
  intro j h1 h2
  have := congrArg φ (h j h1 h2)
  rw [map_sum, map_smul, map_pow] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact (P_map (φ : A →+* B) x a j (i - j)).symm

lemma word_prod {A : Type v} [Ring A] (x a : A) (L : List Bool) :
    (L.map (fun b => if b then C a * X else C x : Bool → A[X])).prod =
      C ((L.map (fun b => if b then a else x)).prod) * X ^ (L.count true) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    cases b
    · simp [mul_assoc]
    · simp only [if_true, List.count_cons_self, C_mul, pow_succ']
      rw [mul_assoc (C a) X, ← mul_assoc X (C _), X_mul_C, mul_assoc, mul_assoc]

lemma pow_expand {A : Type v} [Ring A] (x a : A) (m : ℕ) :
    (C x + C a * X : A[X]) ^ m =
      ∑ w : Fin m → Bool, C (((List.ofFn w).map (fun b => if b then a else x)).prod) *
        X ^ ((List.ofFn w).count true) := by
  have h := (MultilinearMap.mkPiAlgebraFin ℤ m A[X]).map_sum
    (fun (_ : Fin m) (b : Bool) => if b then C a * X else C x)
  simp only [MultilinearMap.mkPiAlgebraFin_apply, Fintype.sum_bool, if_true, Bool.false_eq_true,
    if_false, List.ofFn_const, List.prod_replicate] at h
  rw [add_comm, h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← word_prod, List.map_ofFn]
  rfl

lemma coeff_pow {A : Type v} [Ring A] (x a : A) (m j : ℕ) :
    ((C x + C a * X : A[X]) ^ m).coeff j = if j ≤ m then P x a j (m - j) else 0 := by
  rw [pow_expand, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left, P, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [eq_comm]
  · refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg]
    intro h
    apply hj
    rw [h]
    exact (List.count_le_length).trans (by simp)

lemma P_zero {A : Type v} [Ring A] (x a : A) (i : ℕ) : P x a 0 i = x ^ i := by
  have h := coeff_pow x a i 0
  rw [if_pos (Nat.zero_le _), Nat.sub_zero] at h
  rw [← h, coeff_zero_eq_eval_zero]
  have := (eval₂RingHom' (RingHom.id A) (0 : A) (fun a => Commute.zero_right _)).map_pow
    (C x + C a * X) i
  simpa [eval₂RingHom', eval] using this

lemma P_top {A : Type v} [Ring A] (x a : A) (j : ℕ) : P x a j 0 = a ^ j := by
  have h := coeff_pow x a j j
  rw [if_pos le_rfl, Nat.sub_self] at h
  rw [← h]
  have := coeff_pow_of_natDegree_le (p := (C x + C a * X : A[X])) (m := j) (n := 1)
    (by
      refine (natDegree_add_le _ _).trans ?_
      refine max_le (by simp) ?_
      exact (natDegree_mul_le).trans (by simpa using natDegree_X_le))
  rw [mul_one] at this
  rw [this]
  simp

lemma coeff_aeval {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (g : k[X]) (x a : A)
    (j : ℕ) : (aeval (C x + C a * X : A[X]) g).coeff j =
      ∑ i ∈ Finset.Icc j g.natDegree, g.coeff i • P x a j (i - j) := by
  rw [aeval_eq_sum_range, finsetSum_coeff]
  simp only [coeff_smul, coeff_pow, smul_ite, smul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- The generating function form of the relations. -/
lemma Rl.gen {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] {g : k[X]} {x a : A}
    (h : Rl g x a) (h0 : g.coeff 0 = 0) :
    aeval (C x + C a * X : A[X]) g =
      C (aeval x g) + g.map (algebraMap k A) * C (a ^ g.natDegree) := by
  ext j
  rw [coeff_aeval, coeff_add, coeff_mul_C, coeff_map, ← Algebra.smul_def, coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_pos rfl, h0, zero_smul, add_zero, aeval_eq_sum_range]
    simp only [P_zero, Nat.sub_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp [Nat.lt_succ_iff]
  · rw [if_neg hj.ne', zero_add]
    rcases Nat.lt_trichotomy j g.natDegree with h1 | h1 | h1
    · exact h j hj h1
    · subst h1
      simp [P_top]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, coeff_eq_zero_of_natDegree_lt h1,
        zero_smul]

/-- Evaluation at an element commuting with the coefficients, as an algebra map. -/
noncomputable def ev {k : Type u} [Field k] {A : Type v} {B : Type w} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) (t : B) (ht : ∀ c, Commute (φ c) t) : A[X] →ₐ[k] B :=
  { eval₂RingHom' (φ : A →+* B) t ht with
    commutes' := fun r => by
      change eval₂ (φ : A →+* B) t (algebraMap k A[X] r) = _
      rw [Polynomial.algebraMap_apply, eval₂_C]
      simp }

/-- Substituting a commuting element for the variable. -/
lemma Rl.subst {k : Type u} [Field k] {A : Type v} {B : Type w} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {g : k[X]} {x a : A} (h : Rl g x a) (h0 : g.coeff 0 = 0) (φ : A →ₐ[k] B) (t : B)
    (ht : ∀ c, Commute (φ c) t) :
    aeval (φ x + φ a * t) g = φ (aeval x g) + aeval t g * φ a ^ g.natDegree := by
  have h1 := congrArg (ev φ t ht) (h.gen h0)
  rw [← aeval_algHom_apply] at h1
  have e1 : ev φ t ht (C x + C a * X) = φ x + φ a * t := by
    have : ∀ p, ev φ t ht p = eval₂ (φ : A →+* B) t p := fun _ => rfl
    rw [map_add, map_mul, this, this, this]; simp
  have e2 : ∀ c, ev φ t ht (C c) = φ c := fun c => by
    change eval₂ (φ : A →+* B) t (C c) = _; simp
  have e3 : ev φ t ht (g.map (algebraMap k A)) = aeval t g := by
    change eval₂ (φ : A →+* B) t _ = _
    rw [eval₂_map, aeval_def]
    congr 1
    ext c; simp
  rw [e1, map_add, map_mul, e2, e2, e3, map_pow] at h1
  exact h1

lemma vanish {k : Type u} [Field k] [Infinite k] {A : Type v} [Ring A] [Algebra k A] (p : A[X])
    (hp : ∀ τ : k, ∑ j ∈ Finset.range (p.natDegree + 1), τ ^ j • p.coeff j = 0) : p = 0 := by
  ext j
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  by_cases hj : j < p.natDegree + 1
  · have hq : ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j)) = (0 : k[X]) := by
      apply Polynomial.funext
      intro τ
      rw [eval_finsetSum, eval_zero, ← map_zero φ, ← hp τ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, map_smul, smul_eq_mul, mul_comm]
    have := congrArg (fun q => q.coeff j) hq
    simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_ite_eq' , if_pos (Finset.mem_range.2 hj)] at this
    exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- The converse: it is enough to know the identity `g(x + τ a) = w + g(τ) d` for all scalars. -/
lemma Rl.of_eval {k : Type u} [Field k] [Infinite k] {A : Type v} [Ring A] [Algebra k A] {g : k[X]}
    {x a : A} (w d : A) (h : ∀ τ : k, aeval (x + τ • a) g = w + g.eval τ • d)
    (hn : 1 ≤ g.natDegree) : Rl g x a := by
  set p : A[X] := aeval (C x + C a * X : A[X]) g - C w - g.map (algebraMap k A) * C d with hpdef
  have hp : p = 0 := by
    apply vanish (k := k)
    intro τ
    have hc : ∀ c : A, Commute ((AlgHom.id k A) c) (algebraMap k A τ) := fun c =>
      (Algebra.commutes τ c).symm
    have h1 : ∑ j ∈ Finset.range (p.natDegree + 1), τ ^ j • p.coeff j =
        ev (AlgHom.id k A) (algebraMap k A τ) hc p := by
      change _ = eval₂ _ _ p
      rw [eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_pow]
      exact (hc _).symm.pow_left i |>.eq
    have e2 : ∀ c, ev (AlgHom.id k A) (algebraMap k A τ) hc (C c) = c := fun c => by
      change eval₂ _ _ (C c) = _; simp
    have e4 : ev (AlgHom.id k A) (algebraMap k A τ) hc X = algebraMap k A τ := by
      change eval₂ _ _ X = _; simp
    have e3 : ev (AlgHom.id k A) (algebraMap k A τ) hc (g.map (algebraMap k A)) =
        algebraMap k A (g.eval τ) := by
      change eval₂ _ _ _ = _
      rw [eval₂_map, ← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_def]
      rfl
    rw [h1, hpdef, map_sub, map_sub, map_mul, ← aeval_algHom_apply, map_add, map_mul, e2, e2, e2,
      e2, e3, e4, ← Algebra.commutes, ← Algebra.smul_def, h τ, ← Algebra.smul_def]
    abel
  have hj : ∀ j, 1 ≤ j → ∑ i ∈ Finset.Icc j g.natDegree, g.coeff i • P x a j (i - j) =
      g.coeff j • d := by
    intro j hj
    have := congrArg (fun q => q.coeff j) hp
    simp only [hpdef, coeff_sub, coeff_aeval, coeff_C, coeff_mul_C, coeff_map, coeff_zero] at this
    rw [if_neg (by omega), sub_zero, sub_eq_zero, ← Algebra.smul_def] at this
    exact this
  have hd : a ^ g.natDegree = d := by
    have := hj g.natDegree hn
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, P_top] at this
    have hl : g.coeff g.natDegree ≠ 0 := by
      have : g ≠ 0 := by rintro rfl; simp at hn
      simpa using this
    exact smul_right_injective A hl this
  intro j h1 _
  rw [hd]
  exact hj j h1

section lifts

variable {k : Type u} [Field k]

/-- `g(1 ⊗ x + u ⊗ a) = 1 ⊗ g(x) + g(u) ⊗ a^n`. -/
lemma Rl.sub {A : Type v} {B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {g : k[X]}
    {x a : B} (h : Rl g x a) (h0 : g.coeff 0 = 0) (t : A) :
    aeval ((1 : A) ⊗ₜ[k] x + t ⊗ₜ[k] a) g =
      (1 : A) ⊗ₜ[k] (aeval x g) + (aeval t g) ⊗ₜ[k] (a ^ g.natDegree) := by
  have h1 := h.subst h0 (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) (t ⊗ₜ[k] (1 : B))
    (fun c => by
      change _ * _ = _ * _
      simp)
  have h2 : aeval (t ⊗ₜ[k] (1 : B)) g = aeval t g ⊗ₜ[k] (1 : B) := by
    have := aeval_algHom_apply (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) t g
    simpa using this
  rw [h2] at h1
  simpa using h1

lemma Rl.delta [Infinite k] {A : Type v} {B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {g : k[X]} {x a : A} {x' a' : B} (h : Rl g x a) (h' : Rl g x' a') (h0 : g.coeff 0 = 0)
    (hn : 1 ≤ g.natDegree) :
    Rl g ((1 : A) ⊗ₜ[k] x' + x ⊗ₜ[k] a') (a ⊗ₜ[k] a') := by
  refine Rl.of_eval ((1 : A) ⊗ₜ[k] aeval x' g + (aeval x g) ⊗ₜ[k] (a' ^ g.natDegree))
    ((a ^ g.natDegree) ⊗ₜ[k] (a' ^ g.natDegree)) (fun τ => ?_) hn
  have h1 : (1 : A) ⊗ₜ[k] x' + x ⊗ₜ[k] a' + τ • (a ⊗ₜ[k] a') =
      (1 : A) ⊗ₜ[k] x' + (x + τ • a) ⊗ₜ[k] a' := by
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul', add_assoc]
  have h2 : aeval (x + τ • a) g = aeval x g + g.eval τ • a ^ g.natDegree := by
    have := h.subst h0 (AlgHom.id k A) (algebraMap k A τ) (fun c => (Algebra.commutes τ c).symm)
    simp only [AlgHom.id_apply] at this
    rw [← Algebra.commutes, ← Algebra.smul_def, aeval_algebraMap_apply_eq_algebraMap_eval,
      ← Algebra.smul_def] at this
    exact this
  rw [h1, h'.sub h0, h2, TensorProduct.add_tmul, TensorProduct.smul_tmul', add_assoc]

/-- The relations for the antipode. -/
lemma Rl.antiv {A : Type v} [Ring A] [Algebra k A]
    {g : k[X]} {x a a' : A} (h : Rl g x a) (h1 : a * a' = 1) (h2 : a' * a = 1)
    (h0 : g.coeff 0 = 0) (τ : k) : aeval (-(x * a') + τ • a') g =
      -(aeval x g * a' ^ g.natDegree) + g.eval τ • a' ^ g.natDegree := by
  have hp : ∀ m : ℕ, a ^ m * a' ^ m = 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a a', h1, one_mul, ih]
  set v : A := -(x * a') + τ • a' with hv
  have hva : v * a = algebraMap k A τ - x := by
    rw [hv, add_mul, neg_mul, mul_assoc, h2, mul_one, smul_mul_assoc, h2,
      Algebra.algebraMap_eq_smul_one]
    abel
  let L : A[X] →ₗ[k] A := lsum (fun j => LinearMap.mulLeft k (v ^ j))
  have hL : ∀ j c, L (monomial j c) = v ^ j * c := fun j c => by
    change (monomial j c).sum (fun j c => LinearMap.mulLeft k (v ^ j) c) = _
    rw [sum_monomial_index _ _ (by simp)]; rfl
  have hLC : ∀ (q : A[X]) c, L (q * C c) = L q * c := by
    intro q c
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
    | monomial j b => rw [monomial_mul_C, hL, hL, mul_assoc]
  have hLX : ∀ (q : A[X]), L (q * X) = v * L q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, mul_add]
    | monomial j b => rw [monomial_mul_X, hL, hL, ← mul_assoc, pow_succ']
  have hLp : ∀ i, L ((C x + C a * X) ^ i) = algebraMap k A (τ ^ i) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, pow_zero, map_one (algebraMap k A), ← monomial_zero_one, hL]; simp
    | succ i ih =>
      rw [pow_succ, mul_add, map_add, hLC, ← mul_assoc, hLX, hLC, ih, Algebra.commutes (τ ^ i) a,
        ← mul_assoc, hva, sub_mul, ← map_mul,
        Algebra.commutes (τ ^ i) x, ← pow_succ']
      abel
  have h3 : L (aeval (C x + C a * X : A[X]) g) = algebraMap k A (g.eval τ) := by
    rw [aeval_eq_sum_range, map_sum, eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hLp, map_mul, Algebra.smul_def]
  have h4 : L (g.map (algebraMap k A)) = aeval v g := by
    rw [aeval_eq_sum_range]
    conv_lhs => rw [as_sum_range' (g.map (algebraMap k A)) (g.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL, coeff_map, ← Algebra.commutes, ← Algebra.smul_def]
  have h5 : L (C (aeval x g)) = aeval x g := by
    rw [← monomial_zero_left, hL]; simp
  rw [h.gen h0, map_add, h5, hLC, h4] at h3
  have h6 : aeval v g * a ^ g.natDegree = algebraMap k A (g.eval τ) - aeval x g := by
    rw [← h3]; abel
  have h7 : aeval v g * a ^ g.natDegree * a' ^ g.natDegree =
      (algebraMap k A (g.eval τ) - aeval x g) * a' ^ g.natDegree := by rw [h6]
  rw [mul_assoc, hp, mul_one, sub_mul, ← Algebra.smul_def] at h7
  rw [h7]; abel

lemma Rl.anti [Infinite k] {A : Type v} [Ring A] [Algebra k A]
    {g : k[X]} {x a a' : A} (h : Rl g x a) (h1 : a * a' = 1) (h2 : a' * a = 1)
    (h0 : g.coeff 0 = 0) (hn : 1 ≤ g.natDegree) : Rl g (-(x * a')) a' :=
  Rl.of_eval _ _ (h.antiv h1 h2 h0) hn

lemma aeval_op {A : Type v} [Ring A] [Algebra k A] (g : k[X]) (x : A) :
    aeval (MulOpposite.op x) g = MulOpposite.op (aeval x g) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.op_sum]
  simp

lemma ofFn_rev' {n : ℕ} (w : Fin n → Bool) :
    List.ofFn (w ∘ Fin.rev) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega

lemma P_op {A : Type v} [Ring A] (x a : A) (j i : ℕ) :
    P (MulOpposite.op x) (MulOpposite.op a) j i = MulOpposite.op (P x a j i) := by
  unfold P
  rw [Finset.op_sum]
  refine Finset.sum_bij' (fun w _ => w ∘ Fin.rev) (fun w _ => w ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ofFn_rev', List.count_reverse]
    exact hw.2
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ofFn_rev', List.count_reverse]
    exact hw.2
  · intro w _; ext i; simp
  · intro w _; ext i; simp
  · intro w _
    rw [ofFn_rev', MulOpposite.op_list_prod, List.map_map, List.map_reverse, List.reverse_reverse]
    congr 2
    funext b
    cases b <;> simp

lemma Rl.op {A : Type v} [Ring A] [Algebra k A] {g : k[X]} {x a : A} (h : Rl g x a) :
    Rl g (MulOpposite.op x) (MulOpposite.op a) := by
  intro j h1 h2
  have := congrArg MulOpposite.op (h j h1 h2)
  rw [Finset.op_sum] at this
  simp only [MulOpposite.op_smul, MulOpposite.op_pow] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [P_op]

lemma half_ind (g : k[X]) (T : Subalgebra k (Half g)) (h : ∀ s, Half.gen g s ∈ T) : T = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (HalfRel g) z
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact T.algebraMap_mem r
  | grade1 s => exact h s
  | mul a b ha hb => rw [map_mul]; exact T.mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact T.add_mem ha hb

lemma half_rl (g : k[X]) : Rl g (Half.gen g Gen.x) (Half.gen g Gen.a) := by
  intro j h1 h2
  have := RingQuot.mkAlgHom_rel k (HalfRel.sigma (g := g) j h1 h2)
  rw [map_sum, map_smul, map_pow] at this
  rw [Half.gen, Half.gen, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact (P_map ((RingQuot.mkAlgHom k (HalfRel g) : FreeAlgebra k Gen →ₐ[k] Half g) :
    FreeAlgebra k Gen →+* Half g) _ _ j (i - j)).symm

lemma half_ai (g : k[X]) : Half.gen g Gen.a * Half.gen g Gen.ainv = 1 := by
  have := RingQuot.mkAlgHom_rel k (HalfRel.mul_inv (g := g))
  rwa [map_mul, map_one] at this

lemma half_ia (g : k[X]) : Half.gen g Gen.ainv * Half.gen g Gen.a = 1 := by
  have := RingQuot.mkAlgHom_rel k (HalfRel.inv_mul (g := g))
  rwa [map_mul, map_one] at this

lemma half_lift {Q : Type v} [Ring Q] [Algebra k Q] (g : k[X]) (q : Gen → Q)
    (h1 : q Gen.a * q Gen.ainv = 1) (h2 : q Gen.ainv * q Gen.a = 1)
    (h3 : Rl g (q Gen.x) (q Gen.a)) :
    ∃ φ : Half g →ₐ[k] Q, ∀ s, φ (Half.gen g s) = q s := by
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k q, ?_⟩, fun s => ?_⟩
  · intro _ _ h
    cases h with
    | mul_inv => rw [map_mul, map_one]; simpa using h1
    | inv_mul => rw [map_mul, map_one]; simpa using h2
    | sigma j h4 h5 =>
      rw [map_sum, map_smul, map_pow]
      have h6 := h3 j h4 h5
      have e : ∀ s, (FreeAlgebra.lift k q) (FreeAlgebra.ι k s) = q s := fun s => by simp
      rw [e, ← h6]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      congr 1
      have := P_map ((FreeAlgebra.lift k q : FreeAlgebra k Gen →ₐ[k] Q) : _ →+* Q)
        (FreeAlgebra.ι k Gen.x) (FreeAlgebra.ι k Gen.a) j (i - j)
      refine this.trans ?_
      congr 1
      · exact e _
      · exact e _
  · rw [Half.gen, RingQuot.liftAlgHom_mkAlgHom_apply]; simp

variable (g f : k[X])

noncomputable instance instRingAA : Ring (AA g f) := Algebra.semiringToRing k

/-- `A(x, a, g) → A(g, f)`. -/
noncomputable def inl : Half g →ₐ[k] AA g f :=
  (RingQuot.mkAlgHom k (GlueRel g f)).comp Algebra.TensorProduct.includeLeft

/-- `A(y, b, f) → A(g, f)`. -/
noncomputable def inr : Half f →ₐ[k] AA g f :=
  (RingQuot.mkAlgHom k (GlueRel g f)).comp Algebra.TensorProduct.includeRight

lemma inl_gen (s : Gen) : inl g f (Half.gen g s) = AA.left g f s := rfl
lemma inr_gen (s : Gen) : inr g f (Half.gen f s) = AA.right g f s := rfl

lemma aa_ind (T : Subalgebra k (AA g f)) (hl : ∀ s, AA.left g f s ∈ T)
    (hr : ∀ s, AA.right g f s ∈ T) : T = ⊤ := by
  have h1 : T.comap (inl g f) = ⊤ := half_ind g _ fun s => hl s
  have h2 : T.comap (inr g f) = ⊤ := half_ind f _ fun s => hr s
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (GlueRel g f) z
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact T.zero_mem
  | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
  | tmul p q =>
    have h3 : p ⊗ₜ[k] q = (p ⊗ₜ[k] (1 : Half f)) * ((1 : Half g) ⊗ₜ[k] q) := by simp
    rw [h3, map_mul]
    refine T.mul_mem ?_ ?_
    · have : p ∈ T.comap (inl g f) := by rw [h1]; trivial
      exact this
    · have : q ∈ T.comap (inr g f) := by rw [h2]; trivial
      exact this

variable {g f}

lemma aa_ext {Q : Type v} [Semiring Q] [Algebra k Q] {φ ψ : AA g f →ₐ[k] Q}
    (hl : ∀ s, φ (AA.left g f s) = ψ (AA.left g f s))
    (hr : ∀ s, φ (AA.right g f s) = ψ (AA.right g f s)) : φ = ψ := by
  have := aa_ind g f (AlgHom.equalizer φ ψ) hl hr
  apply AlgHom.ext
  intro z
  have hz : z ∈ AlgHom.equalizer φ ψ := by rw [this]; trivial
  exact hz

variable (g f)

lemma aa_rl : Rl g (AA.left g f Gen.x) (AA.left g f Gen.a) := (half_rl g).map (inl g f)
lemma aa_rr : Rl f (AA.right g f Gen.x) (AA.right g f Gen.a) := (half_rl f).map (inr g f)

lemma aa_ai (s : Gen → AA g f) (hs : s = AA.left g f ∨ s = AA.right g f) :
    s Gen.a * s Gen.ainv = 1 ∧ s Gen.ainv * s Gen.a = 1 := by
  rcases hs with rfl | rfl
  · exact ⟨by rw [← inl_gen, ← inl_gen, ← map_mul, half_ai, map_one],
      by rw [← inl_gen, ← inl_gen, ← map_mul, half_ia, map_one]⟩
  · exact ⟨by rw [← inr_gen, ← inr_gen, ← map_mul, half_ai, map_one],
      by rw [← inr_gen, ← inr_gen, ← map_mul, half_ia, map_one]⟩

lemma aa_comm (s t : Gen) : Commute (AA.left g f s) (AA.right g f t) := by
  change _ * _ = _ * _
  rw [AA.left, AA.right, ← map_mul, ← map_mul]
  simp

lemma aa_group : AA.left g f Gen.a ^ g.natDegree = AA.right g f Gen.a ^ f.natDegree := by
  have := RingQuot.mkAlgHom_rel k (GlueRel.group (g := g) (f := f))
  rw [← inl_gen, ← inr_gen, ← map_pow, ← map_pow]
  exact this

lemma aa_curve : aeval (AA.left g f Gen.x) g = aeval (AA.right g f Gen.x) f := by
  have := RingQuot.mkAlgHom_rel k (GlueRel.curve (g := g) (f := f))
  rw [← inl_gen, ← inr_gen, aeval_algHom_apply, aeval_algHom_apply]
  exact this

lemma comm_inv {Q : Type v} [Ring Q] {x b b' : Q} (h : Commute x b) (h1 : b * b' = 1)
    (h2 : b' * b = 1) : Commute x b' := by
  change x * b' = b' * x
  calc x * b' = b' * b * (x * b') := by rw [h2, one_mul]
    _ = b' * (b * x) * b' := by noncomm_ring
    _ = b' * (x * b) * b' := by rw [h.eq]
    _ = b' * x * (b * b') := by noncomm_ring
    _ = b' * x := by rw [h1, mul_one]

lemma aa_lift {Q : Type v} [Ring Q] [Algebra k Q] (q r : Gen → Q)
    (hq : q Gen.a * q Gen.ainv = 1 ∧ q Gen.ainv * q Gen.a = 1)
    (hr : r Gen.a * r Gen.ainv = 1 ∧ r Gen.ainv * r Gen.a = 1)
    (hq' : Rl g (q Gen.x) (q Gen.a)) (hr' : Rl f (r Gen.x) (r Gen.a))
    (cxx : Commute (q Gen.x) (r Gen.x)) (cxa : Commute (q Gen.x) (r Gen.a))
    (cax : Commute (q Gen.a) (r Gen.x)) (caa : Commute (q Gen.a) (r Gen.a))
    (hab : q Gen.a ^ g.natDegree = r Gen.a ^ f.natDegree)
    (hxy : aeval (q Gen.x) g = aeval (r Gen.x) f) :
    ∃ φ : AA g f →ₐ[k] Q, (∀ s, φ (AA.left g f s) = q s) ∧ ∀ s, φ (AA.right g f s) = r s := by
  obtain ⟨φ₁, h1⟩ := half_lift g q hq.1 hq.2 hq'
  obtain ⟨φ₂, h2⟩ := half_lift f r hr.1 hr.2 hr'
  have c1 : ∀ s t, Commute (q s) (r t) := by
    have hx : ∀ t, Commute (q Gen.x) (r t) := fun t => by
      cases t
      · exact cxx
      · exact cxa
      · exact comm_inv cxa hr.1 hr.2
    have ha : ∀ t, Commute (q Gen.a) (r t) := fun t => by
      cases t
      · exact cax
      · exact caa
      · exact comm_inv caa hr.1 hr.2
    intro s t
    cases s
    · exact hx t
    · exact ha t
    · exact (comm_inv (ha t).symm hq.1 hq.2).symm
  have c2 : ∀ p t, Commute (φ₁ p) (r t) := by
    intro p t
    have := half_ind g ((Subalgebra.centralizer k {r t}).comap φ₁) fun s => by
      rw [Subalgebra.mem_comap, h1, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (c1 s t).symm
    have hp : p ∈ (Subalgebra.centralizer k {r t}).comap φ₁ := by rw [this]; trivial
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at hp
    exact (hp _ rfl).symm
  have c3 : ∀ p p', Commute (φ₁ p) (φ₂ p') := by
    intro p p'
    have := half_ind f ((Subalgebra.centralizer k {φ₁ p}).comap φ₂) fun s => by
      rw [Subalgebra.mem_comap, h2, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (c2 p s)
    have hp : p' ∈ (Subalgebra.centralizer k {φ₁ p}).comap φ₂ := by rw [this]; trivial
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at hp
    exact hp _ rfl
  refine ⟨RingQuot.liftAlgHom k ⟨Algebra.TensorProduct.lift φ₁ φ₂ c3, ?_⟩, fun s => ?_, fun s => ?_⟩
  · intro _ _ h
    cases h with
    | group => simp [h1, h2, hab]
    | curve => simp [← aeval_algHom_apply, h1, h2, hxy]
  · rw [AA.left, RingQuot.liftAlgHom_mkAlgHom_apply]; simp [h1]
  · rw [AA.right, RingQuot.liftAlgHom_mkAlgHom_apply]; simp [h2]

end lifts

/-- The evaluation at `0` of a finite algebra over `k[c]`. -/
lemma exists_aug (k : Type u) [Field k] [IsAlgClosed k] (S : Type u) [CommRing S] [Algebra k[X] S]
    [Module.Finite k[X] S] [Module.Free k[X] S] [Nontrivial S] :
    ∃ ψ : S →+* k, ∀ p : k[X], ψ (algebraMap k[X] S p) = p.eval 0 := by
  have hmax : (RingHom.ker (evalRingHom (0 : k))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)
  have hker : RingHom.ker (algebraMap k[X] S) ≤ RingHom.ker (evalRingHom (0 : k)) := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    have : p = 0 := FaithfulSMul.algebraMap_injective k[X] S (by rw [hp, map_zero])
    rw [this]; exact zero_mem _
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (RingHom.ker (evalRingHom (0 : k))) hker
  let _ := Ideal.Quotient.field Q
  let f : k →+* S ⧸ Q := ((Ideal.Quotient.mk Q).comp (algebraMap k[X] S)).comp C
  have hf : ∀ p : k[X], Ideal.Quotient.mk Q (algebraMap k[X] S p) = f (p.eval 0) := by
    intro p
    have : p - C (p.eval 0) ∈ Q.comap (algebraMap k[X] S) := by
      rw [hQc, RingHom.mem_ker]; simp
    rw [Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq] at this
    exact this
  have hint : f.IsIntegral := by
    have h1 : ((Ideal.Quotient.mk Q).comp (algebraMap k[X] S)).IsIntegral :=
      RingHom.IsIntegral.trans _ _ (algebraMap_isIntegral_iff.2 inferInstance)
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have h2 : (Ideal.Quotient.mk Q).comp (algebraMap k[X] S) = f.comp (evalRingHom (0 : k)) := by
      refine RingHom.ext fun p => ?_
      exact hf p
    rw [h2] at h1
    exact RingHom.IsIntegral.tower_top _ _ h1
  have hb := IsAlgClosed.ringHom_bijective_of_isIntegral f hint
  let e := RingEquiv.ofBijective f hb
  refine ⟨(e.symm : S ⧸ Q →+* k).comp (Ideal.Quotient.mk Q), fun p => ?_⟩
  rw [RingHom.comp_apply, hf]
  exact e.symm_apply_apply _

section cyc

variable {S : Type u} [CommRing S] {n : ℕ} [NeZero n]

/-- The cyclic shift. -/
def shift (S : Type u) [CommRing S] (n : ℕ) [NeZero n] : Module.End S (Fin n → S) where
  toFun v i := v (i - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator with diagonal `x` and off-diagonal `t`. -/
def cyc (x t : Fin n → S) : Module.End S (Fin n → S) where
  toFun v i := x i * v i + t (i - 1) * v (i - 1)
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma cyc_single (x t : Fin n → S) (j : Fin n) (s : S) :
    (cyc x t - algebraMap S _ (x j)) (Pi.single j s) = t j • Pi.single (j + 1) s := by
  ext i
  simp only [cyc, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i - 1 = i
    · have h3 : i = i + 1 := by rw [← sub_eq_iff_eq_add]; exact h2
      rw [h2, ← h3]; ring
    · have h3 : i ≠ i + 1 := fun h => h2 (by rw [sub_eq_iff_eq_add]; exact h)
      rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]; ring
  · rw [Pi.single_eq_of_ne h1]
    by_cases h2 : i - 1 = j
    · have h3 : i = j + 1 := by rw [← sub_eq_iff_eq_add]; exact h2
      subst h3
      rw [h2]; simp
    · have h3 : i ≠ j + 1 := fun h => h2 (by rw [sub_eq_iff_eq_add]; exact h)
      rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]; ring

lemma aeval_sub_C (x t : Fin n → S) (c : S) :
    aeval (cyc x t) (X - C c : S[X]) = cyc x t - algebraMap S _ c := by simp

lemma cyc_prod (x t : Fin n → S) (j : Fin n) (s : S) (l : ℕ) :
    aeval (cyc x t) (∏ i ∈ Finset.range l, (X - C (x (j + (Fin.ofNat n i))) : S[X]))
      (Pi.single j s) =
      (∏ i ∈ Finset.range l, t (j + Fin.ofNat n i)) • Pi.single (j + Fin.ofNat n l) s := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ_comm, map_mul, Module.End.mul_apply, ih, map_smul, aeval_sub_C,
      cyc_single, smul_smul, Finset.prod_range_succ]
    congr 2
    rw [add_assoc]
    congr 1
    ext
    simp [Fin.val_add, Nat.add_mod]

lemma prod_shift {M : Type*} [CommMonoid M] (h : Fin n → M) (j : Fin n) :
    ∏ i ∈ Finset.range n, h (j + Fin.ofNat n i) = ∏ i, h i := by
  rw [Finset.prod_range (fun i => h (j + Fin.ofNat n i))]
  rw [← Equiv.prod_comp (Equiv.addLeft j) h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addLeft]
  congr 2
  ext; simp [Nat.mod_eq_of_lt i.2]

lemma cyc_total (x t : Fin n → S) :
    aeval (cyc x t) (∏ i, (X - C (x i)) : S[X]) = algebraMap S _ (∏ i, t i) := by
  refine LinearMap.pi_ext fun j s => ?_
  have h := cyc_prod x t j s n
  rw [prod_shift (fun i => (X - C (x i) : S[X])), prod_shift] at h
  rw [h, Module.algebraMap_end_apply]
  congr 2
  rw [add_eq_left]
  ext; simp

lemma shift_pow : shift S n ^ n = 1 := by
  have h := cyc_total (0 : Fin n → S) 1
  have h2 : cyc (0 : Fin n → S) 1 = shift S n := by
    ext v i; simp [cyc, shift]
  rw [h2] at h
  simpa using h

end cyc

/-- A splitting of `g₁(z) - c` over a finite free extension of `k[c]`. -/
lemma exists_split (k : Type u) [Field k] (g₁ : k[X]) (hm : g₁.Monic) (n : ℕ) (hn : 1 ≤ n)
    (hd : g₁.natDegree = n) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k[X] S) (_ : Module.Finite k[X] S)
      (_ : Module.Free k[X] S) (_ : Nontrivial S) (x : Fin n → S),
      g₁.map ((algebraMap k[X] S).comp C) - C (algebraMap k[X] S X) = ∏ i, (X - C (x i)) := by
  set p : k[X][X] := g₁.map C - C X with hp
  have hdeg : (C X : k[X][X]).degree < (g₁.map (C : k →+* k[X])).degree := by
    rw [degree_map, degree_eq_natDegree hm.ne_zero, hd]
    exact degree_C_le.trans_lt (by exact_mod_cast hn)
  have hpm : p.Monic := (hm.map C).sub_of_left hdeg
  have hpd : p.natDegree = n := by
    rw [hp, natDegree_sub_eq_left_of_natDegree_lt, natDegree_map, hd]
    rw [natDegree_C, natDegree_map, hd]; exact hn
  obtain ⟨S, i1, i2, i3, i4, i5, hs⟩ := hpm.exists_splits_map
  obtain ⟨m, hm'⟩ := splits_iff_exists_multiset.1 hs
  rw [(hpm.map _).leadingCoeff, C_1, one_mul] at hm'
  have hcard : m.card = n := by
    have h1 := congrArg natDegree hm'
    rw [hpm.natDegree_map, hpd, natDegree_multiset_prod_X_sub_C_eq_card] at h1
    exact h1.symm
  refine ⟨S, i1, i2, i3, i4, i5, fun i => m.toList.get (i.cast (by simp [hcard])), ?_⟩
  have h2 : p.map (algebraMap k[X] S) =
      g₁.map ((algebraMap k[X] S).comp C) - C (algebraMap k[X] S X) := by
    rw [hp, Polynomial.map_sub, Polynomial.map_map, map_C]
  rw [← h2, hm']
  have h3 : (m.map fun a => X - C a).prod = (m.toList.map fun a => X - C a).prod := by
    conv_lhs => rw [← Multiset.coe_toList m]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hl : n = m.toList.length := by simp [hcard]
  rw [h3, ← List.prod_ofFn]
  congr 1
  apply List.ext_get
  · simp [hcard]
  · intro j h1 h2
    simp

/-- The representation of `A(x, a, g)` from which everything follows. -/
lemma key {k : Type u} [Field k] [IsAlgClosed k] (g : k[X]) (hn : 1 ≤ g.natDegree)
    (h0 : g.coeff 0 = 0) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (Xo Ao : Module.End k M)
      (π : M →ₗ[k] k[X]) (m₀ : M),
      Ao ^ g.natDegree = 1 ∧ (∀ τ : k, aeval (Xo + τ • Ao) g = aeval Xo g + g.eval τ • 1) ∧
      (∀ m, π (Xo m) = X * π m) ∧ (∀ m, (π (Ao m)).eval 0 = (π m).eval 0) ∧ π m₀ = 1 := by
  have hg : g ≠ 0 := by rintro rfl; simp at hn
  have hl : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg
  set g₁ : k[X] := C g.leadingCoeff⁻¹ * g with hg₁
  have hgg : g = C g.leadingCoeff * g₁ := by
    rw [hg₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
  have hmon : g₁.Monic := by
    rw [hg₁, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  have hdeg : g₁.natDegree = g.natDegree := by
    rw [hg₁, natDegree_C_mul (inv_ne_zero hl)]
  have h10 : g₁.eval 0 = 0 := by
    rw [hg₁, eval_mul, ← coeff_zero_eq_eval_zero g, h0, mul_zero]
  generalize g.natDegree = n at *
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S, i1, i2, i3, i4, i5, x, hx⟩ := exists_split k g₁ hmon n hn hdeg
  obtain ⟨ψ, hψ⟩ := exists_aug k S
  let _ : Algebra k S := ((algebraMap k[X] S).comp C).toAlgebra
  have hkS : algebraMap k S = (algebraMap k[X] S).comp C := rfl
  have : IsScalarTower k k[X] S := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hkS]; rfl
  have hψk : ∀ r : k, ψ (algebraMap k S r) = r := fun r => by
    rw [hkS, RingHom.comp_apply, hψ, eval_C]
  set c : S := algebraMap k[X] S X with hc
  have hψc : ψ c = 0 := by rw [hc, hψ, eval_X]
  set ρ : Fin n → k := fun i => ψ (x i) with hρ
  have hρg : g₁ = ∏ i, (X - C (ρ i)) := by
    have := congrArg (Polynomial.map ψ) hx
    rw [Polynomial.map_sub, Polynomial.map_map, map_C, hψc, C_0, sub_zero, Polynomial.map_prod] at this
    have h2 : (ψ.comp ((algebraMap k[X] S).comp C)) = RingHom.id k := by
      ext r; exact hψk r
    rw [h2, Polynomial.map_id] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, map_X, map_C]
  set X' : Module.End S (Fin n → S) := cyc x (fun i => -algebraMap k S (ρ i)) with hX'
  have hT : ∀ τ : k, X' + τ • shift S n = cyc x (fun i => algebraMap k S (τ - ρ i)) := by
    intro τ
    refine LinearMap.ext fun v => funext fun i => ?_
    simp only [hX', cyc, shift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, map_sub]
    rw [Algebra.smul_def]
    ring
  have hT1 : ∀ τ : k, aeval (X' + τ • shift S n) g₁ =
      algebraMap S _ c + algebraMap k _ (g₁.eval τ) := by
    intro τ
    have h1 := cyc_total x (fun i => algebraMap k S (τ - ρ i))
    rw [← hT, ← hx, map_sub, aeval_C, ← hkS, aeval_map_algebraMap, sub_eq_iff_eq_add] at h1
    have h2 : ∏ i, algebraMap k S (τ - ρ i) = algebraMap k S (g₁.eval τ) := by
      rw [← map_prod]
      congr 1
      conv_rhs => rw [hρg, eval_prod]
      exact Finset.prod_congr rfl fun i _ => by simp
    rw [h1, h2, add_comm, ← IsScalarTower.algebraMap_apply k S]
  have hT0 : aeval X' g₁ = algebraMap S _ c := by
    have := hT1 0
    rwa [zero_smul, add_zero, h10, map_zero, add_zero] at this
  let Φ : Module.End S (Fin n → S) →ₐ[k] Module.End k (Fin n → S) := Algebra.lsmul k k _
  have hΦ : ∀ F v, Φ F v = F v := fun _ _ => rfl
  set Xo := Φ X' with hXo
  set Ao := Φ (shift S n) with hAo
  have hX1 : ∀ v, aeval Xo g₁ v = c • v := fun v => by
    rw [hXo, aeval_algHom_apply, hT0, hΦ]; rfl
  -- the module over `k[x]`
  let N := Module.AEval' Xo
  let of : (Fin n → S) ≃ₗ[k] N := Module.AEval'.of Xo
  have hof : ∀ (p : k[X]) v, p • of v = of (aeval Xo p v) := fun p v => rfl
  have hcof : ∀ (p : k[X]) v, of (p • v) = (p.comp g₁) • of v := by
    intro p v
    rw [hof, aeval_comp]
    congr 1
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, LinearMap.add_apply, hp, hq]
    | monomial j a =>
      rw [aeval_monomial, Module.End.mul_apply]
      have : ∀ j (v : Fin n → S), (aeval Xo g₁ ^ j) v = (X ^ j : k[X]) • v := by
        intro j
        induction j with
        | zero => intro v; simp
        | succ j ih =>
          intro v
          rw [pow_succ, Module.End.mul_apply, hX1, ih, pow_succ, mul_smul, hc, algebraMap_smul]
      rw [this, Module.algebraMap_end_apply, ← C_mul_X_pow_eq_monomial, mul_smul]
      exact algebraMap_smul k[X] a _
  have hfin : Module.Finite k[X] N := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k[X] (Fin n → S)).FG)
    classical
    refine ⟨⟨s.image of, ?_⟩⟩
    rw [eq_top_iff]
    rintro m -
    obtain ⟨v, rfl⟩ := of.surjective m
    have hv : v ∈ Submodule.span k[X] (s : Set (Fin n → S)) := by rw [hs]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul p v _ h1 => rw [hcof]; exact Submodule.smul_mem _ _ h1
  have htf1 : ∀ (b : k) (m : N), (X - C b : k[X]) • m = 0 → m = 0 := by
    intro b m hm
    obtain ⟨v, rfl⟩ := of.surjective m
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := g₁)
    have h1 : (g₁ - C (g₁.eval b)) • of v = 0 := by
      rw [hq, mul_comm, mul_smul, hm, smul_zero]
    have h2 : (g₁ - C (g₁.eval b)) = (X - C (g₁.eval b) : k[X]).comp g₁ := by simp
    rw [h2, ← hcof, map_eq_zero_iff _ of.injective] at h1
    rw [smul_eq_zero_iff_right (X_sub_C_ne_zero _)] at h1
    rw [h1, map_zero]
  have htf : Module.IsTorsionFree k[X] N := by
    refine ⟨fun q hq => ?_⟩
    have hq0 : q ≠ 0 := hq.ne_zero
    have hz : ∀ m : N, q • m = 0 → m = 0 := by
      have h1 := (IsAlgClosed.splits q).eq_prod_roots
      have h2 : ∀ (s : Multiset k) (m : N), (s.map (fun a => X - C a)).prod • m = 0 → m = 0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro m hm; simpa using hm
        | cons a s ih =>
          intro m hm
          rw [Multiset.map_cons, Multiset.prod_cons, mul_smul] at hm
          exact ih m (htf1 a _ hm)
      intro m hm
      rw [h1, mul_comm, mul_smul] at hm
      have h3 := h2 _ _ hm
      have h4 : (C q.leadingCoeff⁻¹ * C q.leadingCoeff : k[X]) • m = 0 := by
        rw [mul_smul, h3, smul_zero]
      rwa [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hq0), C_1, one_smul] at h4
    intro m m' h
    have : q • (m - m') = 0 := by rw [smul_sub]; exact sub_eq_zero.2 h
    exact sub_eq_zero.1 (hz _ this)
  have hfree : Module.Free k[X] N := Module.free_of_finite_type_torsion_free'
  -- the functional
  let ψk : S →ₐ[k] k := { ψ with commutes' := hψk }
  let lam : (Fin n → S) →ₗ[k] k := ∑ i, ψk.toLinearMap ∘ₗ LinearMap.proj i
  have hlam : ∀ v, lam v = ∑ i, ψ (v i) := fun v => by
    simp only [lam, LinearMap.sum_apply]; rfl
  have hlamA : ∀ v, lam (Ao v) = lam v := by
    intro v
    rw [hlam, hlam, hAo]
    simp only [hΦ, shift, LinearMap.coe_mk, AddHom.coe_mk]
    exact Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => ψ (v i))
  have hlamX : ∀ v, lam (Xo v) = 0 := by
    intro v
    rw [hlam, hXo]
    simp only [hΦ, hX', cyc, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, map_neg, hψk,
      Finset.sum_add_distrib]
    have he := Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => -ρ i * ψ (v i))
    simp only [Equiv.subRight_apply] at he
    rw [he]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by simp [hρ]
  have hlamp : ∀ (p : k[X]) v, lam (aeval Xo p v) = p.eval 0 * lam v := by
    intro p v
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
    have h1 : p = X * q + C (p.coeff 0) := by rw [← hq]; ring
    conv_lhs => rw [h1]
    rw [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, map_add, Module.End.mul_apply,
      hlamX, zero_add, Module.algebraMap_end_apply, map_smul, smul_eq_mul, coeff_zero_eq_eval_zero]
  let b := Module.Free.chooseBasis k[X] N
  let pj : N →ₗ[k[X]] k[X] := b.constr k[X] (fun i => C (lam (of.symm (b i))))
  have hpj : ∀ m : N, (pj m).eval 0 = lam (of.symm m) := by
    intro m
    have hm : m ∈ Submodule.span k[X] (Set.range b) := by rw [b.span_eq]; trivial
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      simp only [pj, Module.Basis.constr_basis, eval_C]
    | zero => simp
    | add v w _ _ h1 h2 => rw [map_add, eval_add, h1, h2, map_add, map_add]
    | smul p v _ h1 =>
      rw [map_smul, smul_eq_mul, eval_mul, h1]
      obtain ⟨v, rfl⟩ := of.surjective v
      rw [hof, of.symm_apply_apply, of.symm_apply_apply, hlamp]
  have hex : ∃ i, lam (of.symm (b i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : pj = 0 := b.ext fun i => by
      simp only [pj, Module.Basis.constr_basis, hcon i, C_0, LinearMap.zero_apply]
    have h2 := hpj (of (Pi.single 0 1))
    rw [h1, LinearMap.zero_apply, eval_zero, of.symm_apply_apply, hlam,
      Finset.sum_eq_single 0] at h2
    · simp at h2
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨i, hi⟩ := hex
  refine ⟨Fin n → S, inferInstance, inferInstance, Xo, Ao,
    (pj.restrictScalars k) ∘ₗ of.toLinearMap,
    of.symm ((C (lam (of.symm (b i)))⁻¹ : k[X]) • b i), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAo, ← map_pow, shift_pow, map_one]
  · intro τ
    have h1 : ∀ T : Module.End k (Fin n → S), aeval T g = g.leadingCoeff • aeval T g₁ := by
      intro T
      conv_lhs => rw [hgg]
      rw [map_mul, aeval_C, Algebra.smul_def]
    have h2 : g.eval τ = g.leadingCoeff * g₁.eval τ := by
      conv_lhs => rw [hgg]
      rw [eval_mul, eval_C]
    have h3 : Xo + τ • Ao = Φ (X' + τ • shift S n) := by rw [map_add, map_smul]
    rw [h1, h1, h3, hXo, aeval_algHom_apply, aeval_algHom_apply, hT1, hT0, map_add, smul_add, h2,
      mul_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one (R := k)]
  · intro m
    have : of (Xo m) = (X : k[X]) • of m := by rw [hof, aeval_X]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars]
    rw [this, map_smul, smul_eq_mul]
  · intro m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars]
    rw [hpj, hpj, of.symm_apply_apply, of.symm_apply_apply, hlamA]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars,
      LinearEquiv.apply_symm_apply]
    rw [map_smul, smul_eq_mul]
    simp only [pj, Module.Basis.constr_basis]
    rw [← C_mul, inv_mul_cancel₀ hi, C_1]

section hopf

variable {k : Type u} [Field k] (g f : k[X])

/-- `s` is one of the two families of generators. -/
def IsG (s : Gen → AA g f) : Prop := s = AA.left g f ∨ s = AA.right g f

/-- The structure maps of the Hopf algebra. -/
structure HData where
  Δ : AA g f →ₐ[k] AA g f ⊗[k] AA g f
  ε : AA g f →ₐ[k] k
  S : AA g f →ₐ[k] (AA g f)ᵐᵒᵖ
  T : AA g f →ₐ[k] (AA g f)ᵐᵒᵖ
  Δx : ∀ s, IsG g f s → Δ (s Gen.x) = 1 ⊗ₜ[k] s Gen.x + s Gen.x ⊗ₜ[k] s Gen.a
  Δa : ∀ s, IsG g f s → Δ (s Gen.a) = s Gen.a ⊗ₜ[k] s Gen.a
  Δi : ∀ s, IsG g f s → Δ (s Gen.ainv) = s Gen.ainv ⊗ₜ[k] s Gen.ainv
  εx : ∀ s, IsG g f s → ε (s Gen.x) = 0
  εa : ∀ s, IsG g f s → ε (s Gen.a) = 1
  εi : ∀ s, IsG g f s → ε (s Gen.ainv) = 1
  Sx : ∀ s, IsG g f s → S (s Gen.x) = MulOpposite.op (-(s Gen.x * s Gen.ainv))
  Sa : ∀ s, IsG g f s → S (s Gen.a) = MulOpposite.op (s Gen.ainv)
  Si : ∀ s, IsG g f s → S (s Gen.ainv) = MulOpposite.op (s Gen.a)
  Tg : ∀ s, IsG g f s → ∀ t, T (s t) = MulOpposite.op (s t)

lemma comm_tmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {p p' : A} {q q' : B}
    (h : Commute p p') (h' : Commute q q') : Commute (p ⊗ₜ[k] q) (p' ⊗ₜ[k] q') := by
  change _ * _ = _ * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h.eq, h'.eq]

lemma comm_op {A : Type*} [Ring A] {p p' : A} (h : Commute p p') :
    Commute (MulOpposite.op p) (MulOpposite.op p') := by
  change _ * _ = _ * _
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h.eq]

lemma hdata [IsAlgClosed k] (hn : 1 ≤ g.natDegree) (hm : 1 ≤ f.natDegree) (h0 : g.coeff 0 = 0)
    (h0' : f.coeff 0 = 0) : Nonempty (HData g f) := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  have hl := aa_ai g f (AA.left g f) (Or.inl rfl)
  have hr := aa_ai g f (AA.right g f) (Or.inr rfl)
  have rl := aa_rl g f
  have rr := aa_rr g f
  have cc := aa_comm g f
  have hab := aa_group g f
  have hxy := aa_curve g f
  have habi : AA.left g f Gen.ainv ^ g.natDegree = AA.right g f Gen.ainv ^ f.natDegree := by
    have hp : ∀ (u v : AA g f), u * v = 1 → ∀ m : ℕ, u ^ m * v ^ m = 1 := fun u v h m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc u v, h, one_mul, ih]
    calc AA.left g f Gen.ainv ^ g.natDegree
        = AA.left g f Gen.ainv ^ g.natDegree *
          (AA.right g f Gen.a ^ f.natDegree * AA.right g f Gen.ainv ^ f.natDegree) := by
          rw [hp _ _ hr.1, mul_one]
      _ = (AA.left g f Gen.ainv ^ g.natDegree * AA.left g f Gen.a ^ g.natDegree) *
          AA.right g f Gen.ainv ^ f.natDegree := by rw [← hab, mul_assoc]
      _ = _ := by rw [hp _ _ hl.2, one_mul]
  -- comultiplication
  let qΔ : (Gen → AA g f) → Gen → AA g f ⊗[k] AA g f := fun s t => match t with
    | Gen.x => 1 ⊗ₜ[k] s Gen.x + s Gen.x ⊗ₜ[k] s Gen.a
    | Gen.a => s Gen.a ⊗ₜ[k] s Gen.a
    | Gen.ainv => s Gen.ainv ⊗ₜ[k] s Gen.ainv
  have c1 : ∀ z : AA g f, Commute 1 z := fun z => Commute.one_left z
  have c1' : ∀ z : AA g f, Commute z 1 := fun z => Commute.one_right z
  obtain ⟨Δ, hΔl, hΔr⟩ := aa_lift g f (qΔ (AA.left g f)) (qΔ (AA.right g f))
    (by constructor <;> simp [qΔ, hl.1, hl.2, Algebra.TensorProduct.one_def])
    (by constructor <;> simp [qΔ, hr.1, hr.2, Algebra.TensorProduct.one_def])
    (rl.delta rl h0 hn) (rr.delta rr h0' hm)
    (((comm_tmul (c1 _) (cc _ _)).add_right (comm_tmul (c1 _) (cc _ _))).add_left
      ((comm_tmul (c1' _) (cc _ _)).add_right (comm_tmul (cc _ _) (cc _ _))))
    ((comm_tmul (c1 _) (cc _ _)).add_left (comm_tmul (cc _ _) (cc _ _)))
    ((comm_tmul (c1' _) (cc _ _)).add_right (comm_tmul (cc _ _) (cc _ _)))
    (comm_tmul (cc _ _) (cc _ _))
    (by simp only [qΔ, Algebra.TensorProduct.tmul_pow, hab])
    (by simp only [qΔ]; rw [rl.sub h0, rr.sub h0', hab, hxy])
  -- counit
  let qε : Gen → k := fun t => match t with
    | Gen.x => 0
    | Gen.a => 1
    | Gen.ainv => 1
  have rε : ∀ p : k[X], 1 ≤ p.natDegree → Rl p (qε Gen.x) (qε Gen.a) := fun p hp =>
    Rl.of_eval 0 1 (fun τ => by simp [qε]) hp
  obtain ⟨ε, hεl, hεr⟩ := aa_lift g f qε qε (by simp [qε]) (by simp [qε]) (rε g hn) (rε f hm)
    (Commute.all _ _) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _) (by simp [qε])
    (by simp [qε, ← coeff_zero_eq_eval_zero, h0, h0'])
  -- antipode
  let qS : (Gen → AA g f) → Gen → (AA g f)ᵐᵒᵖ := fun s t => match t with
    | Gen.x => MulOpposite.op (-(s Gen.x * s Gen.ainv))
    | Gen.a => MulOpposite.op (s Gen.ainv)
    | Gen.ainv => MulOpposite.op (s Gen.a)
  have hval : ∀ (p : k[X]) (x a a' : AA g f), Rl p x a → a * a' = 1 → a' * a = 1 →
      p.coeff 0 = 0 → aeval (-(x * a')) p = -(aeval x p * a' ^ p.natDegree) := by
    intro p x a a' h h1 h2 h3
    have := h.antiv h1 h2 h3 0
    rwa [zero_smul, add_zero, ← coeff_zero_eq_eval_zero, h3, zero_smul, add_zero] at this
  obtain ⟨S, hSl, hSr⟩ := aa_lift g f (qS (AA.left g f)) (qS (AA.right g f))
    (by constructor <;> simp [qS, ← MulOpposite.op_mul, hl.1, hl.2])
    (by constructor <;> simp [qS, ← MulOpposite.op_mul, hr.1, hr.2])
    (rl.anti hl.1 hl.2 h0 hn).op (rr.anti hr.1 hr.2 h0' hm).op
    (comm_op (((cc _ _).mul_left (cc _ _)).mul_right
      ((cc _ _).mul_left (cc _ _))).neg_left.neg_right)
    (comm_op ((cc _ _).mul_left (cc _ _)).neg_left)
    (comm_op ((cc _ _).mul_right (cc _ _)).neg_right)
    (comm_op (cc _ _))
    (by simp only [qS, ← MulOpposite.op_pow, habi])
    (by simp only [qS]; rw [aeval_op, aeval_op, hval g _ _ _ rl hl.1 hl.2 h0,
          hval f _ _ _ rr hr.1 hr.2 h0', habi, hxy])
  -- the anti-automorphism
  obtain ⟨T, hTl, hTr⟩ := aa_lift g f (fun t => MulOpposite.op (AA.left g f t))
    (fun t => MulOpposite.op (AA.right g f t))
    (by constructor <;> simp [← MulOpposite.op_mul, hl.1, hl.2])
    (by constructor <;> simp [← MulOpposite.op_mul, hr.1, hr.2])
    rl.op rr.op (comm_op (cc _ _)) (comm_op (cc _ _)) (comm_op (cc _ _)) (comm_op (cc _ _))
    (by simp only [← MulOpposite.op_pow, hab])
    (by rw [aeval_op, aeval_op, hxy])
  refine ⟨⟨Δ, ε, S, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rintro s (rfl | rfl)
  · exact hΔl _
  · exact hΔr _
  · exact hΔl _
  · exact hΔr _
  · exact hΔl _
  · exact hΔr _
  · exact hεl _
  · exact hεr _
  · exact hεl _
  · exact hεr _
  · exact hεl _
  · exact hεr _
  · exact hSl _
  · exact hSr _
  · exact hSl _
  · exact hSr _
  · exact hSl _
  · exact hSr _
  · exact hTl
  · exact hTr

variable {g f}

lemma aa_ext' {Q : Type v} [Semiring Q] [Algebra k Q] {φ ψ : AA g f →ₐ[k] Q}
    (h : ∀ s, IsG g f s → ∀ t, φ (s t) = ψ (s t)) : φ = ψ :=
  aa_ext (h _ (Or.inl rfl)) (h _ (Or.inr rfl))

lemma aa_ind' (T : Subalgebra k (AA g f)) (h : ∀ s, IsG g f s → ∀ t, s t ∈ T) (z : AA g f) :
    z ∈ T := by
  rw [aa_ind g f T (h _ (Or.inl rfl)) (h _ (Or.inr rfl))]; trivial

namespace HData

variable (D : HData g f)

/-- The antipode as a linear map. -/
noncomputable def sg : AA g f →ₗ[k] AA g f :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ D.S.toLinearMap

lemma sg_apply (h : AA g f) : D.sg h = MulOpposite.unop (D.S h) := rfl

lemma sg_mul (h h' : AA g f) : D.sg (h * h') = D.sg h' * D.sg h := by
  rw [sg_apply, map_mul, MulOpposite.unop_mul]; rfl

lemma sg_one : D.sg 1 = 1 := by rw [sg_apply, map_one, MulOpposite.unop_one]

lemma sg_x (s) (hs : IsG g f s) : D.sg (s Gen.x) = -(s Gen.x * s Gen.ainv) := by
  rw [sg_apply, D.Sx s hs, MulOpposite.unop_op]
lemma sg_a (s) (hs : IsG g f s) : D.sg (s Gen.a) = s Gen.ainv := by
  rw [sg_apply, D.Sa s hs, MulOpposite.unop_op]
lemma sg_i (s) (hs : IsG g f s) : D.sg (s Gen.ainv) = s Gen.a := by
  rw [sg_apply, D.Si s hs, MulOpposite.unop_op]

lemma antiL (h : AA g f) : ∀ z : AA g f ⊗[k] AA g f,
    LinearMap.mul' k (AA g f) (D.sg.rTensor (AA g f) (D.Δ h * z)) =
      D.ε h • LinearMap.mul' k (AA g f) (D.sg.rTensor (AA g f) z) := by
  let T : Subalgebra k (AA g f) :=
    { carrier := {h | ∀ z : AA g f ⊗[k] AA g f,
        LinearMap.mul' k (AA g f) (D.sg.rTensor (AA g f) (D.Δ h * z)) =
          D.ε h • LinearMap.mul' k (AA g f) (D.sg.rTensor (AA g f) z)}
      mul_mem' := fun {a b} ha hb z => by
        rw [map_mul D.Δ, mul_assoc, ha, hb, map_mul D.ε, mul_smul]
      add_mem' := fun {a b} ha hb z => by
        rw [map_add, add_mul, map_add, map_add, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun r z => by
        rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul, map_smul]; rfl }
  refine aa_ind' T (fun s hs t z => ?_) h
  have hi := aa_ai g f s hs
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [mul_add, map_add, map_add, hz, hw, map_add, map_add, smul_add]
  | tmul p q =>
    cases t
    · rw [D.Δx s hs, D.εx s hs]
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_x s hs, zero_smul]
      have : D.sg p * -(s Gen.x * s Gen.ainv) * (s Gen.a * q) =
        -(D.sg p * s Gen.x * (s Gen.ainv * s Gen.a) * q) := by noncomm_ring
      rw [this, hi.2]; noncomm_ring
    · rw [D.Δa s hs, D.εa s hs]
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_a s hs, one_smul]
      rw [mul_assoc, ← mul_assoc (s Gen.ainv), hi.2, one_mul]
    · rw [D.Δi s hs, D.εi s hs]
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_i s hs, one_smul]
      rw [mul_assoc, ← mul_assoc (s Gen.a), hi.1, one_mul]

lemma antiR (h : AA g f) : ∀ z : AA g f ⊗[k] AA g f,
    LinearMap.mul' k (AA g f) (D.sg.lTensor (AA g f) (z * D.Δ h)) =
      D.ε h • LinearMap.mul' k (AA g f) (D.sg.lTensor (AA g f) z) := by
  let T : Subalgebra k (AA g f) :=
    { carrier := {h | ∀ z : AA g f ⊗[k] AA g f,
        LinearMap.mul' k (AA g f) (D.sg.lTensor (AA g f) (z * D.Δ h)) =
          D.ε h • LinearMap.mul' k (AA g f) (D.sg.lTensor (AA g f) z)}
      mul_mem' := fun {a b} ha hb z => by
        rw [map_mul D.Δ, ← mul_assoc, hb, ha, map_mul D.ε, mul_comm (D.ε a), mul_smul]
      add_mem' := fun {a b} ha hb z => by
        rw [map_add, mul_add, map_add, map_add, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun r z => by
        rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
          map_smul]; rfl }
  refine aa_ind' T (fun s hs t z => ?_) h
  have hi := aa_ai g f s hs
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [add_mul, map_add, map_add, hz, hw, map_add, map_add, smul_add]
  | tmul p q =>
    cases t
    · rw [D.Δx s hs, D.εx s hs]
      simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_x s hs, D.sg_a s hs, zero_smul]
      noncomm_ring
    · rw [D.Δa s hs, D.εa s hs]
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_a s hs, one_smul]
      rw [mul_assoc, ← mul_assoc (s Gen.a), hi.1, one_mul]
    · rw [D.Δi s hs, D.εi s hs]
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, sg_mul, D.sg_i s hs, one_smul]
      rw [mul_assoc, ← mul_assoc (s Gen.ainv), hi.2, one_mul]

/-- The Hopf algebra structure. -/
noncomputable abbrev hopf : HopfAlgebra k (AA g f) :=
  letI B : Bialgebra k (AA g f) := Bialgebra.ofAlgHom D.Δ D.ε
    (by
      refine aa_ext' fun s hs t => ?_
      cases t
      · simp [D.Δx s hs, D.Δa s hs, TensorProduct.tmul_add, TensorProduct.add_tmul,
          Algebra.TensorProduct.one_def, add_assoc]
      · simp [D.Δa s hs]
      · simp [D.Δi s hs])
    (by
      refine aa_ext' fun s hs t => ?_
      cases t
      · simp [D.Δx s hs, D.εx s hs]
      · simp [D.Δa s hs, D.εa s hs]
      · simp [D.Δi s hs, D.εi s hs])
    (by
      refine aa_ext' fun s hs t => ?_
      cases t
      · simp [D.Δx s hs, D.εx s hs, D.εa s hs]
      · simp [D.Δa s hs, D.εa s hs]
      · simp [D.Δi s hs, D.εi s hs])
  { B with
    antipode := D.sg
    mul_antipode_rTensor_comul := by
      refine LinearMap.ext fun h => ?_
      have := D.antiL h 1
      rw [mul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        sg_one, mul_one, ← Algebra.algebraMap_eq_smul_one] at this
      exact this
    mul_antipode_lTensor_comul := by
      refine LinearMap.ext fun h => ?_
      have := D.antiR h 1
      rw [one_mul, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        sg_one, mul_one, ← Algebra.algebraMap_eq_smul_one] at this
      exact this }

end HData


lemma coord_curve : aeval (Coord.gen g f 0) g = aeval (Coord.gen g f 1) f := by
  have h : ∀ (i : Fin 2) (p : k[X]), aeval (Coord.gen g f i) p =
      Ideal.Quotient.mk _ (aeval (MvPolynomial.X i : MvPolynomial (Fin 2) k) p) := fun i p =>
    aeval_algHom_apply (Ideal.Quotient.mkₐ k _) _ p
  rw [h, h, Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

lemma coord_ind {P : Coord g f → Prop} (h1 : ∀ r : k, P (algebraMap k _ r))
    (h2 : ∀ p q, P p → P q → P (p + q)) (h3 : ∀ i p, P p → P (Coord.gen g f i * p))
    (c : Coord g f) : P c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction p using MvPolynomial.induction_on with
  | C a => exact h1 a
  | add p q hp hq => rw [map_add]; exact h2 _ _ hp hq
  | mul_X p i hp => rw [map_mul, mul_comm]; exact h3 i _ hp

lemma coord_lift {Q : Type v} [Ring Q] [Algebra k Q] (x y : Q) (h : Commute x y)
    (hxy : aeval x g = aeval y f) :
    ∃ i : Coord g f →ₐ[k] Q, i (Coord.gen g f 0) = x ∧ i (Coord.gen g f 1) = y := by
  let s : Set Q := {x, y}
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact h.eq
    · exact h.eq.symm
    · rfl
  let _ : CommRing (Algebra.adjoin k s) := Algebra.adjoinCommRingOfComm k hs
  let x' : Algebra.adjoin k s := ⟨x, Algebra.subset_adjoin (Or.inl rfl)⟩
  let y' : Algebra.adjoin k s := ⟨y, Algebra.subset_adjoin (Or.inr rfl)⟩
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Q :=
    (Algebra.adjoin k s).val.comp (MvPolynomial.aeval ![x', y'])
  have h0 : φ (MvPolynomial.X 0) = x := by simp [φ, x']
  have h1 : φ (MvPolynomial.X 1) = y := by simp [φ, y']
  refine ⟨Ideal.Quotient.liftₐ _ φ ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, ← aeval_algHom_apply, ← aeval_algHom_apply, h0, h1, hxy, sub_self,
      mul_zero]
  · exact h0
  · exact h1

lemma coord_ext {Q : Type v} [Semiring Q] [Algebra k Q] {φ ψ : Coord g f →ₐ[k] Q}
    (h : ∀ i, φ (Coord.gen g f i) = ψ (Coord.gen g f i)) : φ = ψ := by
  refine AlgHom.ext fun c => ?_
  refine coord_ind (P := fun c => φ c = ψ c) (fun r => ?_) (fun p q hp hq => ?_)
    (fun i p hp => ?_) c
  · rw [AlgHom.commutes, AlgHom.commutes]
  · rw [map_add, map_add, hp, hq]
  · rw [map_mul, map_mul, h, hp]

/-- Operators preserving a subspace act on the quotient. -/
lemma descend {B : Type v} {V : Type w} [Ring B] [Algebra k B] [AddCommGroup V] [Module k V]
    (Θ : B →ₐ[k] Module.End k V) (W : Submodule k V) (hW : ∀ b, W ≤ W.comap (Θ b)) :
    ∃ D : B →ₐ[k] Module.End k (V ⧸ W), ∀ b v, D b (W.mkQ v) = W.mkQ (Θ b v) := by
  have e : ∀ b v, (W.mapQ W (Θ b) (hW b)) (W.mkQ v) = W.mkQ (Θ b v) := fun b v => rfl
  have ext : ∀ F G : Module.End k (V ⧸ W), (∀ v, F (W.mkQ v) = G (W.mkQ v)) → F = G := by
    intro F G h
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    exact h v
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun b => W.mapQ W (Θ b) (hW b)
      map_add' := fun a b => ext _ _ fun v => by
        rw [LinearMap.add_apply, e, e, e, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r b => ext _ _ fun v => by
        rw [RingHom.id_apply, LinearMap.smul_apply, e, e, map_smul, LinearMap.smul_apply, map_smul] }
    (ext _ _ fun v => ?_) (fun a b => ext _ _ fun v => ?_), e⟩
  · change (W.mapQ W (Θ 1) (hW 1)) (W.mkQ v) = _
    rw [e, map_one]; rfl
  · change (W.mapQ W (Θ (a * b)) (hW (a * b))) (W.mkQ v) =
      (W.mapQ W (Θ a) (hW a)) ((W.mapQ W (Θ b) (hW b)) (W.mkQ v))
    rw [e, e, e, map_mul]; rfl

/-- The `O(C)`-linear projection of `A(g, f)` onto `O(C)`. -/
lemma exists_proj [IsAlgClosed k] (hn : 1 ≤ g.natDegree) (hm : 1 ≤ f.natDegree)
    (h0 : g.coeff 0 = 0) (h0' : f.coeff 0 = 0) (D : HData g f) (ev0 : Coord g f →ₐ[k] k)
    (hev : ∀ i, ev0 (Coord.gen g f i) = 0) :
    ∃ π : AA g f →ₗ[k] Coord g f,
      (∀ h, π (AA.left g f Gen.x * h) = Coord.gen g f 0 * π h) ∧
      (∀ h, π (AA.right g f Gen.x * h) = Coord.gen g f 1 * π h) ∧
      (∀ h, ev0 (π h) = D.ε h) ∧ π 1 = 1 := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨M₁, i1, i2, X₁, A₁, π₁, m₁, hA₁, hg₁, hx₁, ha₁, hm₁⟩ := key g hn h0
  obtain ⟨M₂, i3, i4, X₂, A₂, π₂, m₂, hA₂, hg₂, hx₂, ha₂, hm₂⟩ := key f hm h0'
  have hinv : ∀ (M : Type u) [AddCommGroup M] [Module k M] (A : Module.End k M) (n : ℕ), 1 ≤ n →
      A ^ n = 1 → A * A ^ (n - 1) = 1 ∧ A ^ (n - 1) * A = 1 := by
    intro M _ _ A n hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    exact ⟨by rw [← pow_succ', h], by rw [← pow_succ, h]⟩
  let q₁ : Gen → Module.End k M₁ := fun t => match t with
    | Gen.x => X₁
    | Gen.a => A₁
    | Gen.ainv => A₁ ^ (g.natDegree - 1)
  let q₂ : Gen → Module.End k M₂ := fun t => match t with
    | Gen.x => X₂
    | Gen.a => A₂
    | Gen.ainv => A₂ ^ (f.natDegree - 1)
  obtain ⟨θ₁, hθ₁⟩ := half_lift g q₁ (hinv _ A₁ _ hn hA₁).1 (hinv _ A₁ _ hn hA₁).2
    (Rl.of_eval _ _ hg₁ hn)
  obtain ⟨θ₂, hθ₂⟩ := half_lift f q₂ (hinv _ A₂ _ hm hA₂).1 (hinv _ A₂ _ hm hA₂).2
    (Rl.of_eval _ _ hg₂ hm)
  let L₁ : Half g →ₐ[k] Module.End k (M₁ ⊗[k] M₂) := (Module.End.rTensorAlgHom k M₁ M₂).comp θ₁
  let L₂ : Half f →ₐ[k] Module.End k (M₁ ⊗[k] M₂) := (Module.End.lTensorAlgHom k M₂ M₁).comp θ₂
  have hL₁ : ∀ h p q, L₁ h (p ⊗ₜ[k] q) = (θ₁ h p) ⊗ₜ[k] q := fun h p q => rfl
  have hL₂ : ∀ h p q, L₂ h (p ⊗ₜ[k] q) = p ⊗ₜ[k] (θ₂ h q) := fun h p q => rfl
  have cL : ∀ h h', Commute (L₁ h) (L₂ h') := by
    intro h h'
    refine TensorProduct.ext' fun p q => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hL₁, hL₂, hL₁, hL₂]
  set z₁ : Half g := aeval (Half.gen g Gen.x) g with hz₁
  set z₂ : Half f := aeval (Half.gen f Gen.x) f with hz₂
  -- `g(x)` is central in `A(x, a, g)` once `a^n` acts as the identity
  have cen : ∀ (p : k[X]) (M : Type u) [AddCommGroup M] [Module k M] (Xo Ao : Module.End k M),
      1 ≤ p.natDegree → (∀ τ : k, aeval (Xo + τ • Ao) p = aeval Xo p + p.eval τ • 1) →
      Commute (aeval Xo p) Xo ∧ Commute (aeval Xo p) Ao := by
    intro p M _ _ Xo Ao _ h
    have c1 : Commute (aeval Xo p) Xo := by
      have := (Commute.all p X).map (aeval Xo : k[X] →ₐ[k] _)
      rwa [aeval_X] at this
    refine ⟨c1, ?_⟩
    have c2 : Commute (aeval (Xo + (1 : k) • Ao) p) (Xo + (1 : k) • Ao) := by
      have := (Commute.all p X).map (aeval (Xo + (1 : k) • Ao) : k[X] →ₐ[k] _)
      rwa [aeval_X] at this
    rw [h, one_smul] at c2
    have c3 : Commute (aeval Xo p) (Xo + Ao) := by
      have c4 : Commute (p.eval 1 • (1 : Module.End k M)) (Xo + Ao) :=
        (Commute.one_left _).smul_left _
      have := c2.sub_left c4
      rwa [add_sub_cancel_right] at this
    have := c3.sub_right c1
    rwa [add_sub_cancel_left] at this
  have cz₁ : ∀ h, Commute (θ₁ z₁) (θ₁ h) := by
    intro h
    have e1 : θ₁ z₁ = aeval X₁ g := by rw [hz₁, ← aeval_algHom_apply, hθ₁]
    obtain ⟨c1, c2⟩ := cen g M₁ X₁ A₁ hn hg₁
    have := half_ind g ((Subalgebra.centralizer k {θ₁ z₁}).comap θ₁) fun s => by
      rw [Subalgebra.mem_comap, hθ₁, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [e1]
      cases s
      · exact c1
      · exact c2
      · exact c2.pow_right _
    have hp : h ∈ (Subalgebra.centralizer k {θ₁ z₁}).comap θ₁ := by rw [this]; trivial
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at hp
    exact hp _ rfl
  have cz₂ : ∀ h, Commute (θ₂ z₂) (θ₂ h) := by
    intro h
    have e1 : θ₂ z₂ = aeval X₂ f := by rw [hz₂, ← aeval_algHom_apply, hθ₂]
    obtain ⟨c1, c2⟩ := cen f M₂ X₂ A₂ hm hg₂
    have := half_ind f ((Subalgebra.centralizer k {θ₂ z₂}).comap θ₂) fun s => by
      rw [Subalgebra.mem_comap, hθ₂, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [e1]
      cases s
      · exact c1
      · exact c2
      · exact c2.pow_right _
    have hp : h ∈ (Subalgebra.centralizer k {θ₂ z₂}).comap θ₂ := by rw [this]; trivial
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at hp
    exact hp _ rfl
  set z : Module.End k (M₁ ⊗[k] M₂) := L₁ z₁ - L₂ z₂ with hz
  have c₁ : ∀ h, Commute z (L₁ h) := fun h =>
    ((cz₁ h).map (Module.End.rTensorAlgHom k M₁ M₂)).sub_left (cL h z₂).symm
  have c₂ : ∀ h, Commute z (L₂ h) := fun h =>
    (cL z₁ h).sub_left ((cz₂ h).map (Module.End.lTensorAlgHom k M₂ M₁))
  let W : Submodule k (M₁ ⊗[k] M₂) := LinearMap.range z
  have hW : ∀ F : Module.End k (M₁ ⊗[k] M₂), Commute z F → W ≤ W.comap F := by
    rintro F hF _ ⟨v, rfl⟩
    exact ⟨F v, congrArg (fun G : Module.End k (M₁ ⊗[k] M₂) => G v) hF.eq⟩
  obtain ⟨D₁, hD₁⟩ := descend L₁ W fun b => hW _ (c₁ b)
  obtain ⟨D₂, hD₂⟩ := descend L₂ W fun b => hW _ (c₂ b)
  have ext : ∀ F G : Module.End k ((M₁ ⊗[k] M₂) ⧸ W),
      (∀ v, F (W.mkQ v) = G (W.mkQ v)) → F = G := by
    intro F G h
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    exact h v
  have cD : ∀ h h', Commute (D₁ h) (D₂ h') := fun h h' => ext _ _ fun v => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hD₁, hD₂, hD₁, hD₂]
    exact congrArg W.mkQ (congrArg (fun G : Module.End k (M₁ ⊗[k] M₂) => G v) (cL h h').eq)
  have hDa₁ : D₁ (Half.gen g Gen.a) ^ g.natDegree = 1 := ext _ _ fun v => by
    have : L₁ (Half.gen g Gen.a ^ g.natDegree) = 1 := by
      change (Module.End.rTensorAlgHom k M₁ M₂) (θ₁ _) = 1
      rw [map_pow, hθ₁]
      change (Module.End.rTensorAlgHom k M₁ M₂) (A₁ ^ _) = 1
      rw [hA₁, map_one]
    rw [← map_pow, hD₁, this]; rfl
  have hDa₂ : D₂ (Half.gen f Gen.a) ^ f.natDegree = 1 := ext _ _ fun v => by
    have : L₂ (Half.gen f Gen.a ^ f.natDegree) = 1 := by
      change (Module.End.lTensorAlgHom k M₂ M₁) (θ₂ _) = 1
      rw [map_pow, hθ₂]
      change (Module.End.lTensorAlgHom k M₂ M₁) (A₂ ^ _) = 1
      rw [hA₂, map_one]
    rw [← map_pow, hD₂, this]; rfl
  have hDz : D₁ z₁ = D₂ z₂ := ext _ _ fun v => by
    rw [hD₁, hD₂, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, rfl⟩
  obtain ⟨Φ, hΦl, hΦr⟩ := aa_lift g f (fun s => D₁ (Half.gen g s)) (fun s => D₂ (Half.gen f s))
    ⟨by rw [← map_mul, half_ai, map_one], by rw [← map_mul, half_ia, map_one]⟩
    ⟨by rw [← map_mul, half_ai, map_one], by rw [← map_mul, half_ia, map_one]⟩
    ((half_rl g).map D₁) ((half_rl f).map D₂) (cD _ _) (cD _ _) (cD _ _) (cD _ _)
    (by rw [hDa₁, hDa₂]) (by rw [aeval_algHom_apply, aeval_algHom_apply, ← hz₁, ← hz₂, hDz])
  -- the projection on the representation
  let e₁ : k[X] →ₐ[k] Coord g f := aeval (Coord.gen g f 0)
  let e₂ : k[X] →ₐ[k] Coord g f := aeval (Coord.gen g f 1)
  have he : ∀ i (p : k[X]), ev0 (aeval (Coord.gen g f i) p) = p.eval 0 := fun i p => by
    rw [← aeval_algHom_apply, hev, ← coeff_zero_eq_aeval_zero, coeff_zero_eq_eval_zero]
  let pz : M₁ ⊗[k] M₂ →ₗ[k] Coord g f := LinearMap.mul' k (Coord g f) ∘ₗ
    TensorProduct.map (e₁.toLinearMap ∘ₗ π₁) (e₂.toLinearMap ∘ₗ π₂)
  have hP : ∀ p q, pz (p ⊗ₜ[k] q) = e₁ (π₁ p) * e₂ (π₂ q) := fun p q => rfl
  have hpoly : ∀ (M : Type u) [AddCommGroup M] [Module k M] (Xo : Module.End k M)
      (ϖ : M →ₗ[k] k[X]), (∀ m, ϖ (Xo m) = X * ϖ m) → ∀ (p : k[X]) m,
      ϖ (aeval Xo p m) = p * ϖ m := by
    intro M _ _ Xo ϖ h p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro m; rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_mul]
    | monomial j a =>
      intro m
      rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
      have : ϖ ((Xo ^ j) m) = X ^ j * ϖ m := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', mul_assoc]
      rw [this, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]
  have hPz : W ≤ LinearMap.ker pz := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | tmul p q =>
      rw [hz, LinearMap.sub_apply, map_sub, hL₁, hL₂, hP, hP, hz₁, hz₂, ← aeval_algHom_apply,
        ← aeval_algHom_apply, hθ₁, hθ₂]
      change e₁ (π₁ (aeval X₁ g p)) * _ - _ * e₂ (π₂ (aeval X₂ f q)) = 0
      rw [hpoly _ X₁ π₁ hx₁, hpoly _ X₂ π₂ hx₂, map_mul, map_mul]
      have : e₁ g = e₂ f := coord_curve
      rw [this]; ring
  let pq : (M₁ ⊗[k] M₂) ⧸ W →ₗ[k] Coord g f := W.liftQ pz hPz
  have hpq : ∀ v, pq (W.mkQ v) = pz v := fun v => rfl
  have hX₁ : ∀ w, pq (D₁ (Half.gen g Gen.x) w) = Coord.gen g f 0 * pq w := by
    intro w
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [hD₁, hpq, hpq]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, mul_add]
    | tmul p q =>
      rw [hL₁, hP, hP, hθ₁]
      change e₁ (π₁ (X₁ p)) * _ = _
      rw [hx₁, map_mul, mul_assoc]
      congr 1
      exact aeval_X _
  have hX₂ : ∀ w, pq (D₂ (Half.gen f Gen.x) w) = Coord.gen g f 1 * pq w := by
    intro w
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [hD₂, hpq, hpq]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, mul_add]
    | tmul p q =>
      rw [hL₂, hP, hP, hθ₂]
      change _ * e₂ (π₂ (X₂ q)) = _
      rw [hx₂, map_mul, mul_left_comm]
      congr 1
      exact aeval_X _
  have hAA₁ : ∀ w, ev0 (pq (D₁ (Half.gen g Gen.a) w)) = ev0 (pq w) := by
    intro w
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [hD₁, hpq, hpq]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, map_add, map_add]
    | tmul p q =>
      rw [hL₁, hP, hP, hθ₁, map_mul, map_mul]
      change ev0 (e₁ (π₁ (A₁ p))) * _ = _
      rw [he, he, ha₁, he]
  have hAA₂ : ∀ w, ev0 (pq (D₂ (Half.gen f Gen.a) w)) = ev0 (pq w) := by
    intro w
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [hD₂, hpq, hpq]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, map_add, map_add]
    | tmul p q =>
      rw [hL₂, hP, hP, hθ₂, map_mul, map_mul]
      change _ * ev0 (e₂ (π₂ (A₂ q))) = _
      rw [he, he, ha₂, he]
  have hε : ∀ h w, ev0 (pq (Φ h w)) = D.ε h * ev0 (pq w) := by
    intro h
    let T : Subalgebra k (AA g f) :=
      { carrier := {h | ∀ w, ev0 (pq (Φ h w)) = D.ε h * ev0 (pq w)}
        mul_mem' := fun {a b} ha hb w => by
          rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, mul_assoc]
        add_mem' := fun {a b} ha hb w => by
          rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, map_add, add_mul]
        algebraMap_mem' := fun r w => by
          rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, map_smul]
          rfl }
    refine aa_ind' T (fun s hs t => ?_) h
    have hx : ∀ w, ev0 (pq (Φ (s Gen.x) w)) = 0 := by
      intro w
      rcases hs with rfl | rfl
      · rw [hΦl, hX₁, map_mul, hev, zero_mul]
      · rw [hΦr, hX₂, map_mul, hev, zero_mul]
    have ha : ∀ w, ev0 (pq (Φ (s Gen.a) w)) = ev0 (pq w) := by
      intro w
      rcases hs with rfl | rfl
      · rw [hΦl, hAA₁]
      · rw [hΦr, hAA₂]
    cases t
    · intro w; rw [D.εx s hs, zero_mul, hx]
    · intro w; rw [D.εa s hs, one_mul, ha]
    · intro w
      rw [D.εi s hs, one_mul, ← ha, ← Module.End.mul_apply, ← map_mul, (aa_ai g f s hs).1, map_one,
        Module.End.one_apply]
  have hone : pq (W.mkQ (m₁ ⊗ₜ[k] m₂)) = 1 := by
    rw [hpq, hP, hm₁, hm₂, map_one, map_one, one_mul]
  refine ⟨pq ∘ₗ LinearMap.applyₗ (W.mkQ (m₁ ⊗ₜ[k] m₂)) ∘ₗ Φ.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro h
    change pq (Φ (_ * h) _) = _ * pq (Φ h _)
    rw [map_mul, Module.End.mul_apply, hΦl, hX₁]
  · intro h
    change pq (Φ (_ * h) _) = _ * pq (Φ h _)
    rw [map_mul, Module.End.mul_apply, hΦr, hX₂]
  · intro h
    change ev0 (pq (Φ h _)) = _
    rw [hε, hone, map_one, mul_one]
  · change pq (Φ 1 _) = 1
    rw [map_one, Module.End.one_apply, hone]

lemma ff_transfer {R N N' : Type u} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (h : Module.FaithfullyFlat R N) (e : N ≃+ N')
    (he : ∀ (c : R) n, e (c • n) = c • e n) : Module.FaithfullyFlat R N' :=
  Module.FaithfullyFlat.of_linearEquiv R N (({ e with map_smul' := he } : N ≃ₗ[R] N').symm)

/-- A module which is a retract of a free module and has a linear form with value `1` is
faithfully flat. -/
lemma ff_of_retract {R N F : Type u} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup F]
    [Module R F] [Module.Free R F] (j : N →ₗ[R] F) (r : F →ₗ[R] N) (hr : ∀ n, r (j n) = n)
    (π : N →ₗ[R] R) (o : N) (ho : π o = 1) : Module.FaithfullyFlat R N := by
  have hp : Module.Projective R N :=
    Module.Projective.of_split j r (LinearMap.ext hr)
  have hf : Module.Flat R N := inferInstance
  refine ⟨fun m hm h => ?_⟩
  have h1 : o ∈ m • (⊤ : Submodule R N) := by rw [h]; trivial
  have h2 : ∀ n ∈ m • (⊤ : Submodule R N), π n ∈ m := by
    intro n hn
    refine Submodule.smul_induction_on hn (fun a ha n _ => ?_) (fun a b ha hb => ?_)
    · rw [map_smul, smul_eq_mul]; exact m.mul_mem_right _ ha
    · rw [map_add]; exact m.add_mem ha hb
  have h3 := h2 o h1
  rw [ho] at h3
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 h3)

lemma left_ff {C H : Type u} [CommRing C] [Algebra k C] [Ring H] [Algebra k H]
    (xx : Fin 2 → C) (x a a' : Fin 2 → H)
    (ind : ∀ P : C → Prop, (∀ r : k, P (algebraMap k C r)) → (∀ p q, P p → P q → P (p + q)) →
      (∀ i p, P p → P (xx i * p)) → ∀ c, P c)
    (sg : H →ₗ[k] H) (sg_mul : ∀ h h', sg (h * h') = sg h' * sg h) (sg_one : sg 1 = 1)
    (sg_x : ∀ i, sg (x i) = -(x i * a' i)) (sg_a : ∀ i, sg (a i) = a' i)
    (Δ : H →ₐ[k] H ⊗[k] H) (Δx : ∀ i, Δ (x i) = 1 ⊗ₜ[k] x i + x i ⊗ₜ[k] a i)
    (ε : H →ₐ[k] k) (hε : ∀ h, ε.toLinearMap.rTensor H (Δ h) = 1 ⊗ₜ[k] h)
    (hai : ∀ i, a' i * a i = 1)
    (ev0 : C →ₐ[k] k) (hev : ∀ i, ev0 (xx i) = 0)
    (ι : C →ₐ[k] H) (hι : ∀ i, ι (xx i) = x i)
    (ρ : C →ₐ[k] C ⊗[k] H)
    (hρ : ∀ i, ρ (xx i) = 1 ⊗ₜ[k] x i + xx i ⊗ₜ[k] a i)
    (π : H →ₗ[k] C) (hπ : ∀ i h, π (x i * h) = xx i * π h)
    (hπε : ∀ h, ev0 (π h) = ε h) (hπ1 : π 1 = 1) :
    @Module.FaithfullyFlat C H _ _ (Module.compHom H (ι : C →+* H)) := by
  -- the coaction followed by the antipode
  let U : C →ₗ[k] C ⊗[k] H :=
    (sg.lTensor (C)) ∘ₗ ρ.toLinearMap
  have hU : ∀ c, U c = sg.lTensor (C) (ρ c) := fun _ => rfl
  have hU1 : U 1 = 1 := by
    rw [hU, map_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, sg_one]
  have hUx : ∀ i c, U (xx i * c) =
      U c * (1 ⊗ₜ[k] (-(x i * a' i))) +
        (xx i ⊗ₜ[k] 1) * U c * (1 ⊗ₜ[k] a' i) := by
    intro i c
    rw [hU, hU, map_mul, hρ]
    generalize ρ c = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw =>
      rw [mul_add, map_add, hv, hw, map_add]; noncomm_ring
    | tmul p q =>
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, LinearMap.lTensor_tmul,
        sg_mul, sg_x, sg_a, one_mul, mul_one]
  let T : C ⊗[k] H →ₗ[k] C ⊗[k] H :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map U
      (Algebra.TensorProduct.includeRight : H →ₐ[k] C ⊗[k] H).toLinearMap
  have hT : ∀ c h, T (c ⊗ₜ[k] h) = U c * (1 ⊗ₜ[k] h) := fun _ _ => rfl
  let j₀ : H →ₗ[k] C ⊗[k] H := T ∘ₗ (π.rTensor (H)) ∘ₗ Δ.toLinearMap
  have hj₀ : ∀ h, j₀ h = T (π.rTensor (H) (Δ h)) := fun _ => rfl
  have hjx : ∀ i h, j₀ (x i * h) = (xx i ⊗ₜ[k] 1) * j₀ h := by
    intro i h
    rw [hj₀, hj₀, map_mul Δ, Δx]
    generalize Δ h = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [mul_add, map_add, map_add, hv, hw, map_add, map_add, mul_add]
    | tmul p q =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
        hT, hT, hT, one_mul, hπ, hUx, add_mul, mul_assoc (U (π p)), mul_assoc (_ * U (π p)),
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← mul_assoc (a' i), hai i, one_mul, neg_mul, mul_assoc (x i),
        ← mul_assoc (a' i), hai i, one_mul, TensorProduct.tmul_neg, ← add_assoc,
        ← mul_add, add_neg_cancel, mul_zero, zero_add, mul_assoc]
  have hjc : ∀ (c : C) h, j₀ (ι c * h) = (c ⊗ₜ[k] 1) * j₀ h := by
    intro c
    refine ind (fun c => ∀ h, j₀ (ι c * h) = (c ⊗ₜ[k] 1) * j₀ h) (fun r h => ?_)
      (fun p q hp hq h => ?_) (fun i p hp h => ?_) c
    · rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, Algebra.smul_def]; rfl
    · rw [map_add, add_mul, map_add, hp, hq, TensorProduct.add_tmul, add_mul]
    · rw [map_mul ι, hι, mul_assoc, hjx, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
  have hsmt : ∀ (c : C) (w : C ⊗[k] H), c • w = (c ⊗ₜ[k] 1) * w := by
    intro c w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [smul_add, hv, hw, mul_add]
    | tmul p q => simp [TensorProduct.smul_tmul']
  let r₀ : C ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k (H) ∘ₗ ι.toLinearMap.rTensor (H)
  have hr₀ : ∀ c h, r₀ (c ⊗ₜ[k] h) = ι c * h := fun _ _ => rfl
  have hr1 : ∀ w h, r₀ (w * (1 ⊗ₜ[k] h)) = r₀ w * h := by
    intro w h
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [add_mul, map_add, hv, hw, map_add, add_mul]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hr₀, hr₀, mul_assoc]
  have hr2 : ∀ c w, r₀ ((c ⊗ₜ[k] 1) * w) = ι c * r₀ w := by
    intro c w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [mul_add, map_add, hv, hw, map_add, mul_add]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr₀, hr₀, map_mul ι, mul_assoc]
  have hrU : ∀ c, r₀ (U c) = algebraMap k (H) (ev0 c) := by
    intro c
    refine ind (fun c => r₀ (U c) = algebraMap k (H) (ev0 c)) (fun r => ?_)
      (fun p q hp hq => ?_) (fun i p hp => ?_) c
    · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hU1, map_smul,
        Algebra.TensorProduct.one_def, hr₀, map_one, one_mul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    · rw [map_add, map_add, hp, hq, map_add, map_add]
    · rw [hUx, map_add, hr1, mul_assoc, hr2, hr1, hp, map_mul, hev, zero_mul, map_zero, hι,
        mul_neg, Algebra.commutes, Algebra.commutes, mul_assoc]
      exact neg_add_cancel _
  have hrj : ∀ h, r₀ (j₀ h) = h := by
    intro h
    have h1 : ∀ w : H ⊗[k] H, r₀ (T (π.rTensor (H) w)) =
        TensorProduct.lid k (H) (ε.toLinearMap.rTensor (H) w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul p q =>
        rw [LinearMap.rTensor_tmul, hT, hr1, hrU, hπε, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, ← Algebra.smul_def]
        rfl
    rw [hj₀, h1]
    rw [hε, TensorProduct.lid_tmul, one_smul]
  have hπc : ∀ (c : C) h, π (ι c * h) = c * π h := by
    intro c
    refine ind (fun c => ∀ h, π (ι c * h) = c * π h) (fun r h => ?_)
      (fun p q hp hq h => ?_) (fun i p hp h => ?_) c
    · rw [AlgHom.commutes, ← Algebra.smul_def, map_smul]; exact Algebra.smul_def r (π h)
    · rw [map_add, add_mul, map_add, hp, hq, add_mul]
    · rw [map_mul ι, hι, mul_assoc, hπ, hp, mul_assoc]
  letI M : Module (C) (H) := Module.compHom (H) (ι : C →+* H)
  have hsm : ∀ (c : C) (h : H), c • h = ι c * h := fun _ _ => rfl
  let j : H →ₗ[C] C ⊗[k] H :=
    { toFun := j₀
      map_add' := j₀.map_add
      map_smul' := fun c h => (hjc c h).trans (hsmt c (j₀ h)).symm }
  let r : C ⊗[k] H →ₗ[C] H :=
    { toFun := r₀
      map_add' := r₀.map_add
      map_smul' := fun c w => (congrArg r₀ (hsmt c w)).trans (hr2 c w) }
  let p : H →ₗ[C] C :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun c h => hπc c h }
  exact ff_of_retract j r hrj p 1 hπ1

end hopf

end QHS

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509_c2.main := by
  intro k _ _ g f hn hm h0 h0'
  have hn1 : 1 ≤ g.natDegree := by omega
  have hm1 : 1 ≤ f.natDegree := by omega
  obtain ⟨D⟩ := QHS.hdata g f hn1 hm1 h0 h0'
  have hl : QHS.IsG g f (AA.left g f) := Or.inl rfl
  have hr : QHS.IsG g f (AA.right g f) := Or.inr rfl
  let s : Fin 2 → Gen → AA g f := ![AA.left g f, AA.right g f]
  have hs : ∀ i, QHS.IsG g f (s i) := by
    intro i; fin_cases i
    · exact hl
    · exact hr
  obtain ⟨ι, hι0, hι1⟩ := QHS.coord_lift (g := g) (f := f) (AA.left g f Gen.x) (AA.right g f Gen.x)
    (QHS.aa_comm g f _ _) (QHS.aa_curve g f)
  obtain ⟨ev0, hev0, hev1⟩ := QHS.coord_lift (g := g) (f := f) (0 : k) (0 : k)
    (Commute.all _ _) (by simp [← coeff_zero_eq_eval_zero, h0, h0'])
  have hev : ∀ i, ev0 (Coord.gen g f i) = 0 := by
    intro i; fin_cases i
    · exact hev0
    · exact hev1
  have hι : ∀ i, ι (Coord.gen g f i) = s i Gen.x := by
    intro i; fin_cases i
    · exact hι0
    · exact hι1
  have c1 : ∀ z : AA g f, Commute 1 z := fun z => Commute.one_left z
  have cC : ∀ z w : Coord g f, Commute z w := fun z w => Commute.all z w
  have cc := QHS.aa_comm g f
  obtain ⟨ρ, hρ0, hρ1⟩ := QHS.coord_lift (g := g) (f := f)
    ((1 : Coord g f) ⊗ₜ[k] AA.left g f Gen.x + Coord.gen g f 0 ⊗ₜ[k] AA.left g f Gen.a)
    ((1 : Coord g f) ⊗ₜ[k] AA.right g f Gen.x + Coord.gen g f 1 ⊗ₜ[k] AA.right g f Gen.a)
    (((QHS.comm_tmul (cC _ _) (cc _ _)).add_right (QHS.comm_tmul (cC _ _) (cc _ _))).add_left
      ((QHS.comm_tmul (cC _ _) (cc _ _)).add_right (QHS.comm_tmul (cC _ _) (cc _ _))))
    (by rw [(QHS.aa_rl g f).sub h0, (QHS.aa_rr g f).sub h0', QHS.aa_group, QHS.aa_curve,
          QHS.coord_curve])
  have hρ : ∀ i, ρ (Coord.gen g f i) =
      1 ⊗ₜ[k] s i Gen.x + Coord.gen g f i ⊗ₜ[k] s i Gen.a := by
    intro i; fin_cases i
    · exact hρ0
    · exact hρ1
  obtain ⟨π, hπ0, hπ1, hπε, hπo⟩ := QHS.exists_proj hn1 hm1 h0 h0' D ev0 hev
  have hπ : ∀ i h, π (s i Gen.x * h) = Coord.gen g f i * π h := by
    intro i; fin_cases i
    · exact hπ0
    · exact hπ1
  have hff : @Module.FaithfullyFlat (Coord g f) (AA g f) _ _
      (Module.compHom (AA g f) (ι : Coord g f →+* AA g f)) :=
    QHS.left_ff (Coord.gen g f) (fun i => s i Gen.x) (fun i => s i Gen.a) (fun i => s i Gen.ainv)
      (fun P h1 h2 h3 c => QHS.coord_ind h1 h2 h3 c) D.sg D.sg_mul D.sg_one
      (fun i => D.sg_x _ (hs i)) (fun i => D.sg_a _ (hs i)) D.Δ (fun i => D.Δx _ (hs i)) D.ε
      (fun h => @Coalgebra.rTensor_counit_comul k (AA g f) _ _ _ D.hopf.toCoalgebra h)
      (fun i => (QHS.aa_ai g f _ (hs i)).2) ev0 hev ι hι ρ hρ π hπ hπε hπo
  have hπc : ∀ (c : Coord g f), π (ι c) = c := by
    intro c
    have h : ∀ h, π (ι c * h) = c * π h := by
      refine QHS.coord_ind (P := fun c => ∀ h, π (ι c * h) = c * π h) (fun r h => ?_)
        (fun p q hp hq h => ?_) (fun i p hp h => ?_) c
      · rw [AlgHom.commutes, ← Algebra.smul_def, map_smul]; exact Algebra.smul_def r (π h)
      · rw [map_add, add_mul, map_add, hp, hq, add_mul]
      · rw [map_mul ι, hι, mul_assoc, hπ, hp, mul_assoc]
    have := h 1
    rwa [mul_one, hπo, mul_one] at this
  -- the anti-automorphism fixing the generators
  have hTT : ∀ h, MulOpposite.unop (D.T (MulOpposite.unop (D.T h))) = h := by
    have h1 : (AlgHom.op D.T).comp D.T = (AlgEquiv.opOp k (AA g f)).toAlgHom :=
      QHS.aa_ext' fun s hs t => by
        rw [AlgHom.comp_apply, D.Tg s hs]
        change MulOpposite.op (D.T (s t)) = _
        rw [D.Tg s hs]; rfl
    intro h
    have h2 := congrArg (fun F => MulOpposite.unop (MulOpposite.unop (F h))) h1
    exact h2
  have hTι : ∀ c, D.T (ι c) = MulOpposite.op (ι c) := by
    intro c
    refine QHS.coord_ind (P := fun c => D.T (ι c) = MulOpposite.op (ι c)) (fun r => ?_)
      (fun p q hp hq => ?_) (fun i p hp => ?_) c
    · rw [AlgHom.commutes, AlgHom.commutes]; rfl
    · rw [map_add, map_add, hp, hq]; rfl
    · rw [map_mul, map_mul, hp, hι, D.Tg _ (hs i), ← MulOpposite.op_mul, ← hι, ← map_mul, ← map_mul,
        mul_comm]
  let eT : AA g f ≃+ AA g f :=
    { toFun := fun h => MulOpposite.unop (D.T h)
      invFun := fun h => MulOpposite.unop (D.T h)
      left_inv := hTT
      right_inv := hTT
      map_add' := fun a b => by rw [map_add]; rfl }
  refine ⟨AA g f, QHS.instRingAA g f, D.hopf, AlgEquiv.refl, ?_, ι, hι0, hι1, ?_, ?_, hff, ?_⟩
  · intro s hs
    exact ⟨D.Δx s hs, D.Δa s hs, D.εx s hs, D.εa s hs, D.sg_x s hs, D.sg_a s hs⟩
  · intro c d h
    rw [← hπc c, h, hπc]
  · intro c
    refine ⟨ρ c, ?_⟩
    have h1 : (Algebra.TensorProduct.map ι (AlgHom.id k (AA g f))).comp ρ = D.Δ.comp ι :=
      QHS.coord_ext fun i => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hρ, hι, D.Δx _ (hs i), map_add,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, hι]
        rfl
    exact congrArg (fun F => F c) h1
  · refine @QHS.ff_transfer (Coord g f) (AA g f) (AA g f) _ _
      (Module.compHom (AA g f) (ι : Coord g f →+* AA g f)) _ (Module.compHom _ _) hff eT ?_
    intro c h
    change MulOpposite.unop (D.T (ι c * h)) = MulOpposite.unop (D.T h) * ι c
    rw [map_mul, hTι]; rfl
