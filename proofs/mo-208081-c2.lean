import OMAStatements.S_mo_208081_c2

/-!
# Proof for mo-208081-c2 (Schmidt rank after setting `M C` variables to zero)

Write `h(g)` for the Schmidt rank and `R = k[x_1, ..., x_n]`.

Part (1), the claim as written. Take `X₀ = M` and `M' = 1 / (h + 1)`, `h = h(f)`. Let `C ≥ 1`
with `h > X C`. Every form of degree `d ≥ 2` is `∑ x_j g_j`, so `h ≤ n`; hence
`M C ≤ X C < h ≤ n` and there is a set `S` of `M C` variables; it is nonempty and `h ≥ 2`. For
`j ∈ S`, `f|_{x_j = 0}` is a sum of `h - 1` products, and setting the other variables of `S` to
zero keeps that, so `h(f|_S) ≤ h - 1 ≤ h - C / (h + 1)` because `C < h`.

Part (2), the examples. Let `k` have characteristic 0. Given `M`, `X`, `M'`, put
`C = ⌈1/M'⌉ + 1` (so `M' C > 1`), `m = ⌈X C⌉ + 1`, `N = M C + 2`. Split `n = 2 m N` variables
into `2m` blocks `B_{i,0}, B_{i,1}` (`i < m`) of `N` variables each, let `w_{i,t}` be the sum of
the variables of `B_{i,t}`, and for a set `S` of variables let `w^S_{i,t}` be the sum over
`B_{i,t} \ S`. With `d = n` put
  `F_S = ∑_i ((w^S_{i,0})^d - (w^S_{i,1})^d)`,  `Π = x_1 ⋯ x_n`,  `f = F_∅ + Π`.
Then `f` is a form of degree `d = n`, and for nonempty `S` we have `f|_S = F_S` since `Π`
vanishes. Claims: `h(f) = m + 1`, and `h(F_S) = m` whenever `0 < |S| < N`. Then
`h(f|_{x_j = 0}) = m = h(f) - 1` for every `j`, `h(f) = m + 1 > X C`, and for `|S| = M C < N`,
`h(f|_S) = m > m + 1 - M' C`.
* Upper bounds: `y^d - z^d = (y - z) ∑_{t<d} y^t z^{d-1-t}` gives `h(F_S) ≤ m`; adding the
  product `x_1 · (x_2 ⋯ x_n)` gives `h(f) ≤ m + 1`.
* Lower bounds by Krull's height theorem (Mathlib's
  `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`). If `g = ∑_{i ≤ h} u_i v_i` with
  forms of positive degree, the ideal `(u_i, v_i)` is proper (no constant terms), so it has a
  minimal prime `P` of height `≤ 2h`, and `P` contains every partial derivative of `g`
  (Leibniz rule).
* A prime containing `x_t + r_t` for `t ∈ T`, where the `r_t` do not involve the variables of
  `T`, has height `≥ |T|`: a triangular change of coordinates (an algebra automorphism) turns
  these into the variables `x_t`, and the kernels of "set the variables of `T' ⊆ T` to zero"
  form a strictly increasing chain of `|T| + 1` primes below it.
* `h(F_S) ≥ m` for `|S| < N`: pick `r_{i,t} ∈ B_{i,t} \ S`. Then
  `∂F_S/∂x_{r_{i,t}} = ± d (w^S_{i,t})^{d-1}`, so `P` contains all `2m` forms `w^S_{i,t}`,
  which are triangular with pivots `r_{i,t}`: height `≥ 2m`, so `2h ≥ 2m`.
* `h(f) ≥ m + 1`: here `∂f/∂x_j = ± d w_{b(j)}^{d-1} + ∏_{l ≠ j} x_l`. First `P` contains some
  variable: otherwise, in the domain `R/P` all `x_j ≠ 0`; comparing `∂f/∂x_j` and `∂f/∂x_{j'}`
  for `j, j'` in one block gives `x_j = x_{j'}`, so `x_j = a_i` on block `i` and
  `w_i = N a_i`; then `x_j ∂f/∂x_j = 0` gives `± d N^{d-1} a_i^d = -∏ x = -∏_i a_i^N`;
  squaring and multiplying over the `2m` blocks gives `(d N^{d-1})^{4m} = 1` in `k`,
  impossible in characteristic 0. With `x_l ∈ P`, every `∂f/∂x_j` with `j ≠ l` gives
  `w_{b(j)}^{d-1} ∈ P`, so all `w_i ∈ P` (blocks have `N ≥ 2` variables). The `2m + 1` forms
  `x_l` and `w^{{l}}_{i,t}` are triangular (pivots `l` and `r_{i,t} ≠ l`): height `≥ 2m + 1`,
  so `2h ≥ 2m + 1`, `h ≥ m + 1`.

Part (3), quadratic examples over `ℝ`. Given `M`, `X`, `M'`, put `C = ⌈1/M'⌉ + 1`, `s = M C`,
`m = s + ⌈X C⌉` (at least `s`) and `n = s + m`; index the variables by `0, ..., n - 1`. Let
  `ρ_k(x) = ∑_j (-1)^j binom(n-1, j) j^k x_j`  for `k < m`,
  `D(x) = ∑_i (x_i - x_0)^2`,   `f = ∑_{k < m} ρ_k^2 - η (D - x_0^2)`
with a small `η > 0`. Three facts:
* (a) `ρ_k` and `D` vanish on constant vectors: an `(n-1)`-st difference kills `j^k`, `k < n - 1`.
* (b) If `x` has `s` zero coordinates and all `ρ_k(x) = 0`, then `x = 0`: Vandermonde for the
  remaining `m` coordinates. So `∑ ρ_k^2` is positive definite on each of the finitely many spaces
  `x_S = 0`, `|S| = s`, and by compactness of the unit sphere `η` can be chosen with
  `∑ ρ_k(x)^2 > η D(x)` for all nonzero `x` in the union of these spaces.
* (c) If `x_j = 0`, then `D(x) ≥ (x_j - x_0)^2 = x_0^2`.
Claims: `h(f) = m + 1`, and `h(f|_S) = m` for `|S| = 1` and for `|S| = s`. So setting one
variable to zero lowers `h` by 1, and setting any `s = M C` variables to zero lowers it by 1 only,
which is less than `M' C`; and `h(f) = m + 1 > X C`.
* Lower bounds: if a quadratic form `g` is a sum of `h` products of forms of positive degree, only
  the products of two linear forms matter (compare degree 2 parts), and `h` linear forms have a
  common nonzero zero in every space of dimension `> h`; `g` vanishes there. So `h(g) ≥ dim V`
  when `g > 0` on `V \ {0}`. By (b), `f > 0` on `x_S = 0`, of dimension `m`, so `h(f|_S) ≥ m` for
  `|S| = s`. For `0 ∈ S_0`, `|S_0| = s`, the space `{x_i = x_0 for i ∈ S_0}` has dimension
  `m + 1`; its vectors are `v + c (1, ..., 1)` with `v_{S_0} = 0`, `c = x_0`, and by (a)
  `f(x) = ∑ ρ_k(v)^2 - η D(v) + η c^2 > 0` unless `x = 0`. So `h(f) ≥ m + 1`. Finally
  `h(f|_{x_j = 0}) ≥ h(f) - 1` as always.
* Upper bounds: by Sylvester's law (Mathlib's `sigPos`, `sigNeg`) a real quadratic form which is
  `≤ 0` on a space of codimension `≤ m` and `≥ 0` on a space of codimension `≤ m` is a difference
  of two sums of `m` squares of linear forms, hence a sum of `m` products `(a - b)(a + b)`. Apply
  this to `g = f|_{x_j = 0}`: let `x^{(j)}` be `x` with `x_j` replaced by 0, so that
  `g(x) = f(x^{(j)})`. On `{ρ_k(x^{(j)}) = 0 for all k < m}`, `g = -η (D - x_0^2)(x^{(j)}) ≤ 0` by
  (c); and `g = f ≥ 0` on `x_S = 0` for `j ∈ S`, `|S| = s`, of codimension `s ≤ m`. So
  `h(f|_{x_j = 0}) ≤ m`, hence `h(f|_S) ≤ m` for `|S| = s` and `h(f) ≤ m + 1`.
In other words `f` has signature `(m + 1, s - 1)`, `f|_{x_j = 0}` has `(m, s - 1)` and `f|_S` has
`(m, 0)`.

Prior work: the lemmas for `h ≤ n` and for restricting a decomposition are adapted from the
proof of the earlier statement mo-208081 (`proofs/mo-208081.lean` in the open-math-agents
repository). The lower bound by the codimension of the singular locus is the standard argument
behind Schmidt's h-invariant (W. M. Schmidt, The density of integer points on homogeneous
varieties, Acta Math. 154 (1985); see also D. Kazhdan, A. Lampert, A. Polishchuk, Schmidt rank
and singularities, https://arxiv.org/abs/2104.10198); here it is done with Mathlib's Krull
height theorem. The examples of parts (2) and (3) were made for this proof.
Statement and proof: @mjkang-estrella with Claude Opus 5.5 and Claude Opus 5.6.
-/

universe u

namespace OMA_mo_208081__c2_aux

open MvPolynomial OMA.S_mo_208081_c2

variable {k : Type u} [Field k] {n : ℕ}

/-- Substitution of `0` for the single variable `x_j`. -/
noncomputable def r1 (j : Fin n) (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  bind₁ (fun i => if i = j then 0 else X i) f

lemma restrict_single (j : Fin n) (f : MvPolynomial (Fin n) k) : restrict {j} f = r1 j f := by
  unfold restrict r1
  simp only [Finset.mem_singleton]

lemma restrict_hom (S : Finset (Fin n)) {p : MvPolynomial (Fin n) k} {a : ℕ}
    (hp : p.IsHomogeneous a) : (restrict S p).IsHomogeneous a := by
  have := hp.aeval (fun i => if i ∈ S then (0 : MvPolynomial (Fin n) k) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _)
  rw [one_mul] at this
  exact this

lemma r1_hom (j : Fin n) {p : MvPolynomial (Fin n) k} {a : ℕ} (hp : p.IsHomogeneous a) :
    (r1 j p).IsHomogeneous a := by
  rw [← restrict_single]
  exact restrict_hom _ hp

lemma r1_of_mod (j : Fin n) (r : MvPolynomial (Fin n) k)
    (hr : ∀ s, coeff s r ≠ 0 → s j = 0) : r1 j r = r := by
  have h2 : (bind₁ (X : Fin n → MvPolynomial (Fin n) k)) r = r := by simp
  conv_rhs => rw [← h2]
  unfold r1
  refine hom_congr_vars (f₁ := (bind₁ (fun i => if i = j then 0 else X i)).toRingHom)
    (f₂ := (bind₁ (X : Fin n → MvPolynomial (Fin n) k)).toRingHom) ?_ ?_ rfl
  · ext c : 1
    simp
  · intro i hi _
    have hij : i ≠ j := by
      rintro rfl
      rw [mem_vars_iff_mem_support] at hi
      obtain ⟨s, hs, his⟩ := hi
      rw [mem_support_iff] at hs
      have := hr s hs
      rw [Finsupp.mem_support_iff] at his
      exact his this
    simp [hij]

lemma decomp (j : Fin n) {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∃ g : MvPolynomial (Fin n) k, g.IsHomogeneous (d - 1) ∧ f = r1 j f + X j * g := by
  set g := f.divMonomial (Finsupp.single j 1)
  set r := f.modMonomial (Finsupp.single j 1)
  have h1 : X j * g + r = f := divMonomial_add_modMonomial_single f j
  have hr : r1 j r = r := by
    apply r1_of_mod
    intro s hs
    by_contra hne
    apply hs
    apply coeff_modMonomial_of_le
    rw [Finsupp.single_le_iff]
    omega
  refine ⟨g, ?_, ?_⟩
  · intro s hs
    have := hf hs
    simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at this
    show (Finsupp.weight 1) s = d - 1
    omega
  · have : r1 j f = r := by
      rw [← h1, r1, map_add, map_mul, bind₁_X_right, if_pos rfl, zero_mul, zero_add]
      exact hr
    rw [this, add_comm]
    exact h1.symm

lemma rep_restrict (S : Finset (Fin n)) {f : MvPolynomial (Fin n) k} {h : ℕ} (H : IsRep f h) :
    IsRep (restrict S f) h := by
  obtain ⟨u, v, hu, hv, hf⟩ := H
  refine ⟨fun i => restrict S (u i), fun i => restrict S (v i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha, hu'⟩ := hu i
    exact ⟨a, ha, restrict_hom S hu'⟩
  · intro i
    obtain ⟨a, ha, hu'⟩ := hv i
    exact ⟨a, ha, restrict_hom S hu'⟩
  · rw [hf, restrict, map_sum]
    simp only [map_mul]
    rfl

lemma rep_succ (j : Fin n) {f : MvPolynomial (Fin n) k} {d h : ℕ} (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d) (H : IsRep (r1 j f) h) : IsRep f (h + 1) := by
  obtain ⟨g, hg, hfg⟩ := decomp j hf
  obtain ⟨u, v, hu, hv, hf'⟩ := H
  refine ⟨Fin.cons (X j) u, Fin.cons g v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨1, le_rfl, isHomogeneous_X _ _⟩
    · simpa using hu i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨d - 1, by omega, hg⟩
    · simpa using hv i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hf', add_comm]
    exact hfg

/-- Substitution of `0` for the variables `x_0, ..., x_{m-1}`. -/
noncomputable def R (m : ℕ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  bind₁ (fun i : Fin n => if i.val < m then 0 else X i)

lemma R_hom (m : ℕ) {p : MvPolynomial (Fin n) k} {a : ℕ} (hp : p.IsHomogeneous a) :
    (R m p).IsHomogeneous a := by
  have := hp.aeval (fun i : Fin n => if i.val < m then (0 : MvPolynomial (Fin n) k) else X i)
    (n := 1)
    (fun i => by
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _)
  rw [one_mul] at this
  exact this

lemma R_succ (m : ℕ) (hm : m < n) (p : MvPolynomial (Fin n) k) :
    r1 ⟨m, hm⟩ (R m p) = R (m + 1) p := by
  unfold r1 R
  rw [bind₁_bind₁]
  congr 2
  funext i
  by_cases h1 : i.val < m
  · have h2 : i.val < m + 1 := by omega
    simp [h1, h2]
  · by_cases h3 : i.val = m
    · have h2 : i.val < m + 1 := by omega
      have h4 : i = ⟨m, hm⟩ := Fin.ext h3
      simp [h1, h2, h4]
    · have h2 : ¬ i.val < m + 1 := by omega
      have h4 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
      simp [h1, h2, h4]

lemma R_zero (p : MvPolynomial (Fin n) k) : R 0 p = p := by
  unfold R
  simp

lemma R_n {p : MvPolynomial (Fin n) k} {d : ℕ} (hp : p.IsHomogeneous d) (hd : 1 ≤ d) :
    R n p = 0 := by
  unfold R
  have : (fun i : Fin n => if i.val < n then (0 : MvPolynomial (Fin n) k) else X i) =
      fun _ => 0 := by
    funext i
    simp [i.isLt]
  rw [this]
  change aeval (fun _ => (0 : MvPolynomial (Fin n) k)) p = 0
  rw [aeval_zero']
  have : constantCoeff p = 0 := by
    rw [constantCoeff_eq]
    apply hp.coeff_eq_zero
    simp
    omega
  rw [this, map_zero]

/-- A form of degree at least two in `n` variables is a sum of `n` products of forms of degree at
least one, so `h_k(f) ≤ n`. -/
lemma rep_all {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 2 ≤ d) :
    IsRep f n := by
  have key : ∀ t, t ≤ n → IsRep (R (n - t) f) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero, R_n hf (by omega)]
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ t ih =>
      intro ht
      have hlt : n - (t + 1) < n := by omega
      apply rep_succ ⟨n - (t + 1), hlt⟩ (R_hom _ hf) hd
      rw [R_succ _ hlt]
      have : n - (t + 1) + 1 = n - t := by omega
      rw [this]
      exact ih (by omega)
  have := key n le_rfl
  rwa [Nat.sub_self, R_zero] at this

/-- Setting the variables of `S` to zero after setting `x_j` to zero, for `j ∈ S`, is the same as
setting the variables of `S` to zero. -/
lemma restrict_restrict_single {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (f : MvPolynomial (Fin n) k) : restrict S (restrict {j} f) = restrict S f := by
  unfold restrict
  rw [bind₁_bind₁]
  congr 2
  funext i
  by_cases hi : i = j
  · subst hi
    simp [hj]
  · simp [hi]


/-- Krull: a representation with `h` terms gives a prime of height at most `2h` containing all
partial derivatives. -/
lemma exists_prime_of_rep {g : MvPolynomial (Fin n) k} {h : ℕ} (H : IsRep g h) :
    ∃ P : Ideal (MvPolynomial (Fin n) k), P.IsPrime ∧ P.height ≤ ((2 * h : ℕ) : ℕ∞) ∧
      ∀ v, pderiv v g ∈ P := by
  classical
  obtain ⟨u, w, hu, hw, hg⟩ := H
  set s : Finset (MvPolynomial (Fin n) k) := Finset.univ.image u ∪ Finset.univ.image w with hs
  have hcard : s.card ≤ 2 * h := by
    calc s.card ≤ (Finset.univ.image u).card + (Finset.univ.image w).card :=
          Finset.card_union_le _ _
      _ ≤ h + h := by
        gcongr
        · exact (Finset.card_image_le).trans (by simp)
        · exact (Finset.card_image_le).trans (by simp)
      _ = 2 * h := by ring
  have hcc : ∀ p : MvPolynomial (Fin n) k, (∃ a, 1 ≤ a ∧ p.IsHomogeneous a) →
      p ∈ RingHom.ker (constantCoeff : MvPolynomial (Fin n) k →+* k) := by
    rintro p ⟨a, ha, hp⟩
    rw [RingHom.mem_ker, constantCoeff_eq]
    apply hp.coeff_eq_zero
    simp
    omega
  have hle : Ideal.span (s : Set (MvPolynomial (Fin n) k)) ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin n) k →+* k) := by
    rw [Ideal.span_le]
    intro p hp
    rw [hs, Finset.coe_union, Set.mem_union] at hp
    rcases hp with hp | hp
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hcc _ (hu i)
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hcc _ (hw i)
  have hne : Ideal.span (s : Set (MvPolynomial (Fin n) k)) ≠ ⊤ := by
    intro htop
    have : (1 : MvPolynomial (Fin n) k) ∈
        RingHom.ker (constantCoeff : MvPolynomial (Fin n) k →+* k) :=
      hle (htop ▸ Submodule.mem_top)
    simp at this
  obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_minimalPrimes hne
  refine ⟨P, hP.1.1, ?_, ?_⟩
  · calc P.height ≤ s.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
      _ ≤ ((2 * h : ℕ) : ℕ∞) := by exact_mod_cast hcard
  · intro v
    have hsub : Ideal.span (s : Set (MvPolynomial (Fin n) k)) ≤ P := hP.1.2
    have hmem : ∀ p ∈ s, p ∈ P := fun p hp => hsub (Ideal.subset_span hp)
    rw [hg, map_sum]
    refine Ideal.sum_mem _ (fun i _ => ?_)
    rw [pderiv_mul]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
    · exact hmem _ (by simp [hs])
    · exact hmem _ (by simp [hs])


/-- The substitution killing the variables in `T`. -/
noncomputable def kill (T : Finset (Fin n)) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  bind₁ (fun i => if i ∈ T then 0 else X i)

lemma kill_X (T : Finset (Fin n)) (i : Fin n) :
    kill T (X i : MvPolynomial (Fin n) k) = if i ∈ T then 0 else X i := by
  simp [kill]

lemma kill_kill {T T' : Finset (Fin n)} (h : T ⊆ T') (p : MvPolynomial (Fin n) k) :
    kill T' (kill T p) = kill T' p := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, kill_X]
  by_cases hi : i ∈ T
  · simp [hi, h hi]
  · simp [hi, kill_X]

lemma sub_kill_mem (P : Ideal (MvPolynomial (Fin n) k)) (T : Finset (Fin n))
    (hT : ∀ t ∈ T, (X t : MvPolynomial (Fin n) k) ∈ P) (p : MvPolynomial (Fin n) k) :
    p - kill T p ∈ P := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [kill]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact P.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, kill_X]
    have : p * X i - kill T p * (if i ∈ T then 0 else X i) =
        (p - kill T p) * X i + kill T p * (X i - if i ∈ T then 0 else X i) := by ring
    rw [this]
    refine P.add_mem (P.mul_mem_right _ hp) (P.mul_mem_left _ ?_)
    by_cases hi : i ∈ T
    · simpa [hi] using hT i hi
    · simp [hi]

lemma height_ge_vars (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (T : Finset (Fin n))
    (hT : ∀ t ∈ T, (X t : MvPolynomial (Fin n) k) ∈ P) : (T.card : ℕ∞) ≤ P.height := by
  classical
  let Q : Finset (Fin n) → Ideal (MvPolynomial (Fin n) k) := fun T =>
    RingHom.ker (kill T : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k).toRingHom
  have hQprime : ∀ T, (Q T).IsPrime := fun T => RingHom.ker_isPrime _
  have hQ : ∀ T : Finset (Fin n), (T.card : ℕ∞) ≤ (Q T).height := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have := hQprime T
      have := hQprime (insert a T)
      have hlt : Q T < Q (insert a T) := by
        refine lt_of_le_of_ne ?_ ?_
        · intro p hp
          simp only [Q, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp ⊢
          rw [← kill_kill (Finset.subset_insert a T), hp, map_zero]
        · intro heq
          have h1 : (X a : MvPolynomial (Fin n) k) ∈ Q (insert a T) := by
            simp [Q, kill_X]
          rw [← heq] at h1
          simp [Q, kill_X, ha] at h1
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      calc (T.card : ℕ∞) + 1 ≤ (Q T).height + 1 := by gcongr
        _ ≤ _ := this
  have hle : Q T ≤ P := by
    intro p hp
    simp only [Q, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp
    have := sub_kill_mem P T hT p
    rwa [hp, sub_zero] at this
  exact (hQ T).trans (Ideal.height_mono hle)


lemma bind_fix (T : Finset (Fin n)) (g : Fin n → MvPolynomial (Fin n) k)
    (hg : ∀ v, v ∉ T → g v = X v) (p : MvPolynomial (Fin n) k) (hp : kill T p = p) :
    bind₁ g p = p := by
  have : (bind₁ g).comp (kill T) = (kill T : MvPolynomial (Fin n) k →ₐ[k] _) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, kill_X]
    by_cases hv : v ∈ T
    · simp [hv]
    · simp [hv, hg v hv]
  conv_lhs => rw [← hp]
  rw [← AlgHom.comp_apply, this, hp]

/-- If a prime contains `X t + r t` for `t ∈ T`, where the `r t` do not involve the variables in
`T`, then its height is at least `|T|` (triangular change of coordinates). -/
lemma height_ge_tri (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (T : Finset (Fin n))
    (r : Fin n → MvPolynomial (Fin n) k) (hr : ∀ t ∈ T, kill T (r t) = r t)
    (hP : ∀ t ∈ T, (X t + r t : MvPolynomial (Fin n) k) ∈ P) : (T.card : ℕ∞) ≤ P.height := by
  classical
  let g : Fin n → MvPolynomial (Fin n) k := fun v => if v ∈ T then X v + r v else X v
  let g' : Fin n → MvPolynomial (Fin n) k := fun v => if v ∈ T then X v - r v else X v
  have hg : ∀ v, v ∉ T → g v = X v := fun v hv => by simp [g, hv]
  have hg' : ∀ v, v ∉ T → g' v = X v := fun v hv => by simp [g', hv]
  have h1 : (bind₁ g).comp (bind₁ g') = AlgHom.id k (MvPolynomial (Fin n) k) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply]
    by_cases hv : v ∈ T
    · simp only [g', hv, if_true, map_sub, bind₁_X_right, bind_fix T g hg (r v) (hr v hv)]
      simp [g, hv]
    · simp [g', g, hv]
  have h2 : (bind₁ g').comp (bind₁ g) = AlgHom.id k (MvPolynomial (Fin n) k) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply]
    by_cases hv : v ∈ T
    · simp only [g, hv, if_true, map_add, bind₁_X_right, bind_fix T g' hg' (r v) (hr v hv)]
      simp [g', hv]
    · simp [g', g, hv]
  let e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k := AlgEquiv.ofAlgHom _ _ h1 h2
  let P' : Ideal (MvPolynomial (Fin n) k) := P.comap (e.toRingEquiv : MvPolynomial (Fin n) k →+* _)
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hT : ∀ t ∈ T, (X t : MvPolynomial (Fin n) k) ∈ P' := by
    intro t ht
    simp only [P', Ideal.mem_comap]
    have : (e.toRingEquiv : MvPolynomial (Fin n) k →+* _) (X t) = X t + r t := by
      simp [e, g, ht]
    rw [this]
    exact hP t ht
  have := height_ge_vars P' T hT
  rwa [show P'.height = P.height from RingEquiv.height_comap _ _] at this


section blocks

variable {β : Type} [Fintype β] [DecidableEq β] (b : Fin n → β)

/-- Block sum of the variables of block `i` that are not in `S`. -/
noncomputable def ws (S : Finset (Fin n)) (i : β) : MvPolynomial (Fin n) k :=
  ∑ j, if b j = i ∧ j ∉ S then X j else 0

/-- `∑ ε_i w_i^d` with the variables of `S` set to zero. -/
noncomputable def Fp (ε : β → k) (d : ℕ) (S : Finset (Fin n)) : MvPolynomial (Fin n) k :=
  ∑ i, C (ε i) * (ws b S i) ^ d

/-- The product of all variables. -/
noncomputable def Pr : MvPolynomial (Fin n) k := ∏ j, X j

omit [Fintype β] in
lemma pderiv_ws (S : Finset (Fin n)) (i : β) (v : Fin n) :
    pderiv v (ws (k := k) b S i) = if b v = i ∧ v ∉ S then 1 else 0 := by
  classical
  simp only [ws, map_sum, apply_ite (pderiv v), map_zero, pderiv_X]
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    split_ifs <;> simp [hj.symm]
  · simp

lemma pderiv_Fp (ε : β → k) (d : ℕ) (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    pderiv v (Fp b ε d S) = C (ε (b v) * d) * (ws b S (b v)) ^ (d - 1) := by
  classical
  simp only [Fp, map_sum, pderiv_C_mul, pderiv_pow, pderiv_ws]
  rw [Finset.sum_eq_single (b v)]
  · simp [hv, map_mul]
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma pderiv_prod_notMem (v : Fin n) (s : Finset (Fin n)) (hv : v ∉ s) :
    pderiv v (∏ j ∈ s, (X j : MvPolynomial (Fin n) k)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih (fun h => hv (Finset.mem_insert_of_mem h)),
      pderiv_X_of_ne (by rintro rfl; exact hv (Finset.mem_insert_self _ _))]
    simp

lemma pderiv_Pr (v : Fin n) :
    pderiv v (Pr : MvPolynomial (Fin n) k) = ∏ j ∈ Finset.univ.erase v, X j := by
  classical
  rw [Pr, ← Finset.mul_prod_erase Finset.univ X (Finset.mem_univ v), pderiv_mul, pderiv_X_self,
    pderiv_prod_notMem v _ (Finset.notMem_erase v _)]
  simp

omit [Fintype β] in
lemma kill_ws (S : Finset (Fin n)) (i : β) :
    kill S (ws (k := k) b ∅ i) = ws b S i := by
  simp only [ws, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : b j = i <;> by_cases h2 : j ∈ S <;> simp [h1, h2, kill_X]

lemma kill_Fp (ε : β → k) (d : ℕ) (S : Finset (Fin n)) :
    kill S (Fp b ε d ∅) = Fp b ε d S := by
  simp only [Fp, map_sum, map_mul, map_pow, kill_ws]
  simp [kill]

lemma kill_Pr (S : Finset (Fin n)) (hS : S.Nonempty) :
    kill S (Pr : MvPolynomial (Fin n) k) = 0 := by
  obtain ⟨s, hs⟩ := hS
  simp only [Pr, map_prod, kill_X]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

lemma height_ge_blocks (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (S U : Finset (Fin n))
    (hUS : U ⊆ S) (r : β → Fin n) (hrb : ∀ i, b (r i) = i) (hrS : ∀ i, r i ∉ S)
    (hw : ∀ i, ws b S i ∈ P) (hU : ∀ u ∈ U, (X u : MvPolynomial (Fin n) k) ∈ P) :
    ((U.card + Fintype.card β : ℕ) : ℕ∞) ≤ P.height := by
  classical
  set T : Finset (Fin n) := U ∪ Finset.univ.image r with hT
  have hrinj : Function.Injective r := fun i i' h => by rw [← hrb i, ← hrb i', h]
  have hdisj : Disjoint U (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu'
    exact hrS i (hUS hu)
  have hcard : T.card = U.card + Fintype.card β := by
    rw [hT, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hrinj]
    rfl
  let rp : Fin n → MvPolynomial (Fin n) k := fun t =>
    if t ∈ U then 0 else ∑ j, if b j = b t ∧ j ∉ S ∧ j ≠ t then X j else 0
  have hTr : ∀ t ∈ T, t ∉ U → t = r (b t) := by
    intro t ht htU
    rw [hT, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact absurd ht htU
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      rw [hrb]
  have hkill : ∀ t ∈ T, kill T (rp t) = rp t := by
    intro t ht
    by_cases htU : t ∈ U
    · simp [rp, htU]
    · simp only [rp, htU, if_false, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hc : b j = b t ∧ j ∉ S ∧ j ≠ t
      · have hjT : j ∉ T := by
          rw [hT, Finset.mem_union, not_or]
          refine ⟨fun h => hc.2.1 (hUS h), fun h => ?_⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
          apply hc.2.2
          rw [hTr t ht htU, ← hc.1, hrb]
        simp [hc, kill_X, hjT]
      · simp [hc]
  have hmem : ∀ t ∈ T, (X t + rp t : MvPolynomial (Fin n) k) ∈ P := by
    intro t ht
    by_cases htU : t ∈ U
    · simpa [rp, htU] using hU t htU
    · have htS : t ∉ S := by rw [hTr t ht htU]; exact hrS _
      have : (X t + rp t : MvPolynomial (Fin n) k) = ws b S (b t) := by
        simp only [rp, htU, if_false, ws]
        have hx : (X t : MvPolynomial (Fin n) k) = ∑ j, if j = t then X j else 0 := by simp
        rw [hx, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = t
        · subst hj; simp [htS]
        · simp [hj]
      rw [this]
      exact hw _
  have := height_ge_tri P T rp hkill hmem
  rwa [hcard] at this


lemma C_not_mem (P : Ideal (MvPolynomial (Fin n) k)) [hP : P.IsPrime] {a : k} (ha : a ≠ 0) :
    (C a : MvPolynomial (Fin n) k) ∉ P := by
  intro hC
  apply hP.ne_top
  exact Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.mpr ha).map C)

lemma lowerA [CharZero k] (ε : β → k) (hε : ∀ i, ε i ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (S : Finset (Fin n)) (N : ℕ) (hb : ∀ i, (Finset.univ.filter (fun j => b j = i)).card = N)
    (hSN : S.card < N) {h : ℕ} (H : IsRep (Fp b ε d S) h) : Fintype.card β ≤ 2 * h := by
  classical
  obtain ⟨P, hP, hPh, hder⟩ := exists_prime_of_rep H
  have hpiv : ∀ i, ∃ j, b j = i ∧ j ∉ S := by
    intro i
    obtain ⟨j, hj, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := Finset.univ.filter (fun j => b j = i)) (by rw [hb]; exact hSN)
    exact ⟨j, (Finset.mem_filter.mp hj).2, hjS⟩
  choose r hrb hrS using hpiv
  have hw : ∀ i, ws b S i ∈ P := by
    intro i
    have h1 := hder (r i)
    rw [pderiv_Fp b ε d S (r i) (hrS i), hrb] at h1
    rcases hP.mem_or_mem h1 with h2 | h2
    · exact absurd h2 (C_not_mem P (mul_ne_zero (hε i) (by exact_mod_cast (by omega : d ≠ 0))))
    · exact hP.mem_of_pow_mem _ h2
  have := height_ge_blocks b P S ∅ (Finset.empty_subset _) r hrb hrS hw (by simp)
  simp only [Finset.card_empty, zero_add] at this
  have := this.trans hPh
  exact_mod_cast this

lemma caseA [CharZero k] (ε : β → k) (hε : ∀ i, ε i ≠ 0) (N : ℕ)
    (hb : ∀ i, (Finset.univ.filter (fun j => b j = i)).card = N) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (P : Ideal (MvPolynomial (Fin n) k)) [hP : P.IsPrime] (l : Fin n)
    (hl : (X l : MvPolynomial (Fin n) k) ∈ P)
    (hder : ∀ v, pderiv v (Fp b ε n ∅ + Pr) ∈ P) : ∀ i, ws b ∅ i ∈ P := by
  classical
  intro i
  obtain ⟨j, hj, hjl⟩ := Finset.exists_mem_ne (s := Finset.univ.filter (fun j => b j = i))
    (by rw [hb]; omega) l
  have hbj : b j = i := (Finset.mem_filter.mp hj).2
  have h1 := hder j
  rw [map_add, pderiv_Fp b ε n ∅ j (Finset.notMem_empty j), pderiv_Pr, hbj] at h1
  have hprod : (∏ t ∈ Finset.univ.erase j, (X t : MvPolynomial (Fin n) k)) ∈ P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
    exact P.mul_mem_right _ hl
  have h2 := (Ideal.add_mem_iff_left P hprod).mp h1
  rcases hP.mem_or_mem h2 with h3 | h3
  · exact absurd h3 (C_not_mem P (mul_ne_zero (hε i) (by exact_mod_cast (by omega : n ≠ 0))))
  · exact hP.mem_of_pow_mem _ h3

lemma caseB [CharZero k] (ε : β → k) (hε2 : ∀ i, ε i ^ 2 = 1) (N : ℕ)
    (hb : ∀ i, (Finset.univ.filter (fun j => b j = i)).card = N) (hN : 2 ≤ N)
    (hβ : 0 < Fintype.card β) (hn : n = Fintype.card β * N)
    (P : Ideal (MvPolynomial (Fin n) k)) [hP : P.IsPrime]
    (hder : ∀ v, pderiv v (Fp b ε n ∅ + Pr) ∈ P) : ∃ l, (X l : MvPolynomial (Fin n) k) ∈ P := by
  classical
  by_contra hno
  push Not at hno
  let π := Ideal.Quotient.mk P
  have hx : ∀ j, π (X j) ≠ 0 := fun j h => hno j (Ideal.Quotient.eq_zero_iff_mem.mp h)
  set Pb := ∏ j, π (X j) with hPb
  have hPb0 : Pb ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hd : ∀ v, π (C (ε (b v) * n)) * π (ws b ∅ (b v)) ^ (n - 1) +
      ∏ j ∈ Finset.univ.erase v, π (X j) = 0 := by
    intro v
    have := hder v
    rw [map_add, pderiv_Fp b ε n ∅ v (Finset.notMem_empty v), pderiv_Pr,
      ← Ideal.Quotient.eq_zero_iff_mem] at this
    simpa only [map_add, map_mul, map_pow, map_prod] using this
  have hme : ∀ v, π (X v) * ∏ j ∈ Finset.univ.erase v, π (X j) = Pb :=
    fun v => by rw [hPb]; exact Finset.mul_prod_erase _ (fun j => π (X j)) (Finset.mem_univ v)
  have hsame : ∀ v v', b v = b v' → π (X v) = π (X v') := by
    intro v v' hvv
    have e1 := hd v
    have e2 := hd v'
    rw [← hvv] at e2
    have e3 : ∏ j ∈ Finset.univ.erase v, π (X j) = ∏ j ∈ Finset.univ.erase v', π (X j) := by
      linear_combination e1 - e2
    have : π (X v') * Pb = π (X v) * Pb := by
      calc π (X v') * Pb = π (X v') * (π (X v) * ∏ j ∈ Finset.univ.erase v, π (X j)) := by
            rw [hme v]
        _ = π (X v) * (π (X v') * ∏ j ∈ Finset.univ.erase v', π (X j)) := by rw [e3]; ring
        _ = π (X v) * Pb := by rw [hme v']
    exact (mul_right_cancel₀ hPb0 this).symm
  have hpiv : ∀ i, ∃ j, b j = i := by
    intro i
    obtain ⟨j, hj⟩ : (Finset.univ.filter (fun j => b j = i)).Nonempty := by
      rw [← Finset.card_pos, hb]; omega
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  choose p hp using hpiv
  set a : β → MvPolynomial (Fin n) k ⧸ P := fun i => π (X (p i)) with ha
  have hxa : ∀ j, π (X j) = a (b j) := fun j => hsame j (p (b j)) (hp _).symm
  have hw : ∀ i, π (ws b ∅ i) = (N : MvPolynomial (Fin n) k ⧸ P) * a i := by
    intro i
    calc π (ws b ∅ i) = ∑ j ∈ Finset.univ.filter (fun j => b j = i), π (X j) := by
          simp [ws, map_sum, Finset.sum_filter, apply_ite π]
      _ = ∑ j ∈ Finset.univ.filter (fun j => b j = i), a i :=
          Finset.sum_congr rfl (fun j hj => by rw [hxa, (Finset.mem_filter.mp hj).2])
      _ = N * a i := by rw [Finset.sum_const, hb, nsmul_eq_mul]
  have hPbeq : Pb = ∏ i, a i ^ N := by
    rw [hPb]
    calc ∏ j, π (X j) = ∏ j, a (b j) := Finset.prod_congr rfl (fun j _ => hxa j)
      _ = ∏ i, ∏ j ∈ Finset.univ.filter (fun j => b j = i), a i :=
          (Finset.prod_fiberwise' Finset.univ b a).symm
      _ = ∏ i, a i ^ N := Finset.prod_congr rfl (fun i _ => by rw [Finset.prod_const, hb])
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  have hsq : ∀ i,
      ((n : MvPolynomial (Fin n) k ⧸ P) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1)) ^ 2
      * (a i ^ n) ^ 2 = Pb ^ 2 := by
    intro i
    have e1 := hd (p i)
    rw [hp, hw] at e1
    have hc : π (C (ε i * n)) ^ 2 = (n : MvPolynomial (Fin n) k ⧸ P) ^ 2 := by
      rw [← map_pow, ← map_pow, mul_pow, hε2, one_mul, ← map_natCast π, ← map_pow]
      simp
    have e2 : π (C (ε i * n)) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1) * a i ^ n = - Pb := by
      have : a i ^ n = a i * a i ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hai : π (X (p i)) = a i := rfl
      rw [this, ← hme (p i), hai]
      linear_combination (a i) * e1
    calc ((n : MvPolynomial (Fin n) k ⧸ P) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1)) ^ 2
          * (a i ^ n) ^ 2 = (π (C (ε i * n)) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1)
            * a i ^ n) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hc]
      _ = Pb ^ 2 := by rw [e2]; ring
  have hprod : ((n : MvPolynomial (Fin n) k ⧸ P) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1))
      ^ (2 * Fintype.card β) * Pb ^ (2 * Fintype.card β) = Pb ^ (2 * Fintype.card β) := by
    have h1 : ∏ i, (((n : MvPolynomial (Fin n) k ⧸ P) * (N : MvPolynomial (Fin n) k ⧸ P) ^ (n - 1))
        ^ 2 * (a i ^ n) ^ 2) = ∏ _i : β, Pb ^ 2 := Finset.prod_congr rfl (fun i _ => hsq i)
    have h2 : ∏ i, (a i ^ n) ^ 2 = Pb ^ (2 * Fintype.card β) := by
      rw [hPbeq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← pow_mul, ← pow_mul]
      congr 1
      rw [hn]
      ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, h2,
      ← pow_mul, ← pow_mul] at h1
    exact h1
  have hK : ((n * N ^ (n - 1)) ^ (2 * Fintype.card β) : ℕ) = (1 : MvPolynomial (Fin n) k ⧸ P) := by
    push_cast
    exact mul_right_cancel₀ (pow_ne_zero _ hPb0) (by rw [hprod, one_mul])
  have hK' : (((n * N ^ (n - 1)) ^ (2 * Fintype.card β) : ℕ) : k) = 1 := by
    apply (algebraMap k (MvPolynomial (Fin n) k ⧸ P)).injective
    rw [map_natCast, map_one]
    exact hK
  have hK'' : (n * N ^ (n - 1)) ^ (2 * Fintype.card β) = 1 := by exact_mod_cast hK'
  rcases Nat.pow_eq_one.mp hK'' with hK3 | hK3
  swap
  · omega
  have : 2 ≤ n := by rw [hn]; nlinarith
  have : n ≤ n * N ^ (n - 1) := Nat.le_mul_of_pos_right _ (by positivity)
  omega


omit [Fintype β] in
lemma ws_empty_eq (l : Fin n) (i : β) :
    ws (k := k) b ∅ i = ws b {l} i + if b l = i then X l else 0 := by
  classical
  simp only [ws]
  have hx : (if b l = i then (X l : MvPolynomial (Fin n) k) else 0) =
      ∑ j, if j = l ∧ b j = i then X j else 0 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = l
  · subst hj; simp
  · simp [hj]

lemma lowerB [CharZero k] (ε : β → k) (hε2 : ∀ i, ε i ^ 2 = 1) (N : ℕ)
    (hb : ∀ i, (Finset.univ.filter (fun j => b j = i)).card = N) (hN : 2 ≤ N)
    (hβ : 0 < Fintype.card β) (hn : n = Fintype.card β * N) {h : ℕ}
    (H : IsRep (Fp b ε n ∅ + Pr) h) : Fintype.card β + 1 ≤ 2 * h := by
  classical
  obtain ⟨P, hP, hPh, hder⟩ := exists_prime_of_rep H
  have hε : ∀ i, ε i ≠ 0 := fun i h0 => by have := hε2 i; rw [h0] at this; simp at this
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  obtain ⟨l, hl⟩ := caseB b ε hε2 N hb hN hβ hn P hder
  have hA := caseA b ε hε N hb hN hn1 P l hl hder
  have hw : ∀ i, ws b {l} i ∈ P := by
    intro i
    have := hA i
    rw [ws_empty_eq b l i] at this
    refine (Ideal.add_mem_iff_left P ?_).mp this
    split_ifs
    · exact hl
    · exact P.zero_mem
  have hpiv : ∀ i, ∃ j, b j = i ∧ j ∉ ({l} : Finset (Fin n)) := by
    intro i
    obtain ⟨j, hj, hjl⟩ := Finset.exists_mem_ne (s := Finset.univ.filter (fun j => b j = i))
      (by rw [hb]; omega) l
    exact ⟨j, (Finset.mem_filter.mp hj).2, by simpa using hjl⟩
  choose r hrb hrS using hpiv
  have := height_ge_blocks b P {l} {l} (subset_refl _) r hrb hrS hw (by simpa using hl)
  have := this.trans hPh
  simp only [Finset.card_singleton] at this
  have : 1 + Fintype.card β ≤ 2 * h := by exact_mod_cast this
  omega

omit [Fintype β] in
lemma ws_hom (S : Finset (Fin n)) (i : β) : (ws (k := k) b S i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

lemma Fp_hom (ε : β → k) (d : ℕ) (S : Finset (Fin n)) : (Fp b ε d S).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  have := (isHomogeneous_C (Fin n) (ε i)).mul ((ws_hom b S i).pow d)
  simpa using this

lemma Pr_hom : (Pr : MvPolynomial (Fin n) k).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun j : Fin n => (X j : MvPolynomial (Fin n) k))
    (fun _ => 1) (fun j _ => isHomogeneous_X _ _)
  simpa [Pr] using this

lemma prod_erase_hom (v : Fin n) :
    (∏ j ∈ Finset.univ.erase v, (X j : MvPolynomial (Fin n) k)).IsHomogeneous (n - 1) := by
  have := IsHomogeneous.prod (Finset.univ.erase v) (fun j : Fin n => (X j : MvPolynomial (Fin n) k))
    (fun _ => 1) (fun j _ => isHomogeneous_X _ _)
  simpa [Finset.card_erase_of_mem] using this

end blocks

section pairs

variable {m : ℕ} (b : Fin n → Fin m × Fin 2)

/-- The signs `+1` on `(i, 0)` and `-1` on `(i, 1)`. -/
def eps (i : Fin m × Fin 2) : k := if i.2 = 0 then 1 else -1

lemma eps_sq (i : Fin m × Fin 2) : (eps i : k) ^ 2 = 1 := by
  unfold eps; split_ifs <;> simp

lemma Fp_rep (d : ℕ) (hd : 2 ≤ d) (S : Finset (Fin n)) : IsRep (Fp b (eps (k := k)) d S) m := by
  classical
  let y : Fin m → MvPolynomial (Fin n) k := fun i => ws b S (i, 0)
  let z : Fin m → MvPolynomial (Fin n) k := fun i => ws b S (i, 1)
  refine ⟨fun i => y i - z i, fun i => ∑ t ∈ Finset.range d, y i ^ t * z i ^ (d - 1 - t),
    fun i => ⟨1, le_rfl, (ws_hom b S _).sub (ws_hom b S _)⟩, fun i => ⟨d - 1, by omega, ?_⟩, ?_⟩
  · apply IsHomogeneous.sum
    intro t ht
    rw [Finset.mem_range] at ht
    have := ((ws_hom b S (i, 0)).pow t).mul ((ws_hom (k := k) b S (i, 1)).pow (d - 1 - t))
    convert this using 1
    omega
  · rw [Fp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show _ = (y i - z i) * ∑ t ∈ Finset.range d, y i ^ t * z i ^ (d - 1 - t)
    rw [Fin.sum_univ_two, mul_comm (y i - z i), geom_sum₂_mul]
    simp [eps, y, z]
    ring

end pairs


/-- Part (1): the claim as written, with `M' = 1 / (h + 1)`. -/
lemma part1 : ∀ M : ℕ, 0 < M → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (k : Type u) [Field k] (n d : ℕ) (f : MvPolynomial (Fin n) k), 1 < d →
        f.IsHomogeneous d →
        (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) →
        ∃ M' : ℝ, 0 < M' ∧ ∀ C : ℕ, 0 < C → X * C < schmidtRank f →
          ∃ S : Finset (Fin n), S.card = M * C ∧
            (schmidtRank (restrict S f) : ℝ) ≤ schmidtRank f - M' * C := by
  intro M hM
  refine ⟨M, ?_⟩
  intro X hX k _ n d f hd hf hyp
  refine ⟨1 / ((schmidtRank f : ℝ) + 1), by positivity, ?_⟩
  intro C hC hXC
  set h := schmidtRank f with hh
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hX1 : (1 : ℝ) ≤ X := le_trans hM1 hX
  -- `h ≤ n`
  have hn : h ≤ n := Nat.sInf_le (rep_all hf (by omega))
  have hMC : ((M * C : ℕ) : ℝ) < h := by
    push_cast
    calc (M : ℝ) * C ≤ X * C := by gcongr
      _ < h := hXC
  have hMCn : M * C ≤ n := by
    have : M * C < h := by exact_mod_cast hMC
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hMCn)
  refine ⟨S, hS, ?_⟩
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hS]
    exact Nat.mul_pos hM hC
  obtain ⟨j, hj⟩ := hSne
  -- `h ≥ 2`
  have h2 : 2 ≤ h := by
    have : (1 : ℝ) < h := by
      calc (1 : ℝ) ≤ X * C := by nlinarith
        _ < h := hXC
    have : 1 < h := by exact_mod_cast this
    omega
  have hj' := hyp j
  have hpos : 0 < schmidtRank (restrict {j} f) := by omega
  have hmem : IsRep (restrict {j} f) (schmidtRank (restrict {j} f)) :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  have hle : schmidtRank (restrict S f) ≤ h - 1 := by
    rw [← hj', ← restrict_restrict_single hj f]
    exact Nat.sInf_le (rep_restrict S hmem)
  have hle' : (schmidtRank (restrict S f) : ℝ) ≤ (h : ℝ) - 1 := by
    have : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← this]
    exact_mod_cast hle
  have hfrac : 1 / ((h : ℝ) + 1) * C ≤ 1 := by
    have hCh : (C : ℝ) ≤ h := by
      calc (C : ℝ) ≤ X * C := by nlinarith
        _ ≤ h := hXC.le
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  linarith

lemma restrict_eq_kill (S : Finset (Fin n)) (p : MvPolynomial (Fin n) k) :
    restrict S p = kill S p := rfl

lemma fiber_card {β : Type} [Fintype β] [DecidableEq β] (N : ℕ) (e : Fin n ≃ β × Fin N)
    (i : β) : (Finset.univ.filter (fun j => (e j).1 = i)).card = N := by
  classical
  rw [Finset.card_equiv e (t := Finset.univ.filter (fun p : β × Fin N => p.1 = i))
    (by intro j; simp)]
  have : Finset.univ.filter (fun p : β × Fin N => p.1 = i) =
      ({i} : Finset β) ×ˢ (Finset.univ : Finset (Fin N)) := by
    ext ⟨p1, p2⟩
    simp [eq_comm]
  rw [this, Finset.card_product]
  simp

/-- Part (2): the examples. -/
lemma part2 : ∀ M : ℕ, 0 < M → ∀ X : ℝ, ∀ M' : ℝ, 0 < M' →
      ∀ (k : Type u) [Field k] [CharZero k],
        ∃ (n d : ℕ) (f : MvPolynomial (Fin n) k) (C : ℕ),
          1 < d ∧ f.IsHomogeneous d ∧
          (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) ∧
          0 < C ∧ X * C < schmidtRank f ∧ M * C ≤ n ∧
          ∀ S : Finset (Fin n), S.card = M * C →
            (schmidtRank f : ℝ) - M' * C < schmidtRank (restrict S f) := by
  classical
  intro M hM X M' hM' k _ _
  set C : ℕ := ⌈1 / M'⌉₊ + 1 with hC
  set m : ℕ := ⌈X * C⌉₊ + 1 with hm
  set N : ℕ := M * C + 2 with hN
  let β := Fin m × Fin 2
  set n : ℕ := Fintype.card (β × Fin N) with hn0
  let e : Fin n ≃ β × Fin N := (Fintype.equivFin _).symm
  let b : Fin n → β := fun j => (e j).1
  have hb : ∀ i, (Finset.univ.filter (fun j => b j = i)).card = N := fiber_card N e
  have hβ : Fintype.card β = 2 * m := by simp [β, mul_comm]
  have hn : n = Fintype.card β * N := by rw [hn0, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ m := by omega
  have hN2 : 2 ≤ N := by omega
  have hβ0 : 0 < Fintype.card β := by omega
  have hn2 : 2 ≤ n := by rw [hn]; nlinarith
  let f : MvPolynomial (Fin n) k := Fp b eps n ∅ + Pr
  -- the rank of `f`
  have hf : schmidtRank f = m + 1 := by
    have hrep : IsRep f (m + 1) := by
      obtain ⟨u, v, hu, hv, hF⟩ := Fp_rep (k := k) b n hn2 ∅
      let j0 : Fin n := ⟨0, by omega⟩
      refine ⟨Fin.cons (MvPolynomial.X j0) u,
        Fin.cons (∏ j ∈ Finset.univ.erase j0, MvPolynomial.X j) v, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨1, le_rfl, isHomogeneous_X _ _⟩
        · simpa using hu i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨n - 1, by omega, prod_erase_hom j0⟩
        · simpa using hv i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hF, Finset.mul_prod_erase _ _ (Finset.mem_univ j0), add_comm]
        rfl
    apply le_antisymm (Nat.sInf_le hrep)
    apply le_csInf ⟨m + 1, hrep⟩
    intro h hh
    have := lowerB b eps eps_sq N hb hN2 hβ0 hn hh
    omega
  -- the rank of `f` with the variables of a small nonempty set `S` set to zero
  have hfS : ∀ S : Finset (Fin n), S.Nonempty → S.card < N → schmidtRank (restrict S f) = m := by
    intro S hS hSN
    have hres : restrict S f = Fp b eps n S := by
      rw [restrict_eq_kill, map_add, kill_Fp, kill_Pr S hS, add_zero]
    rw [hres]
    have hrep : IsRep (Fp b (eps (k := k)) n S) m := Fp_rep b n hn2 S
    apply le_antisymm (Nat.sInf_le hrep)
    apply le_csInf ⟨m, hrep⟩
    intro h hh
    have := lowerA b eps (fun i => by unfold eps; split_ifs <;> norm_num) n (by omega) S N hb hSN hh
    omega
  have hCpos : 0 < C := by omega
  have hMC : 1 < M' * C := by
    have h1 : 1 / M' < C := by
      rw [hC]; push_cast
      linarith [Nat.le_ceil (1 / M')]
    rw [div_lt_iff₀ hM'] at h1
    linarith
  refine ⟨n, n, f, C, by omega, (Fp_hom b eps n ∅).add Pr_hom, ?_, hCpos, ?_, ?_, ?_⟩
  · intro j
    rw [hfS {j} (Finset.singleton_nonempty j) (by simp; omega), hf]
    rfl
  · rw [hf]
    push_cast
    have := Nat.le_ceil (X * C)
    rw [hm]
    push_cast
    linarith
  · rw [hn, hβ]
    nlinarith
  · intro S hS
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hS]
      exact Nat.mul_pos hM hCpos
    rw [hfS S hSne (by rw [hS]; omega), hf]
    push_cast
    linarith

section quad

variable {n : ℕ}

/-- The value of a linear form is the value of the linear map given by its coefficients. -/
lemma eval_hom_one {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous 1) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, eval x u = L x := by
  have h : u ∈ homogeneousSubmodule (Fin n) ℝ 1 := hu
  rw [homogeneousSubmodule_one_eq_span_X] at h
  clear hu
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    exact ⟨LinearMap.proj i, fun x => by simp⟩
  | zero => exact ⟨0, fun x => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨L, hL⟩ := hp
    obtain ⟨L', hL'⟩ := hq
    exact ⟨L + L', fun x => by simp [hL, hL']⟩
  | smul a p _ hp =>
    obtain ⟨L, hL⟩ := hp
    exact ⟨a • L, fun x => by simp [hL]⟩

/-- Lower bound: a quadratic form that is positive on the nonzero vectors of a space of dimension
`r` is not a sum of fewer than `r` products. -/
lemma quad_lower {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hV : ∀ x ∈ V, x ≠ 0 → 0 < eval x f) {h : ℕ}
    (H : IsRep f h) : Module.finrank ℝ V ≤ h := by
  classical
  obtain ⟨u, v, hu, hv, hfuv⟩ := H
  choose a ha hua using hu
  choose b hb hvb using hv
  have hL : ∀ i, ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, a i = 1 → ∀ x, eval x (u i) = L x := by
    intro i
    by_cases h1 : a i = 1
    · obtain ⟨L, hL⟩ := eval_hom_one (h1 ▸ hua i)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h h1⟩
  choose L hL using hL
  have hf2 : f = ∑ i, if a i + b i = 2 then u i * v i else 0 := by
    have h1 : homogeneousComponent 2 f = f := by
      rw [homogeneousComponent_of_mem hf, if_pos rfl]
    rw [← h1]
    conv_lhs => rw [hfuv, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [homogeneousComponent_of_mem ((hua i).mul (hvb i))]
    simp only [eq_comm]
  by_contra hlt
  push Not at hlt
  let T : V →ₗ[ℝ] (Fin h → ℝ) := (LinearMap.pi L).comp V.subtype
  have hT : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hlt
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hpos := hV x x.2 (by simpa using hx0)
  have hz : ∀ i, L i x = 0 := by
    intro i
    have := congrFun (LinearMap.mem_ker.1 hx) i
    simpa [T] using this
  rw [hf2, map_sum] at hpos
  refine absurd hpos (not_lt.2 (le_of_eq ?_))
  refine Finset.sum_eq_zero (fun i _ => ?_)
  split_ifs with h2
  · have h1 : a i = 1 := by have := ha i; have := hb i; omega
    rw [map_mul, hL i h1, hz, zero_mul]
  · simp

/-- A finite sum of at most `m` squares, written with exactly `m` squares. -/
lemma sum_pad {ι : Type} [Fintype ι] (P : Finset ι) {m : ℕ} (hP : P.card ≤ m)
    (Y : ι → MvPolynomial (Fin n) ℝ) (hY : ∀ i, (Y i).IsHomogeneous 1) :
    ∃ a : Fin m → MvPolynomial (Fin n) ℝ, (∀ i, (a i).IsHomogeneous 1) ∧
      ∑ i, a i ^ 2 = ∑ p ∈ P, Y p ^ 2 := by
  classical
  let e := P.equivFin
  refine ⟨fun i => if hi : i.val < P.card then Y (e.symm ⟨i, hi⟩) else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hY _
    · exact isHomogeneous_zero _ _ _
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hP
    rw [Fin.sum_univ_add]
    have h1 : ∑ p ∈ P, Y p ^ 2 = ∑ i : Fin P.card, Y (e.symm i) ^ 2 := by
      rw [← Finset.sum_coe_sort P, ← Equiv.sum_comp e.symm]
    rw [h1]
    simp

/-- Upper bound: a real quadratic form that is `≤ 0` on a space of codimension `≤ m` and `≥ 0`
on a space of codimension `≤ m` is a sum of `m` products of linear forms (Sylvester). -/
lemma quad_upper {f : MvPolynomial (Fin n) ℝ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (hQ : ∀ x, eval x f = Q x) {m : ℕ} (A B : Submodule ℝ (Fin n → ℝ))
    (hA : ∀ x ∈ A, Q x ≤ 0) (hB : ∀ x ∈ B, 0 ≤ Q x)
    (hAd : n ≤ m + Module.finrank ℝ A) (hBd : n ≤ m + Module.finrank ℝ B) : IsRep f m := by
  classical
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_signType_weighted_sum_squared
  have hpos := QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩
  have hneg := QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos hA
  have h2 := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := B)
    (fun x hx => by simpa using hB x hx)
  rw [_root_.sigPos_neg] at h2
  rw [Module.finrank_fin_fun] at h1 h2
  let ι := Fin (Module.finrank ℝ (Fin n → ℝ))
  let P : Finset ι := Finset.univ.filter (fun i => (0 : ℝ) < w i)
  let N : Finset ι := Finset.univ.filter (fun i => (w i : ℝ) < 0)
  have hP : P.card ≤ m := by
    have : P.card = sigPos Q := by
      rw [hpos, Set.ncard_eq_toFinset_card']
      simp [P, ι]
    omega
  have hN : N.card ≤ m := by
    have : N.card = sigNeg Q := by
      rw [hneg, Set.ncard_eq_toFinset_card']
      simp [N, ι]
    omega
  -- the coordinates of the diagonalisation as linear forms
  let Y : ι → MvPolynomial (Fin n) ℝ :=
    fun i => ∑ j, C (e (Pi.single j 1) i) * X j
  have hY : ∀ i, (Y i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X _ _)
  have hYe : ∀ i x, eval x (Y i) = e x i := by
    intro i x
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    have : e (∑ j, x j • (Pi.single j 1 : Fin n → ℝ)) =
        ∑ j, x j • e (Pi.single j 1 : Fin n → ℝ) := by
      change e.toLinearEquiv _ = _
      rw [map_sum]
      simp only [map_smul]
      rfl
    rw [this]
    simp [Y, Finset.sum_apply, mul_comm]
  obtain ⟨a, ha, haP⟩ := sum_pad P hP Y hY
  obtain ⟨b, hb, hbN⟩ := sum_pad N hN Y hY
  refine ⟨fun i => a i - b i, fun i => a i + b i, fun i => ⟨1, le_rfl, (ha i).sub (hb i)⟩,
    fun i => ⟨1, le_rfl, (ha i).add (hb i)⟩, ?_⟩
  have h3 : ∑ i, (a i - b i) * (a i + b i) = ∑ p ∈ P, Y p ^ 2 - ∑ p ∈ N, Y p ^ 2 := by
    rw [← haP, ← hbN, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h3]
  apply MvPolynomial.funext
  intro x
  rw [hQ, ← e.map_app x, QuadraticMap.weightedSumSquares_apply]
  simp only [map_sub, map_sum, P, N, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [apply_ite (eval x), map_zero, map_pow, hYe]
  have h01 : ¬ ((1 : ℝ) < 0) := by norm_num
  rcases h : w i <;> simp [h01] <;> ring

end quad

/-- On a closed cone where `ρ` is positive, `η D < ρ` for some `η > 0` (compactness of the unit
sphere). -/
lemma exists_eta {n : ℕ} (Z : Set (Fin n → ℝ)) (hZ : IsClosed Z)
    (hcone : ∀ (c : ℝ) x, x ∈ Z → c • x ∈ Z) (ρ D : QuadraticForm ℝ (Fin n → ℝ))
    (hρc : Continuous ρ) (hDc : Continuous D) (hρ : ∀ x ∈ Z, x ≠ 0 → 0 < ρ x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Z, x ≠ 0 → η * D x < ρ x := by
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1 ∩ Z) :=
    (isCompact_sphere _ _).inter_right hZ
  have hne : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1 ∩ Z, x ≠ 0 := by
    rintro x ⟨hx, -⟩ rfl
    simp at hx
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun x => D x / ρ x)
    (hDc.continuousOn.div hρc.continuousOn (fun x hx => (hρ x hx.2 (hne x hx)).ne'))
  refine ⟨1 / (|B| + 1), by positivity, ?_⟩
  intro x hx hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set y := ‖x‖⁻¹ • x with hy
  have hyK : y ∈ Metric.sphere (0 : Fin n → ℝ) 1 ∩ Z := by
    refine ⟨?_, hcone _ _ hx⟩
    rw [mem_sphere_zero_iff_norm, hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
  have hxy : x = ‖x‖ • y := by rw [hy, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hρy := hρ y hyK.2 (hne y hyK)
  have h1 : D y ≤ |B| * ρ y := by
    have := (le_abs_self _).trans ((hB y hyK).trans (le_abs_self B))
    rwa [div_le_iff₀ hρy] at this
  have h2 : 1 / (|B| + 1) * D y < ρ y := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  clear_value y
  rw [hxy, QuadraticMap.map_smul, QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  have : 0 < ‖x‖ * ‖x‖ := by positivity
  calc 1 / (|B| + 1) * (‖x‖ * ‖x‖ * D y) = ‖x‖ * ‖x‖ * (1 / (|B| + 1) * D y) := by ring
    _ < ‖x‖ * ‖x‖ * ρ y := mul_lt_mul_of_pos_left h2 this

/-- The coefficients `(-1)^j binom(N, j) j^k` of the linear form `ρ_k`. -/
noncomputable def rc (N k : ℕ) (j : Fin (N + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * (N.choose j : ℝ) * (j : ℝ) ^ k

/-- The linear form `ρ_k`. -/
noncomputable def rl (N k : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, rc N k j • LinearMap.proj j

lemma rl_apply (N k : ℕ) (x : Fin (N + 1) → ℝ) : rl N k x = ∑ j, rc N k j * x j := by
  simp [rl]

/-- `ρ_k` vanishes on constant vectors for `k < N`. -/
lemma rl_const (N k : ℕ) (hk : k < N) (c : ℝ) : rl N k (fun _ => c) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hk) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h2 : ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ k = 0 := by
    have h3 : ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ k =
        (-1) ^ N * ∑ j ∈ Finset.range (N + 1),
          ((-1 : ℤ) ^ (N - j) * (N.choose j : ℤ)) • ((0 : ℝ) + j • (1 : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ N := by rw [Finset.mem_range] at hj; omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj'
      have h4 : (-1 : ℝ) ^ (j + t) * (-1) ^ t = (-1) ^ j := by
        rw [pow_add, mul_assoc, ← mul_pow]; simp
      rw [zsmul_eq_mul]
      push_cast
      rw [Nat.add_sub_cancel_left, zero_add, nsmul_eq_mul, mul_one, ← h4]
      ring
    rw [h3, h]
    simp
  rw [rl_apply, ← Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j * (N.choose j : ℝ) * (j : ℝ) ^ k)] at *
  simp only [rc]
  rw [h2, zero_mul]

/-- Vandermonde: if `x` vanishes outside `m` coordinates and `ρ_k(x) = 0` for all `k < m`, then
`x = 0`. -/
lemma rl_inj (N m : ℕ) (S : Finset (Fin (N + 1))) (hS : S.card + m = N + 1)
    (x : Fin (N + 1) → ℝ) (hx : ∀ i ∈ S, x i = 0) (hr : ∀ k < m, rl N k x = 0) : x = 0 := by
  classical
  have hT : (Sᶜ : Finset (Fin (N + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  let e : Fin m ≃ (Sᶜ : Finset (Fin (N + 1))) := (Finset.equivFinOfCardEq hT).symm
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (R := ℝ)
    (f := fun i : Fin m => (((e i : Fin (N + 1)) : ℕ) : ℝ))
    (v := fun i : Fin m => (-1) ^ ((e i : Fin (N + 1)) : ℕ) *
      (N.choose ((e i : Fin (N + 1)) : ℕ) : ℝ) * x (e i))
    (by
      intro i i' h
      have : ((e i : Fin (N + 1)) : ℕ) = ((e i' : Fin (N + 1)) : ℕ) := Nat.cast_injective (R := ℝ) h
      exact e.injective (Subtype.ext (Fin.ext this)))
    (by
      intro k
      have h1 := hr k k.2
      rw [rl_apply, ← Finset.sum_add_sum_compl S, Finset.sum_eq_zero
        (fun i hi => by rw [hx i hi, mul_zero]), zero_add, ← Finset.sum_coe_sort,
        ← Equiv.sum_comp e] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [rc]
      ring)
  funext j
  by_cases hj : j ∈ S
  · exact hx j hj
  · have hj' : j ∈ Sᶜ := Finset.mem_compl.2 hj
    have h1 := congrFun h (e.symm ⟨j, hj'⟩)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · have : N.choose (j : ℕ) ≠ 0 := (Nat.choose_pos (by omega)).ne'
      exact absurd h1 (by exact_mod_cast this)
    · exact h1

/-- Setting the coordinates in `S` to zero. -/
noncomputable def zer {n : ℕ} (S : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi (fun i => if i ∈ S then 0 else LinearMap.proj i)

lemma zer_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    zer S x i = if i ∈ S then 0 else x i := by
  simp only [zer, LinearMap.pi_apply]
  split_ifs <;> simp

lemma zer_of_zero {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (hx : ∀ i ∈ S, x i = 0) :
    zer S x = x := by
  funext i
  rw [zer_apply]
  split_ifs with h
  · exact (hx i h).symm
  · rfl

lemma eval_restrict {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    eval x (restrict S f) = eval (zer S x) f := by
  have h : ((eval x).comp (bind₁ (fun i => if i ∈ S then 0 else X i) :
      MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ).toRingHom) = eval (zer S x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_X_right,
        eval_X, zer_apply]
      split_ifs <;> simp
  exact congrArg (fun g : MvPolynomial (Fin n) ℝ →+* ℝ => g f) h

/-- `c` linear equations cut out a space of codimension at most `c`. -/
lemma ker_dim {n : ℕ} {ι : Type} [Fintype ι] (T : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    n ≤ Fintype.card ι + Module.finrank ℝ T.ker := by
  have h1 := T.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le T.range
  rw [Module.finrank_fin_fun] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

lemma sq_hom {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 1) :
    (p ^ 2).IsHomogeneous 2 := by
  have := hp.pow 2
  rwa [one_mul] at this

/-- The quadratic form `∑_{k < m} ρ_k² - η (∑_i (x_i - x_0)² - x_0²)` as a polynomial. -/
lemma exists_form (N m : ℕ) (η : ℝ) :
    ∃ f : MvPolynomial (Fin (N + 1)) ℝ, f.IsHomogeneous 2 ∧ ∀ x, eval x f =
      ∑ k : Fin m, rl N k x ^ 2 - η * ∑ i, (x i - x 0) ^ 2 + η * x 0 ^ 2 := by
  let r : ℕ → MvPolynomial (Fin (N + 1)) ℝ := fun k => ∑ j, C (rc N k j) * X j
  refine ⟨∑ k : Fin m, r k ^ 2 - C η * ∑ i, (X i - X 0) ^ 2 + C η * X 0 ^ 2, ?_, ?_⟩
  · have hr : ∀ k, (r k).IsHomogeneous 1 := fun k =>
      IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X _ _)
    clear_value r
    have hx : ∀ i : Fin (N + 1), (X i - X 0 : MvPolynomial (Fin (N + 1)) ℝ).IsHomogeneous 1 :=
      fun i => (isHomogeneous_X ℝ i).sub (isHomogeneous_X ℝ 0)
    exact ((IsHomogeneous.sum _ _ _ (fun (k : Fin m) _ => sq_hom (hr k))).sub
      ((IsHomogeneous.sum _ _ _ (fun i _ => sq_hom (hx i))).C_mul η)).add
        ((sq_hom (isHomogeneous_X ℝ 0)).C_mul η)
  · intro x
    have hr : ∀ k, eval x (r k) = rl N k x := fun k => by simp [r, rl_apply]
    clear_value r
    simp only [map_add, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X, hr]

/-- The quadratic examples: for `n = N + 1 = s + m` with `1 ≤ s ≤ m` there is a real quadratic
form of rank `m + 1` which has rank exactly `m` after setting any one variable to zero, and still
rank exactly `m` after setting any `s` variables to zero. -/
lemma quad_example (N m s : ℕ) (hs : s + m = N + 1) (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    ∃ f : MvPolynomial (Fin (N + 1)) ℝ, f.IsHomogeneous 2 ∧ schmidtRank f = m + 1 ∧
      (∀ j, schmidtRank (restrict {j} f) = m) ∧
      ∀ S : Finset (Fin (N + 1)), S.card = s → schmidtRank (restrict S f) = m := by
  classical
  let p : Fin (N + 1) → (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let ρ : QuadraticForm ℝ (Fin (N + 1) → ℝ) :=
    ∑ k : Fin m, QuadraticMap.linMulLin (rl N k) (rl N k)
  let D : QuadraticForm ℝ (Fin (N + 1) → ℝ) :=
    ∑ i, QuadraticMap.linMulLin (p i - p 0) (p i - p 0)
  have hρ : ∀ x, ρ x = ∑ k : Fin m, rl N k x ^ 2 := by
    intro x
    simp [ρ, sq]
  have hD : ∀ x, D x = ∑ i, (x i - x 0) ^ 2 := by
    intro x
    simp [D, p, sq]
  -- the vectors with at least `s` zero coordinates
  let Z : Set (Fin (N + 1) → ℝ) :=
    ⋃ S ∈ (Finset.univ.filter (fun S : Finset (Fin (N + 1)) => S.card = s)),
      {x | ∀ i ∈ S, x i = 0}
  have hZ : ∀ x, x ∈ Z ↔ ∃ S : Finset (Fin (N + 1)), S.card = s ∧ ∀ i ∈ S, x i = 0 := by
    intro x; simp [Z]
  have hZc : IsClosed Z := by
    apply isClosed_biUnion_finset
    intro S _
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply i) continuous_const))
  obtain ⟨η, hη, hηZ⟩ := exists_eta Z hZc
    (by
      intro c x hx
      rw [hZ] at hx ⊢
      obtain ⟨S, hS, hx⟩ := hx
      exact ⟨S, hS, fun i hi => by simp [hx i hi]⟩) ρ D
    (by
      have : (ρ : (Fin (N + 1) → ℝ) → ℝ) = fun x => ∑ k : Fin m, rl N k x ^ 2 := funext hρ
      rw [this]
      exact continuous_finsetSum _ (fun k _ => ((rl N k).continuous_of_finiteDimensional).pow 2))
    (by
      have : (D : (Fin (N + 1) → ℝ) → ℝ) = fun x => ∑ i, (x i - x 0) ^ 2 := funext hD
      rw [this]
      fun_prop)
    (by
      intro x hx hx0
      rw [hZ] at hx
      obtain ⟨S, hS, hx⟩ := hx
      rw [hρ]
      refine lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => sq_nonneg _)) (fun h => hx0 ?_)
      refine rl_inj N m S (by omega) x hx (fun k hk => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun (k : Fin m) _ => sq_nonneg (rl N k x))).1
        h.symm ⟨k, hk⟩ (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this)
  let Q : QuadraticForm ℝ (Fin (N + 1) → ℝ) :=
    ρ - η • D + η • QuadraticMap.linMulLin (p 0) (p 0)
  have hQ : ∀ x, Q x = ρ x - η * D x + η * x 0 ^ 2 := by
    intro x; simp [Q, p, sq]
  obtain ⟨f, hfh, hfe'⟩ := exists_form N m η
  have hfe : ∀ x, eval x f = Q x := by
    intro x
    rw [hQ, hρ, hD, hfe']
  -- positivity on `Z`
  have hQZ : ∀ x, x ∈ Z → x ≠ 0 → 0 < Q x := by
    intro x hx hx0
    have := hηZ x hx hx0
    rw [hQ]
    nlinarith [sq_nonneg (x 0), mul_nonneg hη.le (sq_nonneg (x 0))]
  let V : Finset (Fin (N + 1)) → Submodule ℝ (Fin (N + 1) → ℝ) := fun S =>
    (LinearMap.pi (fun i : S => p i)).ker
  have hV : ∀ S x, x ∈ V S ↔ ∀ i ∈ S, x i = 0 := by
    intro S x
    simp [V, p, LinearMap.mem_ker, funext_iff]
  have hVd : ∀ S, S.card = s → m ≤ Module.finrank ℝ (V S) := by
    intro S hS
    have := ker_dim (LinearMap.pi (fun i : S => p i))
    rw [Fintype.card_coe, hS] at this
    change _ ≤ s + Module.finrank ℝ (V S) at this
    omega
  -- lower bound with `s` variables set to zero
  have low : ∀ S, S.card = s → ∀ h, IsRep (restrict S f) h → m ≤ h := by
    intro S hS h hh
    refine (hVd S hS).trans (quad_lower (restrict_hom S hfh) (V S) ?_ hh)
    intro x hx hx0
    rw [hV] at hx
    rw [eval_restrict, zer_of_zero S x hx, hfe]
    exact hQZ x ((hZ x).2 ⟨S, hS, hx⟩) hx0
  -- upper bound with one variable set to zero
  have up : ∀ j, IsRep (restrict {j} f) m := by
    intro j
    obtain ⟨S, hjS, -, hS⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ ({j} : Finset (Fin (N + 1)))) (n := s) (by simpa using hs1)
      (by simp; omega)
    have hjS' : j ∈ S := hjS (Finset.mem_singleton_self j)
    refine quad_upper (Q.comp (zer {j})) (fun x => by rw [eval_restrict, hfe]; rfl)
      (((LinearMap.pi (fun k : Fin m => rl N k)).comp (zer {j})).ker) (V S) ?_ ?_ ?_ ?_
    · intro x hx
      rw [QuadraticMap.comp_apply]
      set y := zer {j} x with hy
      have hyj : y j = 0 := by rw [hy, zer_apply]; simp
      have hry : ∀ k : Fin m, rl N k y = 0 := by
        intro k
        have := congrFun (LinearMap.mem_ker.1 hx) k
        simpa using this
      have h1 : ρ y = 0 := by
        rw [hρ]
        exact Finset.sum_eq_zero (fun k _ => by rw [hry k]; norm_num)
      have h2 : y 0 ^ 2 ≤ D y := by
        rw [hD]
        calc y 0 ^ 2 = (y j - y 0) ^ 2 := by rw [hyj]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun i => (y i - y 0) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      rw [hQ, h1]
      nlinarith
    · intro x hx
      rw [hV] at hx
      rw [QuadraticMap.comp_apply, zer_of_zero {j} x (by
        intro i hi
        rw [Finset.mem_singleton] at hi
        exact hx i (hi ▸ hjS'))]
      by_cases hx0 : x = 0
      · rw [hx0, QuadraticMap.map_zero]
      · exact (hQZ x ((hZ x).2 ⟨S, hS, hx⟩) hx0).le
    · simpa using ker_dim ((LinearMap.pi (fun k : Fin m => rl N k)).comp (zer {j}))
    · have := hVd S hS
      omega
  -- lower bound for `f`
  have lowf : ∀ h, IsRep f h → m + 1 ≤ h := by
    intro h hh
    obtain ⟨S, h0S, -, hS⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ ({0} : Finset (Fin (N + 1)))) (n := s) (by simpa using hs1)
      (by simp; omega)
    have h0S' : (0 : Fin (N + 1)) ∈ S := h0S (Finset.mem_singleton_self 0)
    let T : (Fin (N + 1) → ℝ) →ₗ[ℝ] ((S.erase 0 : Finset (Fin (N + 1))) → ℝ) :=
      LinearMap.pi (fun i => p i - p 0)
    have hT := ker_dim T
    rw [Fintype.card_coe, Finset.card_erase_of_mem h0S', hS] at hT
    have hd : m + 1 ≤ Module.finrank ℝ T.ker := by omega
    refine hd.trans (quad_lower hfh T.ker ?_ hh)
    intro x hx hx0
    rw [hfe, hQ]
    have hxS : ∀ i ∈ S, x i = x 0 := by
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0]
      · have := congrFun (LinearMap.mem_ker.1 hx) ⟨i, Finset.mem_erase.2 ⟨hi0, hi⟩⟩
        simp only [T, p, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply,
          Pi.zero_apply] at this
        linarith
    let c : Fin (N + 1) → ℝ := fun _ => x 0
    have hρv : ρ x = ρ (x - c) := by
      rw [hρ, hρ]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_sub, rl_const N k (by have := k.2; omega), sub_zero]
    have hDv : D x = D (x - c) := by
      rw [hD, hD]
      exact Finset.sum_congr rfl (fun i _ => by simp [c])
    rw [hρv, hDv]
    by_cases hv : x - c = 0
    · have hx00 : x 0 ≠ 0 := by
        intro h0
        apply hx0
        rw [sub_eq_zero] at hv
        rw [hv]
        funext i
        exact h0
      rw [hv, QuadraticMap.map_zero, QuadraticMap.map_zero]
      have : 0 < η * x 0 ^ 2 := by positivity
      linarith
    · have := hηZ (x - c) ((hZ _).2 ⟨S, hS, fun i hi => by simp [c, hxS i hi]⟩) hv
      have : 0 ≤ η * x 0 ^ 2 := by positivity
      linarith
  have upf : IsRep f (m + 1) := rep_succ 0 hfh le_rfl (by
    rw [← restrict_single]
    exact up 0)
  have upS : ∀ S : Finset (Fin (N + 1)), S.card = s → IsRep (restrict S f) m := by
    intro S hS
    obtain ⟨j, hj⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
    rw [← restrict_restrict_single hj f]
    exact rep_restrict S (up j)
  have hrS : ∀ S : Finset (Fin (N + 1)), S.card = s → schmidtRank (restrict S f) = m :=
    fun S hS => le_antisymm (Nat.sInf_le (upS S hS)) (le_csInf ⟨m, upS S hS⟩ (low S hS))
  have hrf : schmidtRank f = m + 1 :=
    le_antisymm (Nat.sInf_le upf) (le_csInf ⟨m + 1, upf⟩ lowf)
  refine ⟨f, hfh, hrf, fun j => le_antisymm (Nat.sInf_le (up j)) (le_csInf ⟨m, up j⟩ ?_), hrS⟩
  intro h hh
  have := lowf (h + 1) (rep_succ j hfh le_rfl (by rw [← restrict_single]; exact hh))
  omega

/-- Part (3): the quadratic examples over the reals. -/
lemma part3 : ∀ M : ℕ, 0 < M → ∀ X : ℝ, ∀ M' : ℝ, 0 < M' →
      ∃ (n : ℕ) (f : MvPolynomial (Fin n) ℝ) (C : ℕ),
        f.IsHomogeneous 2 ∧
        (∀ j : Fin n, schmidtRank (restrict {j} f) = schmidtRank f - 1) ∧
        0 < C ∧ X * C < schmidtRank f ∧ M * C ≤ n ∧
        ∀ S : Finset (Fin n), S.card = M * C →
          (schmidtRank f : ℝ) - M' * C < schmidtRank (restrict S f) := by
  intro M hM X M' hM'
  set C : ℕ := ⌈1 / M'⌉₊ + 1 with hC
  have hCpos : 0 < C := by omega
  have hsC : 1 ≤ M * C := Nat.mul_pos hM hCpos
  set m : ℕ := M * C + ⌈X * C⌉₊ with hm
  have hMC : 1 < M' * C := by
    have h1 : 1 / M' < C := by
      rw [hC]; push_cast
      linarith [Nat.le_ceil (1 / M')]
    rw [div_lt_iff₀ hM'] at h1
    linarith
  obtain ⟨f, hf, hrf, hrj, hrS⟩ := quad_example (M * C + m - 1) m (M * C) (by omega) hsC (by omega)
  refine ⟨M * C + m - 1 + 1, f, C, hf, ?_, hCpos, ?_, by omega, ?_⟩
  · intro j
    rw [hrj, hrf]
    rfl
  · rw [hrf]
    have := Nat.le_ceil (X * C)
    have h2 : (0 : ℝ) ≤ ((M * C : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hm]
    push_cast at h2 ⊢
    linarith
  · intro S hS
    rw [hrS S hS, hrf]
    push_cast
    linarith

end OMA_mo_208081__c2_aux

open OMA_mo_208081__c2_aux in
theorem OMA.solution : type_of% @OMA.S_mo_208081_c2.main := ⟨part1, part2, part3⟩
