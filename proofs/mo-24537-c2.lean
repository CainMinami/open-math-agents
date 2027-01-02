import OMAStatements.S_mo_24537_c2

open OMA.S_mo_24537_c2 MvPolynomial Matrix

noncomputable section

variable {m r : ℕ}

/- 在八维整数格中给出两倍简单根。取前 6、7、8 列分别给出相应的 Gram 矩阵。 -/
private def roots8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1, 2,-2, 0, 0, 0, 0, 0;
     -1, 2, 2,-2, 0, 0, 0, 0;
     -1, 0, 0, 2,-2, 0, 0, 0;
     -1, 0, 0, 0, 2,-2, 0, 0;
     -1, 0, 0, 0, 0, 2,-2, 0;
     -1, 0, 0, 0, 0, 0, 2,-2;
     -1, 0, 0, 0, 0, 0, 0, 2;
      1, 0, 0, 0, 0, 0, 0, 0]

private def basisE (h : r ≤ 8) : Matrix (Fin 8) (Fin r) ℤ :=
  roots8.submatrix id (Fin.castLE h)

set_option maxHeartbeats 1000000 in
private theorem gram8 : roots8ᵀ * roots8 = (4 : ℤ) • CartanMatrix.E₈ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
  revert i j
  decide

private theorem gram (h : r ≤ 8) (A : Cartan r)
    (ha : ∀ i j, A i j = CartanMatrix.E₈ (Fin.castLE h i) (Fin.castLE h j)) :
    (basisE h)ᵀ * basisE h = (4 : ℤ) • A := by
  ext i j
  rw [Matrix.smul_apply, ha]
  exact congrFun (congrFun gram8 (Fin.castLE h i)) (Fin.castLE h j)

private abbrev Shell (A : Cartan r) := {x : Fin r → ℤ // x ⬝ᵥ A *ᵥ x = 2}

private theorem finite_shell (A : Cartan r) (hd : A.det ≠ 0)
    (B : Matrix (Fin 8) (Fin r) ℤ) (hb : Bᵀ * B = (4 : ℤ) • A) :
    Finite (Shell A) := by
  have hinj : Function.Injective B.mulVec := by
    intro x y h
    have he := congrArg (fun z => Bᵀ *ᵥ z) h
    rw [mulVec_mulVec, mulVec_mulVec, hb, smul_mulVec, smul_mulVec] at he
    apply mulVec_injective_of_det_ne_zero hd
    ext i
    have hi := congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    omega
  have bound (x : Shell A) (i : Fin 8) : (B *ᵥ x.val) i ∈ Set.Icc (-3 : ℤ) 3 := by
    have hs : (B *ᵥ x.val) ⬝ᵥ (B *ᵥ x.val) = 8 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hb, smul_mulVec,
        smul_dotProduct, dotProduct_comm, x.property]
      decide
    have hi : (B *ᵥ x.val) i * (B *ᵥ x.val) i ≤ 8 :=
      (Finset.single_le_sum (f := fun j => (B *ᵥ x.val) j * (B *ᵥ x.val) j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq hs
    rw [Set.mem_Icc]
    constructor <;> nlinarith
  refine Finite.of_injective
    (fun (x : Shell A) (i : Fin 8) => (⟨_, bound x i⟩ : Set.Icc (-3 : ℤ) 3)) ?_
  intro x y h
  exact Subtype.ext (hinj (funext fun i => congrArg Subtype.val (congrFun h i)))

private def lin (c : Fin m) (x : Fin r → ℤ) : R m r :=
  ∑ j, C (x j : ℂ) * X (c, j)

private theorem lin_single (c : Fin m) (i : Fin r) (a : ℤ) :
    lin c (Pi.single i a) = C (a : ℂ) * X (c, i) := by
  simp [lin, Pi.single_apply, apply_ite, ite_mul]

private theorem lin_sub (c : Fin m) (x y : Fin r → ℤ) :
    lin c (x - y) = lin c x - lin c y := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]

private theorem reflect_lin (A : Cartan r) (i : Fin r) (c : Fin m) (x : Fin r → ℤ) :
    reflection m A i (lin c x) = lin c (x - Pi.single i ((A *ᵥ x) i)) := by
  rw [lin_sub, lin_single]
  simp only [lin, reflection, map_sum, map_mul, aeval_C, aeval_X, mul_sub,
    Finset.sum_sub_distrib, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  simp only [MvPolynomial.algebraMap_eq, mul_assoc, mul_left_comm]

private theorem shell_refl (A : Cartan r) (hs : A.IsSymm) (ha : ∀ i, A i i = 2)
    (i : Fin r) (x : Shell A) :
    let y := x.val - Pi.single i ((A *ᵥ x.val) i)
    y ⬝ᵥ A *ᵥ y = 2 := by
  have h (z : Fin r → ℤ) : x.val ⬝ᵥ A *ᵥ z = (A *ᵥ x.val) ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq]
  dsimp only
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, x.property, h,
    dotProduct_single, single_dotProduct, Pi.sub_apply]
  simp only [mulVec, dotProduct_single, ha]
  ring

private theorem finite_weyl (m : ℕ) (A : Cartan r) (hs : A.IsSymm)
    (ha : ∀ i, A i i = 2) (hf : Finite (Shell A)) : Finite (weyl m A) := by
  have hx (w : weyl m A) (j : Index m r) :
      ∃ x : Shell A, w.val (X j) = lin j.1 x.val := by
    obtain ⟨w, hw⟩ := w
    change ∃ x : Shell A, w (X j) = lin j.1 x.val
    induction hw using Submonoid.closure_induction_left with
    | one =>
      have he : Pi.single j.2 (1 : ℤ) ⬝ᵥ A *ᵥ Pi.single j.2 1 = 2 := by
        rw [single_dotProduct, mulVec_single_one, one_mul]
        exact ha _
      refine ⟨⟨_, he⟩, ?_⟩
      simp [lin_single]
    | mul_left g hg u hu ih =>
      obtain ⟨i, rfl⟩ := hg
      obtain ⟨x, h⟩ := ih
      exact ⟨⟨_, shell_refl A hs ha i x⟩, by rw [AlgHom.mul_apply, h, reflect_lin]⟩
  choose f hf' using hx
  refine Finite.of_injective f ?_
  intro w v he
  apply Subtype.ext
  apply MvPolynomial.algHom_ext
  intro j
  rw [hf', hf', he]

private theorem refl_sq (m : ℕ) (A : Cartan r) (ha : ∀ i, A i i = 2) (i : Fin r) :
    reflection m A i * reflection m A i = 1 := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [AlgHom.mul_apply, reflection, ha]
  ring

private theorem fixed_all (A : Cartan r) (p : R m r) (h : ∀ i, reflection m A i p = p)
    (w : weyl m A) : w.val p = p := by
  obtain ⟨w, hw⟩ := w
  change w p = p
  induction hw using Submonoid.closure_induction_left with
  | one => rfl
  | mul_left g hg u hu ih =>
    obtain ⟨i, rfl⟩ := hg
    rw [AlgHom.mul_apply, ih, h]

private theorem orbit_fixed (A : Cartan r) [Fintype (weyl m A)] (ha : ∀ i, A i i = 2)
    (d : Index m r →₀ ℕ) (i : Fin r) :
    reflection m A i (orbitSum m A d) = orbitSum m A d := by
  let s : weyl m A := ⟨reflection m A i, Submonoid.subset_closure (Set.mem_range_self i)⟩
  have hs : s * s = 1 := Subtype.ext (refl_sq m A ha i)
  have hinv : Function.Involutive (fun w : weyl m A => s * w) := by
    intro w
    dsimp only
    rw [← mul_assoc, hs, one_mul]
  unfold orbitSum
  rw [map_sum]
  exact Equiv.sum_comp (hinv.toPerm _) (fun w : weyl m A => w.val (monomial d 1))

private theorem orbit_hom (A : Cartan r) [Fintype (weyl m A)] (d : Index m r →₀ ℕ) :
    (orbitSum m A d).IsHomogeneous d.degree := by
  apply IsHomogeneous.sum
  rintro ⟨w, hw⟩ hw'
  clear hw'
  change (w (monomial d 1)).IsHomogeneous d.degree
  induction hw using Submonoid.closure_induction_left with
  | one => exact isHomogeneous_monomial 1 rfl
  | mul_left g hg u hu ih =>
    obtain ⟨i, rfl⟩ := hg
    rw [AlgHom.mul_apply, reflection]
    simpa only [one_mul] using ih.aeval
      (fun j : Index m r => X j - C (A i j.2 : ℂ) * X (j.1, i))
      (fun j => (isHomogeneous_X ℂ j).sub (isHomogeneous_C_mul_X _ _))

/- 对互异群元素的赋值求和。把第一个位置拆出，扣除它与每个其余位置的碰撞。 -/
section OrbitBound

open scoped Classical

variable (A : Cartan r) [Fintype (weyl m A)] {n : ℕ}

private abbrev Block (m r : ℕ) := Index m r →₀ ℕ

private def injectiveSum (f : Fin n → Block m r) : R m r :=
  ∑ e : Fin n ↪ weyl m A, ∏ i, (e i).val (monomial (f i) 1)

private def mergeAt (f : Fin (n + 1) → Block m r) (j i : Fin n) : Block m r :=
  (if j = i then f 0 else 0) + f i.succ

private theorem merge_sum (f : Fin (n + 1) → Block m r) (j : Fin n) :
    ∑ i, mergeAt f j i = ∑ i, f i := by
  simp [mergeAt, Finset.sum_add_distrib, Fin.sum_univ_succ]

omit [Fintype (weyl m A)] in
private theorem merge_term (f : Fin (n + 1) → Block m r) (j : Fin n)
    (e : Fin n ↪ weyl m A) :
    (∏ i, (e i).val (monomial (mergeAt f j i) 1)) =
      (e j).val (monomial (f 0) 1) * ∏ i, (e i).val (monomial (f i.succ) 1) := by
  have hm (i : Fin n) : monomial (mergeAt f j i) (1 : ℂ) =
      (if j = i then monomial (f 0) 1 else 1) * monomial (f i.succ) 1 := by
    by_cases h : j = i <;> simp [mergeAt, h, monomial_mul]
  simp only [hm, map_mul, Finset.prod_mul_distrib, apply_ite, map_one,
    Finset.prod_ite_eq, Finset.mem_univ, if_true]

private theorem unused_sum {G : Type} [Fintype G] [DecidableEq G] (e : Fin n ↪ G) (b : G → R m r) :
    (∑ g : {g // g ∉ Set.range e}, b g.val) = (∑ g, b g) - ∑ i, b (e i) := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, ← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ Set.range e) b]
  congr 1
  let E : Fin n ≃ {g : G // g ∈ Set.range e} := Equiv.ofInjective e e.injective
  let inst : Fintype {g : G // g ∈ Set.range e} := Subtype.fintype (fun g => g ∈ Set.range e)
  exact Equiv.sum_comp E (fun g => b g.val)

private theorem injective_step (f : Fin (n + 1) → Block m r) :
    injectiveSum A f =
      orbitSum m A (f 0) * injectiveSum A (fun i : Fin n => f i.succ) -
        ∑ j : Fin n, injectiveSum A (mergeAt f j) := by
  let b (g : weyl m A) := g.val (monomial (f 0) 1)
  let t (e : Fin n ↪ weyl m A) := ∏ i, (e i).val (monomial (f i.succ) 1)
  have hd : injectiveSum A f =
      ∑ e : Fin n ↪ weyl m A, ∑ g : {g // g ∉ Set.range e}, b g.val * t e := by
    unfold injectiveSum
    rw [← Equiv.sum_comp (Equiv.embeddingFinSucc n (weyl m A)).symm, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro g _
    rw [Fin.prod_univ_succ]
    rfl
  have hu (e : Fin n ↪ weyl m A) :
      (∑ g : {g // g ∉ Set.range e}, b g.val * t e) =
        orbitSum m A (f 0) * t e - ∑ j, b (e j) * t e := by
    rw [← Finset.sum_mul, unused_sum e b, sub_mul, ← Finset.sum_mul]
    rfl
  rw [hd]
  simp_rw [hu]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [injectiveSum, merge_term, b, t]

private theorem injective_one (f : Fin 1 → Block m r) :
    injectiveSum A f = orbitSum m A (∑ i, f i) := by
  rw [injective_step]
  simp [injectiveSum]

private theorem split_blocks (d : Block m r) (k : ℕ) (hk : k ≤ d.degree) (hp : 0 < k) :
    ∃ f : Fin k → Block m r, (∑ i, f i) = d ∧ ∀ i, 0 < (f i).degree := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      exact ⟨fun _ => d, by simp, fun _ => hk⟩
    obtain ⟨x, hx, hx1⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
    obtain ⟨y, rfl⟩ := le_iff_exists_add.mp hx
    rw [map_add, hx1] at hk
    obtain ⟨f, hf, hf'⟩ := ih y (by omega) (by omega)
    refine ⟨Fin.cons x f, by simp [Fin.sum_univ_succ, hf], ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [hx1]
    | succ i => simpa using hf' i

/- n+1 个非空块的互异赋值和，模低次群和生成的代数，等于
   (-1)^n n! 倍的总单项式群和。 -/
private def factor : ℕ → ℂ
  | 0 => 1
  | k + 1 => -((k + 1 : ℕ) : ℂ) * factor k

private theorem factor_ne (k : ℕ) : factor k ≠ 0 := by
  induction k with
  | zero => simp [factor]
  | succ k ih =>
    rw [factor]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)) ih

private theorem diagonal (S : Subalgebra ℂ (R m r)) (f : Fin (n + 1) → Block m r)
    (hp : ∀ i, 0 < (f i).degree)
    (hl : ∀ d : Block m r, d.degree < (∑ i, f i).degree → orbitSum m A d ∈ S) :
    injectiveSum A f - factor n • orbitSum m A (∑ i, f i) ∈ S := by
  induction n with
  | zero => simp [injective_one, factor]
  | succ n ih =>
    let g : Fin (n + 1) → Block m r := fun i => f i.succ
    have hg : ∀ i, 0 < (g i).degree := fun i => hp i.succ
    have he : (∑ i, f i).degree = (f 0).degree + (∑ i, g i).degree := by
      rw [Fin.sum_univ_succ, map_add]
    have hgpos : 0 < (∑ i, g i).degree := by
      rw [map_sum]
      exact Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
    have ht : (∑ i, g i).degree < (∑ i, f i).degree := by
      rw [he]
      exact Nat.lt_add_of_pos_left (hp 0)
    have hm : orbitSum m A (f 0) * injectiveSum A g ∈ S := by
      apply S.mul_mem (hl _ (by rw [he]; omega))
      have hh := ih g hg (fun d hd => hl d (hd.trans ht))
      simpa only [sub_add_cancel] using S.add_mem hh (S.smul_mem (hl _ ht) (factor n))
    have hmerge (j : Fin (n + 1)) :
        injectiveSum A (mergeAt f j) - factor n • orbitSum m A (∑ i, f i) ∈ S := by
      rw [← merge_sum f j]
      apply ih
      · intro i
        rw [mergeAt, map_add]
        exact Nat.add_pos_right _ (hp i.succ)
      · rw [merge_sum]
        exact hl
    have hh := S.sum_mem (t := Finset.univ) (fun j _ => hmerge j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hh
    rw [injective_step, factor, mul_smul, neg_smul, Nat.cast_smul_eq_nsmul]
    convert S.sub_mem hm hh using 1
    dsimp only [g]
    abel

private def alg (S : Finset (R m r)) := Algebra.adjoin ℂ (S : Set (R m r))

private theorem orbit_mem (d : Block m r) : orbitSum m A d ∈ alg (candidates m A) := by
  generalize hdeg : d.degree = k
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    by_cases h0 : d.degree = 0
    · have hd := (Finsupp.degree_eq_zero_iff d).mp h0
      rw [hd, orbitSum]
      apply Subalgebra.sum_mem
      intro w _
      simp
    by_cases hk : d.degree ≤ Fintype.card (weyl m A)
    · by_cases hz : orbitSum m A d = 0
      · rw [hz]
        exact Subalgebra.zero_mem _
      apply Algebra.subset_adjoin (s := (candidates m A : Set (R m r)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
        ⟨by simpa using hk, Nat.pos_of_ne_zero h0⟩, rfl⟩, hz⟩
    let N := Fintype.card (weyl m A)
    obtain ⟨f, hf, hp⟩ := split_blocks d (N + 1) (Nat.lt_of_not_ge hk) (Nat.succ_pos _)
    have hh := diagonal A (alg (candidates m A)) f hp (by
      rw [hf]
      exact fun e he => ih _ (he.trans_eq hdeg) e rfl)
    have hz : injectiveSum A f = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have hc := Fintype.card_le_of_injective e e.injective
      rw [Fintype.card_fin] at hc
      exact (Nat.not_succ_le_self N hc).elim
    rw [hz, hf, zero_sub] at hh
    have hv := (alg (candidates m A)).smul_mem (neg_mem_iff.mp hh) (factor N)⁻¹
    rwa [inv_smul_smul₀ (factor_ne N)] at hv

private theorem sum_mem_alg (p : R m r) :
    (∑ w : weyl m A, w.val p) ∈ alg (candidates m A) := by
  induction p using MvPolynomial.induction_on' with
  | add x y hx hy =>
    simp only [map_add, Finset.sum_add_distrib]
    exact add_mem hx hy
  | monomial d c =>
    have he : (monomial d c : R m r) = c • monomial d 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [he]
    simp only [map_smul, ← Finset.smul_sum]
    exact (alg (candidates m A)).smul_mem (orbit_mem A d) c

private theorem candidate_data (p : R m r) (h : p ∈ candidates m A) :
    0 < p.totalDegree ∧ p.totalDegree ≤ Fintype.card (weyl m A) ∧
    p.IsHomogeneous p.totalDegree := by
  obtain ⟨h, hn⟩ := Finset.mem_filter.mp h
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hd
  have hh := orbit_hom A d
  rw [hh.totalDegree hn]
  exact ⟨hp, by simpa using hb, hh⟩

private theorem candidates_generate (ha : ∀ i, A i i = 2) (p : R m r) :
    (∀ i, reflection m A i p = p) ↔ p ∈ alg (candidates m A) := by
  constructor
  · intro h
    have hh := sum_mem_alg A p
    simp only [fixed_all A p h, Finset.sum_const, Finset.card_univ] at hh
    have hn : (Fintype.card (weyl m A) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hh
    simpa only [inv_smul_smul₀ hn] using
      (alg (candidates m A)).smul_mem hh (Fintype.card (weyl m A) : ℂ)⁻¹
  · intro h i
    apply Algebra.adjoin_induction (s := (candidates m A : Set (R m r)))
      (p := fun x _ => reflection m A i x = x) _ _ _ _ h
    · intro x hx
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact orbit_fixed A ha d i
    · exact (reflection m A i).commutes
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro x y _ _ hx hy
      rw [map_mul, hx, hy]

end OrbitBound

/- 检验冗余只需要有限维线性代数。投影到 p 的次数可排除所有其他次数的乘积。 -/
private def Positive (S : Finset (R m r)) : Prop :=
  ∀ p ∈ S, 0 < p.totalDegree ∧ p.IsHomogeneous p.totalDegree

private theorem span_le_alg (S : Finset (R m r)) (d : ℕ) :
    Submodule.span ℂ (products S d) ≤ (alg S).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro p ⟨e, _, rfl⟩
  change (∏ i : ↥S, i.val ^ (e i).val) ∈ alg S
  apply Subalgebra.prod_mem
  intro i _
  exact pow_mem (Algebra.subset_adjoin (s := (S : Set (R m r))) i.property) _

private theorem component_mem_span (S : Finset (R m r)) (hs : Positive S) (d : ℕ)
    (q : MvPolynomial ↥S ℂ) :
    homogeneousComponent d (aeval (fun i : ↥S => i.val) q) ∈ Submodule.span ℂ (products S d) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | monomial e c =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq]
    have hp : (∏ i : ↥S, i.val ^ e i).IsHomogeneous (∑ i : ↥S, i.val.totalDegree * e i) :=
      IsHomogeneous.prod _ _ _ (fun i _ => (hs i.val i.property).2.pow _)
    rw [homogeneousComponent_of_mem (h := hp.C_mul c)]
    split
    · rename_i he
      have hb (i : ↥S) : e i < d + 1 := by
        have h₁ : e i ≤ i.val.totalDegree * e i :=
          Nat.le_mul_of_pos_left _ (hs i.val i.property).1
        have h₂ := Finset.single_le_sum
          (f := fun j : ↥S => j.val.totalDegree * e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨e i, hb i⟩, he.symm, rfl⟩)
    · exact zero_mem _

private theorem in_span (S : Finset (R m r)) (hs : Positive S)
    (p : R m r) (hp : p.IsHomogeneous p.totalDegree) (h : p ∈ alg S) :
    p ∈ Submodule.span ℂ (products S p.totalDegree) := by
  rw [alg, Algebra.adjoin_eq_range] at h
  obtain ⟨q, hq⟩ := h
  change aeval (fun i : ↥S => i.val) (q : MvPolynomial ↥S ℂ) = p at hq
  have ht := component_mem_span S hs p.totalDegree q
  rw [hq, homogeneousComponent_eq_self hp] at ht
  exact ht

private theorem alg_mono {S T : Finset (R m r)} (h : S ⊆ T) : alg S ≤ alg T :=
  Algebra.adjoin_mono (show (S : Set (R m r)) ⊆ T from h)

open Classical in
private theorem alg_erase (S : Finset (R m r)) (p : R m r)
    (h : p ∈ Submodule.span ℂ (products (S.erase p) p.totalDegree)) :
    alg (S.erase p) = alg S := by
  apply le_antisymm (alg_mono (Finset.erase_subset _ _))
  apply Algebra.adjoin_le
  intro x hx
  by_cases he : x = p
  · subst x
    exact span_le_alg _ _ h
  exact Algebra.subset_adjoin (s := (↑(S.erase p) : Set (R m r))) (Finset.mem_erase.mpr ⟨he, hx⟩)

open Classical in
private theorem prune_spec (l : List (R m r)) (S : Finset (R m r)) (hS : Positive S) :
    prune l S ⊆ S ∧ alg (prune l S) = alg S ∧
      ∀ p ∈ prune l S, p ∈ l → p ∉ alg ((prune l S).erase p) := by
  induction l generalizing S with
  | nil => simp [prune]
  | cons x xs ih =>
    rw [prune]
    split
    · rename_i hx
      have hT : Positive (S.erase x) := fun p hp => hS p (Finset.mem_of_mem_erase hp)
      obtain ⟨hsub, he, hmin⟩ := ih _ hT
      refine ⟨hsub.trans (Finset.erase_subset _ _), he.trans (alg_erase S x hx), ?_⟩
      intro p hp hpl
      exact hmin p hp ((List.mem_cons.mp hpl).resolve_left (Finset.mem_erase.mp (hsub hp)).1)
    · rename_i hx
      obtain ⟨hsub, he, hmin⟩ := ih S hS
      refine ⟨hsub, he, ?_⟩
      intro p hp hpl
      rcases List.mem_cons.mp hpl with rfl | h
      · have ht : Positive (S.erase p) := fun y hy => hS y (Finset.mem_of_mem_erase hy)
        have hs : (prune xs S).erase p ⊆ S.erase p := by
          intro y hy
          obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hy
          exact Finset.mem_erase.mpr ⟨hn, hsub hm⟩
        exact fun hh => hx (in_span _ ht p (hS p (hsub hp)).2 (alg_mono hs hh))
      · exact hmin p hp h

private theorem formula_of_gram (m : ℕ) (A : Cartan r) (h : r ≤ 8)
    (ha : ∀ i j, A i j = CartanMatrix.E₈ (Fin.castLE h i) (Fin.castLE h j))
    (hs : A.IsSymm) (hdiag : ∀ i, A i i = 2) (hd : A.det ≠ 0) :
    generatorFormula m A := by
  refine ⟨finite_weyl m A hs hdiag (finite_shell A hd (basisE h) (gram h A ha)), ?_⟩
  intro inst order ho
  have hS : Positive (candidates m A) := by
    intro p hp
    obtain ⟨h₁, _, h₂⟩ := candidate_data A p hp
    exact ⟨h₁, h₂⟩
  obtain ⟨hsub, he, hmin⟩ := prune_spec order _ hS
  constructor
  · intro p
    change (∀ i, reflection m A i p = p) ↔ p ∈ alg (prune order (candidates m A))
    rw [he]
    exact candidates_generate A hdiag p
  · intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := candidate_data A p (hsub hp)
    have hm : p ∈ order := List.mem_toFinset.mp (ho.symm ▸ hsub hp)
    exact ⟨h₁, h₂, h₃, hmin p hp hm⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_24537_c2.main := by
  intro k
  exact ⟨formula_of_gram (k + 2) CartanMatrix.E₆ (by decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> rfl) CartanMatrix.E₆_isSymm
      CartanMatrix.E₆_diag (by rw [CartanMatrix.E₆_det]; decide),
    formula_of_gram (k + 2) CartanMatrix.E₇ (by decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> rfl) CartanMatrix.E₇_isSymm
      CartanMatrix.E₇_diag (by rw [CartanMatrix.E₇_det]; decide),
    formula_of_gram (k + 2) CartanMatrix.E₈ (by decide)
      (fun _ _ => rfl) CartanMatrix.E₈_isSymm
      CartanMatrix.E₈_diag (by rw [CartanMatrix.E₈_det]; decide)⟩
