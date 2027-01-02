import OMAStatements.S_mo_137144_c2

-- Problem: Twisted product structure on product of Eilenberg-MacLane spaces
-- Upstream: open-math-agents statements/mo-137144-c2.lean (declaration OMA.S_mo_137144_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)

open MvPolynomial
open scoped TensorProduct
namespace OMA.S_mo_137144_c2

theorem conv_apply (δ : Cop) (f g : D) (p : P) : conv δ f g p = pairing f g (δ p) := rfl

theorem pairing_tmul (f g : D) (a b : P) : pairing f g (a ⊗ₜ[F] b) = f a * g b := by
  simp [pairing]

theorem two_T (t : T) : t + t = 0 := by
  rw [← two_smul F t, show (2 : F) = 0 from rfl, zero_smul]

theorem two_P (t : P) : t + t = 0 := by
  rw [← two_smul F t, show (2 : F) = 0 from rfl, zero_smul]

theorem frob_T (a b : T) (k : ℕ) : (a + b) ^ (2^k) = a ^ (2^k) + b ^ (2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    have h := two_T (a ^ 2 ^ k * b ^ 2 ^ k)
    linear_combination h

theorem finUnit : finiteDegree unitD := by
  refine ⟨0, fun n hn p hp => ?_⟩
  have h0 : coeff 0 p = 0 := by
    by_contra h
    have := hp h
    simp at this
    omega
  show (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) p = 0
  rw [aeval_zero', constantCoeff_eq, h0]
  simp

/-- graded pieces of the tensor square -/
noncomputable def G (n : ℕ) : Submodule F T :=
  Submodule.span F {t | ∃ (i j : ℕ) (a b : P), i + j = n ∧ IsWeightedHomogeneous wt a i ∧
    IsWeightedHomogeneous wt b j ∧ t = a ⊗ₜ[F] b}

theorem G_tmul {i j n : ℕ} {a b : P} (h : i + j = n) (ha : IsWeightedHomogeneous wt a i)
    (hb : IsWeightedHomogeneous wt b j) : a ⊗ₜ[F] b ∈ G n :=
  Submodule.subset_span ⟨i, j, a, b, h, ha, hb, rfl⟩

theorem G_mul {m n : ℕ} {s t : T} (hs : s ∈ G m) (ht : t ∈ G n) : s * t ∈ G (m + n) := by
  induction hs using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨i, j, a, b, h, ha, hb, rfl⟩ := hx
    induction ht using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem y hy =>
      obtain ⟨i', j', a', b', h', ha', hb', rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact G_tmul (by omega) (ha.mul ha') (hb.mul hb')

theorem G_one : (1 : T) ∈ G 0 :=
  G_tmul (i := 0) (j := 0) rfl (isWeightedHomogeneous_one F wt) (isWeightedHomogeneous_one F wt)

theorem G_pow {m : ℕ} {s : T} (hs : s ∈ G m) (k : ℕ) : s ^ k ∈ G (k * m) := by
  induction k with
  | zero => simpa using G_one
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact G_mul ih hs

theorem hX (i : ℕ) : IsWeightedHomogeneous wt (X i : P) (wt i) := isWeightedHomogeneous_X F wt i

theorem hXp (k : ℕ) : IsWeightedHomogeneous wt ((X 0 : P) ^ k) k := by
  simpa [wt] using (hX 0).pow k

theorem G_prim (i : ℕ) : prim (X i) ∈ G (wt i) :=
  Submodule.add_mem _ (G_tmul (by simp) (hX i) (isWeightedHomogeneous_one F wt))
    (G_tmul (by simp) (isWeightedHomogeneous_one F wt) (hX i))

theorem G_twistedX (i : ℕ) : twistedX i ∈ G (wt i) := by
  match i with
  | 0 => exact G_prim 0
  | 1 => exact Submodule.add_mem _ (G_prim 1) (G_tmul (by simp [wt]) (hX 0) (hX 0))
  | n + 2 =>
    exact Submodule.add_mem _ (G_prim (n+2)) (Submodule.add_mem _
      (G_tmul (by simp [wt]) (hXp _) (hX 0)) (G_tmul (by simp [wt]; omega) (hX 0) (hXp _)))

/-- a linear condition on homogeneous polynomials may be checked on monomials -/
theorem hom_ind {n : ℕ} {p : P} (hp : IsWeightedHomogeneous wt p n) {M : Type*} [AddCommGroup M]
    [Module F M] (S : Submodule F M) (L : P →ₗ[F] M)
    (h : ∀ d : ℕ →₀ ℕ, Finsupp.weight wt d = n → L (monomial d 1) ∈ S) : L p ∈ S := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have : monomial d (coeff d p) = (coeff d p) • (monomial d (1 : F)) := by
    rw [smul_monomial]; simp
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (h d (hp (mem_support_iff.mp hd)))

theorem G_monomial (d : ℕ →₀ ℕ) : twisted (monomial d 1) ∈ G (Finsupp.weight wt d) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa using G_one
  | add f g hf hg =>
    rw [map_add, show monomial (f + g) (1 : F) = monomial f 1 * monomial g 1 by
      rw [monomial_mul, one_mul], map_mul]
    exact G_mul hf hg
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    refine G_pow ?_ k
    rw [twisted, aeval_X]
    exact G_twistedX i

theorem G_twisted {n : ℕ} {p : P} (hp : IsWeightedHomogeneous wt p n) : twisted p ∈ G n :=
  hom_ind hp (G n) twisted.toLinearMap (fun d hd => hd ▸ G_monomial d)

theorem pairing_G {f g : D} {n : ℕ} {t : T} (ht : t ∈ G n)
    (h : ∀ i j a b, i + j = n → IsWeightedHomogeneous wt a i → IsWeightedHomogeneous wt b j →
      f a * g b = 0) : pairing f g t = 0 := by
  induction ht using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem x hx =>
    obtain ⟨i, j, a, b, hij, ha, hb, rfl⟩ := hx
    rw [pairing_tmul]; exact h i j a b hij ha hb

theorem finConv (f g : D) (hf : finiteDegree f) (hg : finiteDegree g) :
    finiteDegree (conv twisted f g) := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, hc⟩ := hg
  refine ⟨b + c, fun n hn p hp => ?_⟩
  rw [conv_apply]
  refine pairing_G (G_twisted hp) fun i j x y hij hx hy => ?_
  by_cases hi : b < i
  · rw [hb i hi x hx, zero_mul]
  · rw [hc j (by omega) y hy, mul_zero]

theorem degConv (a b : ℕ) (f g : D) (hf : inDegree a f) (hg : inDegree b g) :
    inDegree (a + b) (conv twisted f g) := by
  intro n hn p hp
  rw [conv_apply]
  refine pairing_G (G_twisted hp) fun i j x y hij hx hy => ?_
  by_cases hi : i = a
  · rw [hg j (by omega) y hy, mul_zero]
  · rw [hf i hi x hx, zero_mul]

theorem twisted_comm (p : P) : Algebra.TensorProduct.comm F P P (twisted p) = twisted p := by
  have : ((Algebra.TensorProduct.comm F P P).toAlgHom.comp twisted) = twisted := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [twisted, twistedX, prim]; abel
    | 1 => simp [twisted, twistedX, prim]; abel
    | n + 2 => simp [twisted, twistedX, prim]; abel
  exact DFunLike.congr_fun this p

theorem pairing_swap (f g : D) (t : T) :
    pairing f g (Algebra.TensorProduct.comm F P P t) = pairing g f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b => rw [Algebra.TensorProduct.comm_tmul, pairing_tmul, pairing_tmul, mul_comm]

theorem convComm (f g : D) : conv twisted f g = conv twisted g f := by
  refine LinearMap.ext fun p => ?_
  rw [conv_apply, conv_apply, ← pairing_swap, twisted_comm]

theorem coassoc (p : P) :
    Algebra.TensorProduct.assoc F F F P P P
      (Algebra.TensorProduct.map twisted (AlgHom.id F P) (twisted p)) =
    Algebra.TensorProduct.map (AlgHom.id F P) twisted (twisted p) := by
  have : ((Algebra.TensorProduct.assoc F F F P P P).toAlgHom.comp
      ((Algebra.TensorProduct.map twisted (AlgHom.id F P)).comp twisted)) =
      (Algebra.TensorProduct.map (AlgHom.id F P) twisted).comp twisted := by
    have e0 : twisted (X 0) = (X 0 : P) ⊗ₜ[F] (1 : P) + 1 ⊗ₜ[F] X 0 := by
      simp [twisted, twistedX, prim]
    have e1 : twisted (X 1) = (X 1 : P) ⊗ₜ[F] (1 : P) + 1 ⊗ₜ[F] X 1 + X 0 ⊗ₜ[F] X 0 := by
      simp [twisted, twistedX, prim]
    have e2 : ∀ n : ℕ, twisted (X (n+2)) = (X (n+2) : P) ⊗ₜ[F] (1 : P) + 1 ⊗ₜ[F] X (n+2) +
      ((X 0 ^ (2^(n+1))) ⊗ₜ[F] X 0 + X 0 ⊗ₜ[F] (X 0 ^ (2^(n+1)))) := by
      intro n; simp [twisted, twistedX, prim]
    have one : (1 : T) = (1 : P) ⊗ₜ[F] (1 : P) := rfl
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 =>
      simp [e0, TensorProduct.add_tmul, TensorProduct.tmul_add, one]; abel
    | 1 =>
      simp [e0, e1, TensorProduct.add_tmul, TensorProduct.tmul_add, one]; abel
    | n + 2 =>
      simp [e0, e2, frob_T, Algebra.TensorProduct.tmul_pow, TensorProduct.add_tmul, TensorProduct.tmul_add, one]; abel
  exact DFunLike.congr_fun this p

/-- triple pairing -/
noncomputable def pairing3 (f g h : D) : P ⊗[F] T →ₗ[F] F :=
  (LinearMap.mul' F F).comp (TensorProduct.map f (pairing g h))

theorem pairing3_tmul (f g h : D) (a : P) (t : T) :
    pairing3 f g h (a ⊗ₜ[F] t) = f a * pairing g h t := by
  simp [pairing3]

theorem assocR (f g h : D) (t : T) :
    pairing f (conv twisted g h) t =
      pairing3 f g h (Algebra.TensorProduct.map (AlgHom.id F P) twisted t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [pairing_tmul, Algebra.TensorProduct.map_tmul, pairing3_tmul]; rfl

theorem assocL (f g h : D) (t : T) :
    pairing (conv twisted f g) h t =
      pairing3 f g h (Algebra.TensorProduct.assoc F F F P P P
        (Algebra.TensorProduct.map twisted (AlgHom.id F P) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [pairing_tmul, Algebra.TensorProduct.map_tmul, conv_apply]
    generalize twisted a = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, add_mul, hx, hy]
    | tmul c d =>
      rw [Algebra.TensorProduct.assoc_tmul, pairing3_tmul, pairing_tmul, pairing_tmul, mul_assoc]
      rfl

theorem convAssoc (f g h : D) :
    conv twisted (conv twisted f g) h = conv twisted f (conv twisted g h) := by
  refine LinearMap.ext fun p => ?_
  rw [conv_apply, conv_apply, assocL, assocR, coassoc]

theorem unitD_X (i : ℕ) : (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) (X i) = 0 := by simp

theorem convUnit (f : D) : conv twisted unitD f = f := by
  have key : ∀ t : T, pairing unitD f t =
      f (Algebra.TensorProduct.lid F P
        (Algebra.TensorProduct.map (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) (AlgHom.id F P) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [pairing_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul]
      rfl
  have h2 : ((Algebra.TensorProduct.lid F P).toAlgHom.comp
      ((Algebra.TensorProduct.map (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) (AlgHom.id F P)).comp
        twisted)) = AlgHom.id F P := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [twisted, twistedX, prim]
    | 1 => simp [twisted, twistedX, prim]
    | n + 2 => simp [twisted, twistedX, prim]
  refine LinearMap.ext fun p => ?_
  rw [conv_apply, key]
  exact congrArg f (DFunLike.congr_fun h2 p)

theorem convAdd (f g h : D) : conv twisted (f + g) h = conv twisted f h + conv twisted g h := by
  refine LinearMap.ext fun p => ?_
  rw [LinearMap.add_apply, conv_apply, conv_apply, conv_apply]
  simp [pairing, TensorProduct.map_add_left]

theorem change_change (p : P) : changeVars (changeVars p) = p := by
  have : changeVars.comp changeVars = AlgHom.id F P := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [changeVars, changeX]
    | 1 => simp [changeVars, changeX]
    | n + 2 =>
      simp [changeVars, changeX]
      rw [add_assoc, two_P, add_zero]
  exact DFunLike.congr_fun this p

theorem coord_apply (f : D) (p : P) : coord f p = f (changeVars p) := rfl

theorem coordCoord (f : D) : coord (coord f) = f := by
  refine LinearMap.ext fun p => ?_
  rw [coord_apply, coord_apply, change_change]

theorem change_hom_mon (d : ℕ →₀ ℕ) :
    IsWeightedHomogeneous wt (changeVars (monomial d 1)) (Finsupp.weight wt d) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa using isWeightedHomogeneous_one F wt
  | add f g hf hg =>
    rw [map_add, show monomial (f + g) (1 : F) = monomial f 1 * monomial g 1 by
      rw [monomial_mul, one_mul], map_mul]
    exact hf.mul hg
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single]
    refine IsWeightedHomogeneous.pow ?_ k
    rw [changeVars, aeval_X]
    match i with
    | 0 => exact hX 0
    | 1 => exact hX 1
    | n + 2 => exact (hX (n+2)).add (hXp _)

theorem change_hom {n : ℕ} {p : P} (hp : IsWeightedHomogeneous wt p n) :
    IsWeightedHomogeneous wt (changeVars p) n :=
  (mem_weightedHomogeneousSubmodule F wt n _).mp
    (hom_ind hp (weightedHomogeneousSubmodule F wt n) changeVars.toLinearMap
      (fun d hd => hd ▸ (mem_weightedHomogeneousSubmodule F wt _ _).mpr (change_hom_mon d)))

theorem coordFin (f : D) (hf : finiteDegree f) : finiteDegree (coord f) := by
  obtain ⟨b, hb⟩ := hf
  exact ⟨b, fun n hn p hp => hb n hn _ (change_hom hp)⟩

theorem coordDeg (a : ℕ) (f : D) (hf : inDegree a f) : inDegree a (coord f) :=
  fun n hn p hp => hf n hn _ (change_hom hp)

theorem coordUnit : coord unitD = unitD := by
  have : ((aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F).comp changeVars) =
      (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [changeVars, changeX]
    | 1 => simp [changeVars, changeX]
    | n + 2 => simp [changeVars, changeX]
  refine LinearMap.ext fun p => ?_
  exact DFunLike.congr_fun this p

theorem twisted_change (p : P) : twisted (changeVars p) =
    Algebra.TensorProduct.map changeVars changeVars (splitCop p) := by
  have : twisted.comp changeVars =
      (Algebra.TensorProduct.map changeVars changeVars).comp splitCop := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [twisted, twistedX, splitCop, splitX, changeVars, changeX, prim]
    | 1 => simp [twisted, twistedX, splitCop, splitX, changeVars, changeX, prim]
    | n + 2 =>
      have e1 : twisted.comp changeVars (X (n+2)) =
          prim (X (n+2)) + ((X 0 ^ (2^(n+1))) ⊗ₜ[F] X 0 + X 0 ⊗ₜ[F] (X 0 ^ (2^(n+1)))) +
          ((X 0 : P) ⊗ₜ[F] (1:P) + (1:P) ⊗ₜ[F] X 0) ^ (2^(n+1)) * ((X 0 : P) ⊗ₜ[F] (1:P) + (1:P) ⊗ₜ[F] X 0) := by
        simp [twisted, twistedX, changeVars, changeX, prim, pow_succ]
      have e2 : (Algebra.TensorProduct.map changeVars changeVars).comp splitCop (X (n+2)) =
          prim (X (n+2)) + ((X 0 ^ (2^(n+1)) * X 0 : P) ⊗ₜ[F] (1:P) + (1:P) ⊗ₜ[F] (X 0 ^ (2^(n+1)) * X 0)) := by
        simp [splitCop, splitX, changeVars, changeX, prim, pow_succ, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      rw [e1, e2, frob_T]
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have h1 := two_T ((X 0 ^ (2^(n+1)) : P) ⊗ₜ[F] (X 0 : P))
      have h2 := two_T ((X 0 : P) ⊗ₜ[F] (X 0 ^ (2^(n+1)) : P))
      linear_combination h1 + h2
  exact DFunLike.congr_fun this p

theorem pairing_coord (f g : D) (t : T) : pairing (coord f) (coord g) t =
    pairing f g (Algebra.TensorProduct.map changeVars changeVars t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [Algebra.TensorProduct.map_tmul, pairing_tmul, pairing_tmul]; rfl

theorem coordConv (f g : D) : coord (conv twisted f g) = conv splitCop (coord f) (coord g) := by
  refine LinearMap.ext fun p => ?_
  rw [coord_apply, conv_apply, conv_apply, pairing_coord, twisted_change]

theorem splitX_side (i : ℕ) : splitX i = ∑ j : Fin 3, (side i j).1 ⊗ₜ[F] (side i j).2 := by
  rw [Fin.sum_univ_three]
  by_cases h : i = 1
  · subst h; simp [splitX, side, prim]
  · simp [splitX, side, prim, h]

theorem prod_tmul {m : ℕ} (a b : Fin m → P) :
    ∏ i, (a i ⊗ₜ[F] b i : T) = (∏ i, a i) ⊗ₜ[F] (∏ i, b i) := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

theorem formula (f g : D) (m : ℕ) (v : Fin m → ℕ) :
    coord (conv twisted f g) (∏ i, X (v i)) =
        ∑ a : Fin m → Fin 3, coord f (∏ i, (side (v i) (a i)).1) *
          coord g (∏ i, (side (v i) (a i)).2) := by
  rw [coordConv, conv_apply, map_prod]
  have : ∀ i, splitCop (X (v i)) = ∑ j : Fin 3, (side (v i) j).1 ⊗ₜ[F] (side (v i) j).2 := by
    intro i; rw [splitCop, aeval_X, splitX_side]
  simp only [this]
  rw [Finset.prod_univ_sum, map_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_tmul, pairing_tmul]

theorem monomial_prod (d : ℕ →₀ ℕ) : ∃ (m : ℕ) (v : Fin m → ℕ),
    (monomial d 1 : P) = ∏ i, X (v i) := by
  induction d using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | add f g hf hg =>
    obtain ⟨m, v, hv⟩ := hf
    obtain ⟨n, w, hw⟩ := hg
    refine ⟨m + n, Fin.append v w, ?_⟩
    rw [show monomial (f + g) (1 : F) = monomial f 1 * monomial g 1 by
      rw [monomial_mul, one_mul], hv, hw, Fin.prod_univ_add]
    simp
  | single i k =>
    exact ⟨k, fun _ => i, by rw [← X_pow_eq_monomial]; simp⟩

theorem faithful (f g : D) (h : ∀ (m : ℕ) (v : Fin m → ℕ),
      coord f (∏ i, X (v i)) = coord g (∏ i, X (v i))) : f = g := by
  have : coord f = coord g := by
    refine LinearMap.ext fun p => ?_
    rw [p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : monomial d (coeff d p) = (coeff d p) • (monomial d (1 : F)) := by
      rw [smul_monomial]; simp
    obtain ⟨m, v, hv⟩ := monomial_prod d
    rw [h1, map_smul, map_smul, hv, h m v]
  rw [← coordCoord f, this, coordCoord]

/-- diagonal tensors modulo norms -/
def R (t : T) (q : P) : Prop :=
  ∃ u : T, t = q ⊗ₜ[F] q + (u + Algebra.TensorProduct.comm F P P u)

theorem R_add {s t : T} {p q : P} (hs : R s p) (ht : R t q) : R (s + t) (p + q) := by
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨w, rfl⟩ := ht
  refine ⟨u + w + p ⊗ₜ[F] q, ?_⟩
  simp only [map_add, Algebra.TensorProduct.comm_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have h1 := two_T (p ⊗ₜ[F] q)
  have h2 := two_T (q ⊗ₜ[F] p)
  linear_combination -h1 - h2

theorem comm_comm (u : T) :
    Algebra.TensorProduct.comm F P P (Algebra.TensorProduct.comm F P P u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

theorem R_mul {s t : T} {p q : P} (hs : R s p) (ht : R t q) : R (s * t) (p * q) := by
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨w, rfl⟩ := ht
  refine ⟨(p ⊗ₜ[F] p) * w + u * (q ⊗ₜ[F] q) + u * (w + Algebra.TensorProduct.comm F P P w), ?_⟩
  simp only [map_add, map_mul, Algebra.TensorProduct.comm_tmul, comm_comm]
  rw [← Algebra.TensorProduct.tmul_mul_tmul]
  ring

noncomputable def V : P →ₐ[F] P := aeval (fun i : ℕ => if i = 1 then (X 0 : P) else 0)

theorem R_C (a : F) : R (algebraMap F T a) (C a) := by
  refine ⟨0, ?_⟩
  have : a = 0 ∨ a = 1 := by revert a; decide
  rcases this with rfl | rfl
  · simp
  · simp

theorem R_twisted (p : P) : R (twisted p) (V p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : twisted (C a) = algebraMap F T a := by rw [← algebraMap_eq]; exact twisted.commutes a
    have h2 : V (C a) = C a := by rw [← algebraMap_eq]; exact V.commutes a
    rw [this, h2]; exact R_C a
  | add p q hp hq => rw [map_add, map_add]; exact R_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine R_mul hp ?_
    rw [twisted, V, aeval_X, aeval_X]
    match i with
    | 0 => exact ⟨(X 0) ⊗ₜ[F] 1, by simp [twistedX, prim]⟩
    | 1 => exact ⟨(X 1) ⊗ₜ[F] 1, by simp [twistedX, prim]; abel⟩
    | n + 2 => exact ⟨(X (n+2)) ⊗ₜ[F] 1 + (X 0 ^ (2^(n+1))) ⊗ₜ[F] X 0, by
        simp [twistedX, prim]; abel⟩

theorem R_ordinary (p : P) : R (ordinary p) (C (constantCoeff p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : ordinary (C a) = algebraMap F T a := by rw [← algebraMap_eq]; exact ordinary.commutes a
    rw [this, constantCoeff_C]; exact R_C a
  | add p q hp hq => rw [map_add, map_add, C_add]; exact R_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, C_mul]
    refine R_mul hp ?_
    rw [ordinary, aeval_X, constantCoeff_X]
    exact ⟨(X i) ⊗ₜ[F] 1, by simp [prim]⟩

theorem sqF (a : F) : a * a = a := by revert a; decide

theorem addF (a : F) : a + a = 0 := by revert a; decide

theorem pairing_R {t : T} {q : P} (h : R t q) (f : D) : pairing f f t = f q := by
  obtain ⟨u, rfl⟩ := h
  rw [map_add, map_add, pairing_swap, pairing_tmul, sqF, addF, add_zero]

theorem square (f : D) (p : P) : conv twisted f f p = f (V p) := pairing_R (R_twisted p) f

theorem ordSquare (f : D) : conv ordinary f f = f 1 • unitD := by
  refine LinearMap.ext fun p => ?_
  rw [conv_apply, pairing_R (R_ordinary p) f, LinearMap.smul_apply]
  have h : (C (constantCoeff p) : P) = constantCoeff p • 1 := by rw [smul_eq_C_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 1
  show _ = (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F) p
  rw [aeval_zero']; rfl

/-- dual of x -/
noncomputable def xi : D := lcoeff F (Finsupp.single 0 1)

theorem xiFin : finiteDegree xi := by
  refine ⟨1, fun n hn p hp => ?_⟩
  show coeff _ p = 0
  by_contra h
  have := hp h
  simp [Finsupp.weight_single, wt] at this
  omega

theorem nonIso : ¬ ∃ ψ : D → D,
      (∀ f g, finiteDegree f → finiteDegree g →
        ψ (conv twisted f g) = conv ordinary (ψ f) (ψ g)) ∧
      (∀ f g, finiteDegree f → finiteDegree g → ψ f = ψ g → f = g) := by
  rintro ⟨ψ, hm, hi⟩
  have hz : finiteDegree 0 := ⟨0, fun _ _ _ _ => rfl⟩
  have two : ∀ f, finiteDegree f → ψ (conv twisted f f) = 0 ∨ ψ (conv twisted f f) = unitD := by
    intro f hf
    rw [hm f f hf hf, ordSquare]
    have : (ψ f) 1 = 0 ∨ (ψ f) 1 = 1 := by generalize (ψ f) 1 = a; revert a; decide
    rcases this with h | h
    · left; rw [h, zero_smul]
    · right; rw [h, one_smul]
  have inj : ∀ f g, finiteDegree f → finiteDegree g →
      ψ (conv twisted f f) = ψ (conv twisted g g) → ∀ p, f (V p) = g (V p) := by
    intro f g hf hg h p
    have := hi _ _ (finConv f f hf hf) (finConv g g hg hg) h
    rw [← square, ← square, this]
  have hV1 : V (1 : P) = 1 := map_one V
  have hVX : V (X 1 : P) = X 0 := by simp [V]
  have u1 : unitD (1 : P) = 1 := map_one (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F)
  have x0 : xi (X 0 : P) = 1 := by simp [xi]
  have x1 : xi (1 : P) = 0 := by
    show coeff _ (1 : P) = 0
    rw [coeff_one, if_neg]
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have a1 : ¬ ψ (conv twisted 0 0) = ψ (conv twisted unitD unitD) := by
    intro h
    have := inj _ _ hz finUnit h 1
    rw [hV1, u1] at this
    simp at this
  have a2 : ¬ ψ (conv twisted 0 0) = ψ (conv twisted xi xi) := by
    intro h
    have := inj _ _ hz xiFin h (X 1)
    rw [hVX, x0] at this
    simp at this
  have a3 : ¬ ψ (conv twisted unitD unitD) = ψ (conv twisted xi xi) := by
    intro h
    have := inj _ _ finUnit xiFin h 1
    rw [hV1, u1, x1] at this
    simp at this
  rcases two 0 hz with h0 | h0 <;> rcases two unitD finUnit with h1 | h1 <;>
    rcases two xi xiFin with h2 | h2
  · exact a1 (h0.trans h1.symm)
  · exact a1 (h0.trans h1.symm)
  · exact a2 (h0.trans h2.symm)
  · exact a3 (h1.trans h2.symm)
  · exact a3 (h1.trans h2.symm)
  · exact a2 (h0.trans h2.symm)
  · exact a1 (h0.trans h1.symm)
  · exact a1 (h0.trans h1.symm)

end OMA.S_mo_137144_c2

theorem OMA.solution : type_of% @OMA.S_mo_137144_c2.main := by
  open OMA.S_mo_137144_c2 in
  refine ⟨finUnit, ⟨0, fun _ _ _ _ => rfl⟩, ?_, finConv, degConv, convComm, convAssoc, convUnit,
    convAdd, coordCoord, coordFin, coordDeg, fun _ _ => rfl, coordUnit, coordConv, formula,
    faithful, square, nonIso⟩
  rintro f g ⟨b, hb⟩ ⟨c, hc⟩
  exact ⟨max b c, fun n hn p hp => by
    rw [LinearMap.add_apply, hb n (lt_of_le_of_lt (le_max_left _ _) hn) p hp,
      hc n (lt_of_le_of_lt (le_max_right _ _) hn) p hp, add_zero]⟩
