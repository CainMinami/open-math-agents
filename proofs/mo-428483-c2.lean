import OMAStatements.S_mo_428483_c2
import Mathlib

namespace Pf428483
open MvPolynomial TensorProduct OMA.S_mo_428483_c2

variable {n : ℕ}

abbrev Mt (n : ℕ) : Type := Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ

noncomputable def hh (n : ℕ) : A n := RingQuot.mkAlgHom ℂ (Rel n) (FreeAlgebra.ι ℂ none)

lemma two_cancel {S : Type} [AddCommGroup S] [Module ℂ S] {a : S} (h : (2:ℂ) • a = 0) : a = 0 :=
  (smul_eq_zero.1 h).resolve_left two_ne_zero

lemma e_anti (i j : Fin (n + 2)) :
    e n i * e n j + e n j * e n i = if i = j then (2:ℂ) • hh n else 0 := by
  have := RingQuot.mkAlgHom_rel ℂ (Rel.anti (n := n) i j)
  rw [map_add, map_mul, map_mul] at this
  refine this.trans ?_
  split_ifs
  · rw [map_smul]; rfl
  · rw [map_zero]

lemma x_sq : ∑ i, x n i * x n i = 0 := by
  have : (Ideal.Quotient.mk (Ideal.span {(∑ i, X i ^ 2 : MvPolynomial (Fin (n + 2)) ℂ)}))
      (∑ i, X i ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sum] at this
  simpa [x, pow_two] using this

/-- twice a form, symmetrised -/
lemma two_ev {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (M : Mt n) :
    (2:ℂ) • ev f M = ∑ i, ∑ j, (M i j • (f i * f j) + M j i • (f j * f i)) := by
  simp only [Finset.sum_add_distrib]
  rw [two_smul]
  congr 1
  rw [Finset.sum_comm]; rfl

lemma ev_symm {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (h : S)
    (hf : ∀ i j, f i * f j + f j * f i = if i = j then (2:ℂ) • h else 0) (M : Mt n)
    (hM : M.transpose = M) : ev f M = M.trace • h := by
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have : (2:ℂ) • (ev f M - M.trace • h) = 0 := by
    rw [smul_sub, two_ev]
    simp only [hs, ← smul_add, hf]
    simp [Matrix.trace, Finset.sum_smul, Finset.smul_sum, smul_comm (2:ℂ)]
  exact sub_eq_zero.1 (two_cancel this)

/-! Detecting relations of `A` in the ordinary Clifford algebra. -/

noncomputable abbrev Q (n : ℕ) : QuadraticForm ℂ (Fin (n + 2) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ => (1:ℂ))

noncomputable abbrev g (n : ℕ) (i : Fin (n + 2)) : CliffordAlgebra (Q n) :=
  CliffordAlgebra.ι (Q n) (Pi.single i 1)

lemma g_anti (i j : Fin (n + 2)) :
    g n i * g n j + g n j * g n i = if i = j then (2:ℂ) • (1 : CliffordAlgebra (Q n)) else 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (Q n) (Pi.single i 1) (Pi.single j 1) = if i = j then 2 else 0 := by
    have hq : ∀ v, Q n v = ∑ k, v k * v k := fun v => by
      simp [QuadraticMap.weightedSumSquares_apply]
    have : QuadraticMap.polar (Q n) (Pi.single i 1) (Pi.single j 1)
        = ∑ k, 2 * ((Pi.single i 1 : Fin (n+2) → ℂ) k * (Pi.single j 1 : Fin (n+2) → ℂ) k) := by
      rw [QuadraticMap.polar, hq, hq, hq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply]; ring
    rw [this, ← Finset.mul_sum]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h, (Ne.symm h : ¬ j = i)]
  rw [this]
  split_ifs
  · rw [Algebra.smul_def, mul_one]
  · rw [map_zero]

noncomputable def psi (n : ℕ) : A n →ₐ[ℂ] CliffordAlgebra (Q n) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (fun o => o.elim 1 (g n)), by
    intro a b h
    cases h with
    | anti i j =>
      simp only [map_add, map_mul, FreeAlgebra.lift_ι_apply, Option.elim]
      rw [g_anti]
      split_ifs <;> simp
    | comm i => simp⟩

lemma psi_e (i : Fin (n + 2)) : psi n (e n i) = g n i := by
  simp [psi, e]

lemma contr (k l i j : Fin (n + 2)) :
    CliffordAlgebra.contractLeft (LinearMap.proj l : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ)
      (CliffordAlgebra.contractLeft (LinearMap.proj k : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ) (g n i * g n j))
      = algebraMap ℂ _ ((if i = k then 1 else 0) * (if j = l then 1 else 0)
        - (if j = k then 1 else 0) * (if i = l then 1 else 0)) := by
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, map_sub, map_smul,
    CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_mul_algebraMap,
    CliffordAlgebra.contractLeft_ι]
  simp only [LinearMap.proj_apply, Pi.single_apply, map_sub, map_mul, Algebra.smul_def, eq_comm]
  rw [Algebra.commutes ((if k = j then (1:ℂ) else 0))]

lemma RA_iff (M : Mt n) : M ∈ RA n ↔ M.transpose = M ∧ M.trace = 0 := by
  constructor
  · intro h
    haveI : Invertible (2:ℂ) := invertibleOfNonzero two_ne_zero
    have h1 : ev (g n) M = 0 := by
      have := congrArg (psi n) (show ev (e n) M = 0 from h)
      simpa [ev, map_sum, psi_e] using this
    have hinj : Function.Injective (algebraMap ℂ (CliffordAlgebra (Q n))) :=
      (algebraMap ℂ (CliffordAlgebra (Q n))).injective
    have hs : M.transpose = M := by
      ext l k
      have h2 := congrArg (fun z => CliffordAlgebra.contractLeft (LinearMap.proj l : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ)
        (CliffordAlgebra.contractLeft (LinearMap.proj k : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ) z)) h1
      simp only [ev, map_sum, map_smul, contr, map_zero] at h2
      simp only [Algebra.smul_def, ← map_mul, ← map_sum] at h2
      rw [map_eq_zero_iff _ hinj] at h2
      simp [mul_sub, Finset.sum_sub_distrib] at h2
      rw [Matrix.transpose_apply]
      linear_combination h2
    refine ⟨hs, ?_⟩
    rw [ev_symm (g n) 1 g_anti M hs, Algebra.smul_def, mul_one, map_eq_zero_iff _ hinj] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    change ev (e n) M = 0
    rw [ev_symm (e n) (hh n) e_anti M h1, h2, zero_smul]

lemma ev_comm {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S)
    (hf : ∀ i j, f i * f j = f j * f i) (h0 : ∑ i, f i * f i = 0) (N : Mt n) (c : ℂ)
    (hN : N + N.transpose = c • (1 : Mt n)) : ev f N = 0 := by
  have hs : ∀ i j, N i j + N j i = if i = j then c else 0 := fun i j => by
    have := congrFun (congrFun hN i) j
    simpa [Matrix.one_apply] using this
  apply two_cancel
  rw [two_ev]
  have : ∀ i j, N i j • (f i * f j) + N j i • (f j * f i) = (if i = j then c else 0) • (f i * f j) :=
    fun i j => by rw [hf j i, ← add_smul, hs]
  simp only [this]
  simp [← Finset.smul_sum, h0]

noncomputable def DD (k l : Fin (n + 2)) (p : MvPolynomial (Fin (n + 2)) ℂ) : ℂ :=
  eval 0 (pderiv l (pderiv k p))

lemma DD_sum (k l : Fin (n + 2)) (N : Mt n) :
    DD k l (∑ i, ∑ j, N i j • (X i * X j)) = N k l + N l k := by
  have h : ∀ i j, DD k l (N i j • (X i * X j)) = N i j * ((if i = k then 1 else 0) * (if j = l then 1 else 0)
      + (if j = k then 1 else 0) * (if i = l then 1 else 0)) := by
    intro i j
    have hX : ∀ a b : Fin (n + 2), pderiv a (X b : MvPolynomial (Fin (n + 2)) ℂ) = C (if b = a then 1 else 0) := by
      intro a b
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp_all
    have h1 : pderiv k (N i j • (X i * X j) : MvPolynomial (Fin (n + 2)) ℂ)
        = C (N i j * if j = k then 1 else 0) * X i + C (N i j * if i = k then 1 else 0) * X j := by
      rw [smul_eq_C_mul, Derivation.leibniz, Derivation.leibniz, hX, hX, pderiv_C, map_mul, map_mul]
      simp only [smul_eq_mul]; ring
    rw [DD, h1, map_add, Derivation.leibniz, Derivation.leibniz, hX, hX, pderiv_C, pderiv_C]
    simp only [smul_eq_mul, map_add, map_mul, eval_C, mul_zero, map_zero, add_zero]
    ring
  have h2 : DD k l (∑ i, ∑ j, N i j • (X i * X j)) = ∑ i, ∑ j, DD k l (N i j • (X i * X j)) := by
    simp only [DD, map_sum]
  rw [h2]
  simp only [h]
  simp [mul_add, Finset.sum_add_distrib]

lemma DD_mul (k l : Fin (n + 2)) (f : MvPolynomial (Fin (n + 2)) ℂ) :
    DD k l (f * ∑ i, X i ^ 2) = eval 0 f * (if k = l then 2 else 0) := by
  have h1 : pderiv k (∑ i, X i ^ 2 : MvPolynomial (Fin (n + 2)) ℂ) = 2 * X k := by
    rw [map_sum, Finset.sum_eq_single k]
    · rw [pow_two, Derivation.leibniz]; simp; ring
    · intro b _ hb; rw [pow_two, Derivation.leibniz]; simp [pderiv_X_of_ne hb]
    · simp
  have h1' : pderiv l (∑ i, X i ^ 2 : MvPolynomial (Fin (n + 2)) ℂ) = 2 * X l := by
    rw [map_sum, Finset.sum_eq_single l]
    · rw [pow_two, Derivation.leibniz]; simp; ring
    · intro b _ hb; rw [pow_two, Derivation.leibniz]; simp [pderiv_X_of_ne hb]
    · simp
  have h2 : pderiv l (2 * X k : MvPolynomial (Fin (n + 2)) ℂ) = if k = l then 2 else 0 := by
    have : (2 * X k : MvPolynomial (Fin (n + 2)) ℂ) = X k + X k := by ring
    rw [this, map_add, pderiv_X, Pi.single_apply]
    split_ifs
    · norm_num
    · simp
  rw [DD, Derivation.leibniz, map_add, h1]
  simp only [smul_eq_mul, Derivation.leibniz, h2, h1', map_add, map_mul]
  have h3 : eval (0 : Fin (n + 2) → ℂ) (∑ i, X i ^ 2) = 0 := by simp
  have h4 : ∀ k, eval (0 : Fin (n + 2) → ℂ) (X k) = 0 := by simp
  have h5 : eval (0 : Fin (n + 2) → ℂ) 2 = 2 := map_ofNat _ 2
  rw [h3, h4, h4]
  split_ifs
  · rw [h5]; ring
  · rw [map_zero]; ring

lemma RB_iff (N : Mt n) : N ∈ RB n ↔ ∃ c : ℂ, N + N.transpose = c • (1 : Mt n) := by
  constructor
  · intro h
    have h1 : Ideal.Quotient.mk (Ideal.span {(∑ i, X i ^ 2 : MvPolynomial (Fin (n + 2)) ℂ)})
        (∑ i, ∑ j, N i j • (X i * X j)) = 0 := by
      have h' : ev (x n) N = 0 := h
      rw [← h']
      simp only [map_sum, ev, x, ← map_mul]
      rfl
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    refine ⟨2 * eval 0 f, ?_⟩
    ext k l
    have := DD_sum k l N
    rw [← hf, DD_mul] at this
    rw [Matrix.add_apply, Matrix.transpose_apply, ← this]
    simp [Matrix.one_apply]; split_ifs <;> ring
  · rintro ⟨c, hc⟩
    exact ev_comm _ (fun i j => mul_comm _ _) x_sq N c hc

lemma pair_single_left (k l : Fin (n + 2)) (N : Mt n) : pair (Matrix.single k l 1) N = N k l := by
  simp [pair, Matrix.single_apply, ite_and]

lemma pair_single_right (k l : Fin (n + 2)) (N : Mt n) : pair N (Matrix.single k l 1) = N k l := by
  simp [pair, Matrix.single_apply, ite_and]

lemma pair_add_left (a b c : Mt n) : pair (a + b) c = pair a c + pair b c := by
  simp [pair, add_mul, Finset.sum_add_distrib]
lemma pair_sub_left (a b c : Mt n) : pair (a - b) c = pair a c - pair b c := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]
lemma pair_sub_right (a b c : Mt n) : pair c (a - b) = pair c a - pair c b := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

lemma orth {M N : Mt n} (hM : M ∈ RA n) (hN : N ∈ RB n) : pair M N = 0 := by
  obtain ⟨h1, h2⟩ := (RA_iff M).1 hM
  obtain ⟨c, hc⟩ := (RB_iff N).1 hN
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun h1 i) j
  have hn : ∀ i j, N i j + N j i = if i = j then c else 0 := fun i j => by
    have := congrFun (congrFun hc i) j
    simpa [Matrix.one_apply] using this
  have h3 : 2 * pair M N = ∑ i, ∑ j, M i j * (N i j + N j i) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [two_mul]
    congr 1
    rw [Finset.sum_comm]
    simp only [pair]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  simp only [hn] at h3
  simp [← Finset.sum_mul] at h3
  have h4 : ∑ i, M i i = 0 := h2
  rw [h4] at h3
  simpa using h3

lemma mem_RA_add {k l : Fin (n + 2)} (h : k ≠ l) :
    (Matrix.single k l 1 + Matrix.single l k 1 : Mt n) ∈ RA n := by
  rw [RA_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single]; exact add_comm _ _
  · rw [Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ h, Matrix.trace_single_eq_of_ne _ _ _ h.symm, add_zero]

lemma mem_RA_sub (k l : Fin (n + 2)) :
    (Matrix.single k k 1 - Matrix.single l l 1 : Mt n) ∈ RA n := by
  rw [RA_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
  · rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]

lemma mem_RB_comm (k l : Fin (n + 2)) :
    (Matrix.single k l 1 - Matrix.single l k 1 : Mt n) ∈ RB n := by
  rw [RB_iff]
  refine ⟨0, ?_⟩
  rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]; simp

lemma mem_RB_one : (1 : Mt n) ∈ RB n := by
  rw [RB_iff]
  exact ⟨2, by rw [Matrix.transpose_one, two_smul]⟩

lemma orthA {M : Mt n} (h : ∀ N ∈ RB n, pair M N = 0) : M ∈ RA n := by
  rw [RA_iff]
  constructor
  · ext k l
    have := h _ (mem_RB_comm k l)
    rw [pair_sub_right, pair_single_right, pair_single_right] at this
    rw [Matrix.transpose_apply]; linear_combination -this
  · have := h _ mem_RB_one
    simpa [pair, Matrix.one_apply, Matrix.trace] using this

lemma orthB {N : Mt n} (h : ∀ M ∈ RA n, pair M N = 0) : N ∈ RB n := by
  rw [RB_iff]
  refine ⟨2 * N 0 0, ?_⟩
  ext k l
  by_cases hkl : k = l
  · subst hkl
    have := h _ (mem_RA_sub k 0)
    rw [pair_sub_left, pair_single_left, pair_single_left] at this
    simp; linear_combination 2 * this
  · have := h _ (mem_RA_add hkl)
    rw [pair_add_left, pair_single_left, pair_single_left] at this
    simpa [Matrix.one_apply, hkl] using this

lemma ev_single {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (k l : Fin (n + 2)) :
    ev f (Matrix.single k l 1) = f k * f l := by
  simp [ev, Matrix.single_apply, ite_and]
lemma ev_add {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (a b : Mt n) :
    ev f (a + b) = ev f a + ev f b := by
  simp [ev, add_smul, Finset.sum_add_distrib]
lemma ev_sub {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (a b : Mt n) :
    ev f (a - b) = ev f a - ev f b := by
  simp [ev, sub_smul, Finset.sum_sub_distrib]

lemma hh_eq : hh n = e n 0 * e n 0 := by
  have := e_anti (n := n) 0 0
  rw [if_pos rfl, ← two_smul ℂ] at this
  have h2 : (2:ℂ) • (hh n - e n 0 * e n 0) = 0 := by rw [smul_sub, this, sub_self]
  exact sub_eq_zero.1 (two_cancel h2)

theorem univA (S : Type) [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (h : ∀ M ∈ RA n, ev f M = 0) :
    ∃! φ : A n →ₐ[ℂ] S, ∀ i, φ (e n i) = f i := by
  have h1 : ∀ i j, i ≠ j → f i * f j + f j * f i = 0 := fun i j hij => by
    have := h _ (mem_RA_add hij); rwa [ev_add, ev_single, ev_single] at this
  have h2 : ∀ i, f i * f i = f 0 * f 0 := fun i => by
    have := h _ (mem_RA_sub i 0)
    rw [ev_sub, ev_single, ev_single] at this; exact sub_eq_zero.1 this
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (fun o => o.elim (f 0 * f 0) f), ?_⟩, ?_, ?_⟩
  · intro a b hr
    cases hr with
    | anti i j =>
      simp only [map_add, map_mul, FreeAlgebra.lift_ι_apply, Option.elim]
      split_ifs with hij
      · subst hij
        rw [map_smul, FreeAlgebra.lift_ι_apply, h2, two_smul]
      · rw [map_zero, h1 i j hij]
    | comm i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Option.elim]
      rw [← h2 i, mul_assoc]
  · intro i; simp [e]
  · intro φ hφ
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext o
    cases o with
    | none =>
      have : φ (hh n) = f 0 * f 0 := by rw [hh_eq, map_mul, hφ]
      simpa [hh] using this
    | some i => simpa [e] using hφ i

lemma liftB (T : Type) [CommRing T] [Algebra ℂ T] (F : Fin (n + 2) → T) (hF : ∑ i, F i * F i = 0) :
    ∃ φ : B n →ₐ[ℂ] T, ∀ i, φ (x n i) = F i := by
  refine ⟨Ideal.Quotient.liftₐ _ (aeval F) ?_, fun i => ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sum]
    simp only [map_pow, aeval_X]
    simp only [pow_two, hF, mul_zero]
  · change aeval F (X i) = F i
    exact aeval_X _ _

theorem univB (S : Type) [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S) (h : ∀ M ∈ RB n, ev f M = 0) :
    ∃! φ : B n →ₐ[ℂ] S, ∀ i, φ (x n i) = f i := by
  have h1 : ∀ i j, f i * f j = f j * f i := fun i j => by
    have := h _ (mem_RB_comm i j); rw [ev_sub, ev_single, ev_single] at this; exact sub_eq_zero.1 this
  have h2 : ∑ i, f i * f i = 0 := by
    have := h _ mem_RB_one; simpa [ev, Matrix.one_apply] using this
  letI : CommRing (Algebra.adjoin ℂ (Set.range f)) := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h1 i j)
  let F : Fin (n + 2) → Algebra.adjoin ℂ (Set.range f) := fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hF : ∑ i, F i * F i = 0 := by
    apply Subtype.ext
    have : ((∑ i, F i * F i : Algebra.adjoin ℂ (Set.range f)) : S) = ∑ i, f i * f i := by
      rw [AddSubmonoidClass.coe_finset_sum]; rfl
    rw [this, h2]; rfl
  obtain ⟨ψ, hψ⟩ := liftB (Algebra.adjoin ℂ (Set.range f)) F hF
  have hv : ∀ i, (Algebra.adjoin ℂ (Set.range f)).val.comp ψ (x n i) = f i := fun i =>
    congrArg (Algebra.adjoin ℂ (Set.range f)).val (hψ i)
  refine ⟨_, hv, ?_⟩
  · intro φ hφ
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    exact (hφ i).trans (hv i).symm

theorem theta_gen {P R : Type} [Ring P] [Algebra ℂ P] [CommRing R] [Algebra ℂ R] (e : Fin (n + 2) → P) (h : P)
    (x : Fin (n + 2) → R) (ha : ∀ i j, e i * e j + e j * e i = if i = j then (2:ℂ) • h else 0)
    (hx : ∑ i, x i * x i = 0) : (∑ i, e i ⊗ₜ[ℂ] x i : P ⊗[ℂ] R) ^ 2 = 0 := by
  suffices hk : (2:ℂ) • (∑ i, e i ⊗ₜ[ℂ] x i : P ⊗[ℂ] R) ^ 2 = 0 by
    have := congrArg (fun z => (2⁻¹:ℂ) • z) hk
    simpa [smul_smul] using this
  have h1 : (∑ i, e i ⊗ₜ[ℂ] x i : P ⊗[ℂ] R) ^ 2
      = ∑ i, ∑ j, (e i * e j) ⊗ₜ[ℂ] (x i * x j) := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  have h2 : (∑ i, e i ⊗ₜ[ℂ] x i : P ⊗[ℂ] R) ^ 2
      = ∑ i, ∑ j, (e j * e i) ⊗ₜ[ℂ] (x i * x j) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (x j)]
  rw [two_smul]
  nth_rw 1 [h1]
  rw [h2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← TensorProduct.add_tmul, ha]
  have h3 : ∀ i j, ((if i = j then (2:ℂ) • h else 0) ⊗ₜ[ℂ] (x i * x j) : P ⊗[ℂ] R)
      = if i = j then ((2:ℂ) • h) ⊗ₜ[ℂ] (x i * x j) else 0 := by
    intro i j; split_ifs <;> simp
  simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← TensorProduct.tmul_sum, hx, TensorProduct.tmul_zero]

theorem theta : (∑ i, e n i ⊗ₜ[ℂ] x n i : A n ⊗[ℂ] B n) ^ 2 = 0 :=
  theta_gen (e n) (hh n) (x n) e_anti x_sq

end Pf428483

open Pf428483 in
theorem OMA.solution : type_of% @OMA.S_mo_428483_c2.main := fun _ =>
  ⟨RA_iff, RB_iff, ⟨fun _ => ⟨fun h _ hN => orth h hN, orthA⟩, fun _ => ⟨fun h _ hM => orth hM h, orthB⟩⟩,
    univA, univB, theta⟩
