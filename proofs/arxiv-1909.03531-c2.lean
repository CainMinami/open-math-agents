import OMAStatements.S_arxiv_1909_03531_c2
import Mathlib

/-!
Proof of arxiv-1909.03531-c2. The two formulas proved here are stated by F. Bergeron, arXiv 1909.03531, subsection
Length conjecture, where they are deduced from a conjectural skewing identity. The unconditional argument below is our own.

Outline. All elements of M_(a|b), a >= 1, satisfy linear relations between their Taylor coefficients, which hold for the
determinant (column operations on a bordered determinant) and are preserved by derivatives and polarizations. They show
that there is no nonzero invariant of the symmetric group, and that an invariant of the stabilizer of a point in
multidegree d is determined by one number, which is zero when |d| > b. Explicit derivatives and polarizations of the
determinant give a nonzero invariant of the stabilizer when |d| <= b. Averaging turns this into the two multiplicities.
-/

open OMA.S_arxiv_1909_03531_c2 MvPolynomial

namespace HookProof
variable {k n : ℕ}

abbrev Mon (k n : ℕ) := Fin n → Fin k → ℕ

noncomputable def mon (i : Fin n) (m : Mon k n) : Var k n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun p : Fin k × Fin n => m p.2 p.1) (fun j => if j = i then 1 else 0))

@[simp] lemma mon_inl (i : Fin n) (m : Mon k n) (p : Fin k × Fin n) :
    mon i m (Sum.inl p) = m p.2 p.1 := rfl
@[simp] lemma mon_inr (i : Fin n) (m : Mon k n) (j : Fin n) :
    mon i m (Sum.inr j) = if j = i then 1 else 0 := rfl

def fac (m : Mon k n) : ℚ := ∏ p : Fin k × Fin n, ((m p.2 p.1).factorial : ℚ)

lemma fac_ne (m : Mon k n) : fac m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity

noncomputable def co (i : Fin n) (m : Mon k n) : Poly k n →ₗ[ℚ] ℚ where
  toFun f := fac m * coeff (mon i m) f
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp; ring

lemma co_def (i : Fin n) (m : Mon k n) (f : Poly k n) : co i m f = fac m * coeff (mon i m) f := rfl

/-- the unit at row `u`, column `j`, with multiplicity `r` -/
def un (j : Fin n) (u : Fin k) (r : ℕ) : Mon k n := Pi.single j (Pi.single u r)

lemma un_apply (j : Fin n) (u : Fin k) (r : ℕ) (j' : Fin n) (u' : Fin k) :
    un j u r j' u' = if j' = j ∧ u' = u then r else 0 := by
  unfold un
  by_cases h : j' = j
  · subst h; simp [Pi.single_apply]
  · simp [h, Pi.single_apply]

/-- the multidegree `e` in column `j` -/
def sg (j : Fin n) (e : Fin k → ℕ) : Mon k n := Pi.single j e

lemma sg_apply (j : Fin n) (e : Fin k → ℕ) (j' : Fin n) (u' : Fin k) :
    sg j e j' u' = if j' = j then e u' else 0 := by
  unfold sg
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

lemma mon_add_un (i j : Fin n) (u : Fin k) (m : Mon k n) :
    mon i (m + un j u 1) = mon i m + Finsupp.single (Sum.inl (u, j)) 1 := by
  ext v
  rcases v with ⟨u', j'⟩ | j'
  · simp only [mon_inl, Finsupp.add_apply, Pi.add_apply, un_apply, Finsupp.single_apply,
      Sum.inl.injEq, Prod.mk.injEq]
    congr 1
    exact if_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2.symm, h1.symm⟩) rfl rfl
  · simp [Finsupp.single_apply]

lemma fac_add_un (j : Fin n) (u : Fin k) (m : Mon k n) :
    fac (m + un j u 1) = fac m * ((m j u : ℚ) + 1) := by
  have : ∀ p : Fin k × Fin n, (((m + un j u 1) p.2 p.1).factorial : ℚ)
      = ((m p.2 p.1).factorial : ℚ) * (if p = (u, j) then ((m j u : ℚ) + 1) else 1) := by
    rintro ⟨u', j'⟩
    simp only [Pi.add_apply, un_apply, Prod.mk.injEq]
    by_cases h : j' = j ∧ u' = u
    · obtain ⟨rfl, rfl⟩ := h
      simp [Nat.factorial_succ]; ring
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]; simp
  unfold fac
  simp_rw [this]
  rw [Finset.prod_mul_distrib]; simp

lemma co_pderiv (i j : Fin n) (u : Fin k) (m : Mon k n) (f : Poly k n) :
    co i m (pderiv (Sum.inl (u, j)) f) = co i (m + un j u 1) f := by
  rw [co_def, co_def, coeff_pderiv, mon_add_un, fac_add_un]
  simp; ring

lemma co_X (i j : Fin n) (v : Fin k) (m : Mon k n) (f : Poly k n) :
    co i m (X (Sum.inl (v, j)) * f) = (m j v : ℚ) * co i (m - un j v 1) f := by
  by_cases h : m j v = 0
  · rw [co_def, coeff_X_mul', if_neg (by simp [h]), h]; simp
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + un j v 1 := by
      refine ⟨m - un j v 1, ?_⟩
      funext j' v'
      simp only [Pi.add_apply, Pi.sub_apply, un_apply]
      split_ifs with h'
      · obtain ⟨rfl, rfl⟩ := h'; omega
      · simp
    have h2 : m' + un j v 1 - un j v 1 = m' := by
      funext j' v'; simp
    rw [h2, co_def, co_def, mon_add_un, add_comm (mon i m'), coeff_X_mul, fac_add_un]
    simp [un_apply]; ring

lemma un_add (j : Fin n) (u : Fin k) (r s : ℕ) : (un j u r + un j u s : Mon k n) = un j u (r + s) := by
  funext j' u'
  simp only [Pi.add_apply, un_apply]; split_ifs <;> rfl

lemma co_iter (i j : Fin n) (u : Fin k) (r : ℕ) : ∀ (m : Mon k n) (f : Poly k n),
    co i m ((pderiv (Sum.inl (u, j)))^[r] f) = co i (m + un j u r) f := by
  induction r with
  | zero => intro m f; congr 2; funext j' u'; simp [un_apply]
  | succ r ih =>
    intro m f
    rw [Function.iterate_succ_apply', co_pderiv, ih, add_assoc, un_add, add_comm 1 r]

lemma co_pol (i : Fin n) (u v : Fin k) (r : ℕ) (m : Mon k n) (f : Poly k n) :
    co i m (polarization u v r f) =
      ∑ j, (m j v : ℚ) * co i (m - un j v 1 + un j u r) f := by
  unfold polarization
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [co_X, co_iter]

lemma split_sum (F : Mon k n → ℚ) (m : Mon k n) (l : Fin n) (e : Fin k → ℕ) (u v : Fin k) (r : ℕ) :
    ∑ j, ((m + sg l e) j v : ℚ) * F (m + sg l e - un j v 1 + un j u r) =
      ∑ j, (m j v : ℚ) * F ((m - un j v 1 + un j u r) + sg l e) +
        (e v : ℚ) * F (m + sg l (e - Pi.single v 1 + Pi.single u r)) := by
  have h1 : ∀ j, (((m + sg l e) j v : ℕ) : ℚ) * F (m + sg l e - un j v 1 + un j u r)
      = (m j v : ℚ) * F ((m - un j v 1 + un j u r) + sg l e)
        + if j = l then (e v : ℚ) * F (m + sg l (e - Pi.single v 1 + Pi.single u r)) else 0 := by
    intro j
    have e1 : (((m + sg l e) j v : ℕ) : ℚ) = (m j v : ℚ) + if j = l then (e v : ℚ) else 0 := by
      simp only [Pi.add_apply, sg_apply]; split_ifs <;> simp
    rw [e1, add_mul]
    congr 1
    · by_cases h : m j v = 0
      · simp [h]
      · congr 2
        funext j' v'
        simp only [Pi.add_apply, Pi.sub_apply, un_apply, sg_apply]
        by_cases h' : j' = j ∧ v' = v
        · obtain ⟨rfl, rfl⟩ := h'; simp; omega
        · rw [if_neg h']; omega
    · by_cases hj : j = l
      · subst hj
        rw [if_pos rfl, if_pos rfl]
        by_cases h : e v = 0
        · simp [h]
        · congr 2
          funext j' v'
          simp only [Pi.add_apply, Pi.sub_apply, un_apply, sg_apply, Pi.single_apply]
          by_cases h1 : j' = j
          · subst h1
            by_cases h2 : v' = v
            · subst h2; simp; split_ifs <;> omega
            · simp [h2]; split_ifs <;> omega
          · simp [h1]
      · simp [hj]
  simp only [Pi.add_apply] at h1 ⊢
  push_cast at h1 ⊢
  simp_rw [h1, Finset.sum_add_distrib]
  simp

/-- the relations satisfied by all elements of `M_(a|b)`, `a ≥ 1` -/
def Good (a : ℕ) (f : Poly k n) : Prop :=
  (∀ i m, m i ≠ 0 → co i m f = 0) ∧
  (∀ m, ∑ i, co i m f = 0) ∧
  (∀ e e' : Fin k → ℕ, e ≠ 0 → e' ≠ 0 → ∀ i m,
    ∑ l, ∑ l', co i (m + sg l e + sg l' e') f + ∑ l, co i (m + sg l (e + e')) f = 0) ∧
  (∀ e : Fin k → ℕ, n ≤ ∑ u, e u + a → ∀ i m, ∑ l, co i (m + sg l e) f = 0)

def goodSub (k n a : ℕ) : Submodule ℚ (Poly k n) where
  carrier := {f | Good a f}
  zero_mem' := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp
  add_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨fun i m hm => ?_, fun m => ?_, fun e e' he he' i m => ?_, fun e he i m => ?_⟩
    · rw [map_add, h1 i m hm, g1 i m hm, add_zero]
    · simp only [map_add, Finset.sum_add_distrib, h2, g2, add_zero]
    · have := h3 e e' he he' i m
      have := g3 e e' he he' i m
      simp only [map_add, Finset.sum_add_distrib]; linarith
    · simp only [map_add, Finset.sum_add_distrib, h4 e he, g4 e he, add_zero]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3, h4⟩
    refine ⟨fun i m hm => ?_, fun m => ?_, fun e e' he he' i m => ?_, fun e he i m => ?_⟩
    · rw [map_smul, h1 i m hm, smul_zero]
    · simp only [map_smul, ← Finset.smul_sum, h2, smul_zero]
    · simp only [map_smul, ← Finset.smul_sum, ← smul_add, h3 e e' he he', smul_zero]
    · simp only [map_smul, ← Finset.smul_sum, h4 e he, smul_zero]

lemma shift_ne (e : Fin k → ℕ) (u v : Fin k) (r : ℕ) (hr : 1 ≤ r) :
    e - Pi.single v 1 + Pi.single u r ≠ 0 := by
  intro h
  have := congrFun h u
  simp at this; omega

lemma shift_sum (e : Fin k → ℕ) (u v : Fin k) (r : ℕ) (hr : 1 ≤ r) (hv : e v ≠ 0) :
    ∑ u', e u' ≤ ∑ u', (e - Pi.single v 1 + Pi.single u r : Fin k → ℕ) u' := by
  have h : ∑ u', e u' = ∑ u', (e - Pi.single v 1 : Fin k → ℕ) u' + 1 := by
    have : ∀ u', e u' = (e - Pi.single v 1 : Fin k → ℕ) u' + (Pi.single v 1 : Fin k → ℕ) u' := by
      intro u'
      by_cases h : u' = v
      · subst h; simp; omega
      · simp [h]
    rw [Finset.sum_congr rfl (fun u' _ => this u'), Finset.sum_add_distrib]; simp
  rw [h]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  simp; exact hr

lemma goodSub_closed (a : ℕ) : IsClosedSpace (goodSub k n a) := by
  constructor
  · rintro u j f ⟨h1, h2, h3, h4⟩
    have hs : ∀ (m : Mon k n) l (e : Fin k → ℕ),
        m + sg l e + un j u 1 = (m + un j u 1) + sg l e := fun m l e => by abel
    refine ⟨fun i m hm => ?_, fun m => ?_, fun e e' he he' i m => ?_, fun e he i m => ?_⟩
    · rw [co_pderiv]; apply h1
      intro h; apply hm; funext u'; have := congrFun h u'; simp at this; simp [this.1]
    · simp only [co_pderiv, h2]
    · simp only [co_pderiv, hs]; exact h3 e e' he he' i _
    · simp only [co_pderiv, hs]; exact h4 e he i _
  · rintro u v r hr f ⟨h1, h2, h3, h4⟩
    refine ⟨fun i m hm => ?_, fun m => ?_, fun e e' he he' i m => ?_, fun e he i m => ?_⟩
    · rw [co_pol]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h1, mul_zero]
      intro h
      by_cases hj : i = j
      · subst hj
        have := congrFun h u
        simp [un_apply] at this; omega
      · apply hm; funext u'; have := congrFun h u'; simpa [un_apply, hj] using this
    · simp only [co_pol]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero]
    · have A : ∀ l l', co i (m + sg l e + sg l' e') (polarization u v r f) =
          ∑ j, (m j v : ℚ) * co i ((m - un j v 1 + un j u r) + sg l e + sg l' e') f
          + (e v : ℚ) * co i (m + sg l (e - Pi.single v 1 + Pi.single u r) + sg l' e') f
          + (e' v : ℚ) * co i (m + sg l e + sg l' (e' - Pi.single v 1 + Pi.single u r)) f := by
        intro l l'
        rw [co_pol, split_sum (fun M => co i M f), split_sum (fun M => co i (M + sg l' e') f)]
      have B : ∀ l, co i (m + sg l (e + e')) (polarization u v r f) =
          ∑ j, (m j v : ℚ) * co i ((m - un j v 1 + un j u r) + sg l (e + e')) f
          + (e v : ℚ) * co i (m + sg l ((e - Pi.single v 1 + Pi.single u r) + e')) f
          + (e' v : ℚ) * co i (m + sg l (e + (e' - Pi.single v 1 + Pi.single u r))) f := by
        intro l
        rw [co_pol, split_sum (fun M => co i M f), add_assoc]
        congr 1
        rw [Pi.add_apply, Nat.cast_add, add_mul]
        congr 1
        · by_cases h : e v = 0
          · simp [h]
          · congr 4
            congr 1
            funext v'
            by_cases hv : v' = v
            · subst hv; simp; omega
            · simp [hv]; omega
        · by_cases h : e' v = 0
          · simp [h]
          · congr 4
            congr 1
            funext v'
            by_cases hv : v' = v
            · subst hv; simp; omega
            · simp [hv]; omega
      simp_rw [A, B, Finset.sum_add_distrib]
      have C1 : ∑ l, ∑ l', ∑ j, (m j v : ℚ) *
            co i ((m - un j v 1 + un j u r) + sg l e + sg l' e') f
          + ∑ l, ∑ j, (m j v : ℚ) * co i ((m - un j v 1 + un j u r) + sg l (e + e')) f = 0 := by
        have e1 : ∑ l, ∑ l', ∑ j, (m j v : ℚ) *
            co i ((m - un j v 1 + un j u r) + sg l e + sg l' e') f
            = ∑ j, (m j v : ℚ) * ∑ l, ∑ l',
            co i ((m - un j v 1 + un j u r) + sg l e + sg l' e') f := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
            (s' := fun _ => Finset.univ) (by simp)]
          · rw [Finset.sum_congr rfl (fun l _ => Finset.sum_comm)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
        rw [e1, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add, h3 e e' he he', mul_zero]
        simp
      have C2 := h3 _ e' (shift_ne e u v r hr) he' i m
      have C3 := h3 e _ he (shift_ne e' u v r hr) i m
      simp_rw [← Finset.mul_sum] at C1 ⊢
      linear_combination C1 + (e v : ℚ) * C2 + (e' v : ℚ) * C3
    · have A : ∀ l, co i (m + sg l e) (polarization u v r f) =
          ∑ j, (m j v : ℚ) * co i ((m - un j v 1 + un j u r) + sg l e) f
          + (e v : ℚ) * co i (m + sg l (e - Pi.single v 1 + Pi.single u r)) f := by
        intro l
        rw [co_pol, split_sum (fun M => co i M f)]
      simp_rw [A, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h4 e he]
      by_cases h : e v = 0
      · simp [h]
      · rw [h4 _ (le_trans he (Nat.add_le_add_right (shift_sum e u v r hr h) a))]; simp

end HookProof


namespace HookProof
variable {k n : ℕ}

lemma det_trace {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) :
    ∑ i, (A.updateRow i (B i)).det = ∑ c, (A.updateCol c (fun i => B i c)).det := by
  have h1 : ∀ i, (A.updateRow i (B i)).det = ∑ c, B i c * A.adjugate c i := by
    intro i
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h2 : ∀ c, (A.updateCol c (fun i => B i c)).det = ∑ i, B i c * A.adjugate c i := by
    intro c
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma det_mem_subalg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Subalgebra ℚ (Poly k n))
    (A : Matrix ι ι (Poly k n)) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

lemma row_op {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Subalgebra ℚ (Poly k n))
    (L : Poly k n → Poly k n) (hadd : ∀ p q, L (p + q) = L p + L q)
    (hL : ∀ p, ∀ q ∈ S, L (p * q) = L p * q)
    (A : Matrix ι ι (Poly k n)) (i : ι) (h : ∀ i' ≠ i, ∀ j, A i' j ∈ S) :
    L A.det = (A.updateRow i (fun j => L (A i j))).det := by
  have hadj : ∀ j, A.adjugate j i ∈ S := by
    intro j
    rw [Matrix.adjugate_apply]
    refine det_mem_subalg S _ fun i' j' => ?_
    by_cases hi : i' = i
    · subst hi
      rw [Matrix.updateRow_self]
      by_cases hj : j' = j
      · subst hj; simp [S.one_mem]
      · simp [hj, S.zero_mem]
    · rw [Matrix.updateRow_ne hi]; exact h _ hi _
  have h0 : L 0 = 0 := by have := hadd 0 0; simpa using this
  let L' : Poly k n →+ Poly k n := ⟨⟨L, h0⟩, hadd⟩
  have hsum : L (∑ j, A i j * A.adjugate j i) = ∑ j, L (A i j * A.adjugate j i) :=
    map_sum L' _ _
  rw [Matrix.det_eq_sum_mul_adjugate_row A i, hsum,
    Matrix.det_eq_sum_mul_adjugate_row (A.updateRow i _) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hL _ _ (hadj j), Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.adjugate_apply,
    Matrix.updateRow_idem]

/-- polynomials which do not involve the column `i` -/
noncomputable def S' (k : ℕ) {n : ℕ} (i : Fin n) : Subalgebra ℚ (Poly k n) :=
  supported ℚ {v : Var k n | Sum.elim (fun p => p.2) id v ≠ i}

lemma pderiv_S' (i : Fin n) (v : Var k n) (hv : Sum.elim (fun p => p.2) id v = i) (q : Poly k n)
    (hq : q ∈ S' k i) : pderiv v q = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  exact (mem_supported.mp hq h) hv

lemma pderiv_mul_S' (i : Fin n) (v : Var k n) (hv : Sum.elim (fun p => p.2) id v = i)
    (p q : Poly k n) (hq : q ∈ S' k i) : pderiv v (p * q) = pderiv v p * q := by
  rw [pderiv_mul, pderiv_S' i v hv q hq, mul_zero, add_zero]

lemma iter_mul_S' (i : Fin n) (v : Var k n) (hv : Sum.elim (fun p => p.2) id v = i) (r : ℕ)
    (p q : Poly k n) (hq : q ∈ S' k i) : (pderiv v)^[r] (p * q) = (pderiv v)^[r] p * q := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, pderiv_mul_S' i v hv _ _ hq,
      Function.iterate_succ_apply']

lemma iter_add (v : Var k n) (r : ℕ) (p q : Poly k n) :
    (pderiv v)^[r] (p + q) = (pderiv v)^[r] p + (pderiv v)^[r] q := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma iter_X_pow (v : Var k n) (r j : ℕ) :
    (pderiv v)^[r] ((X v : Poly k n) ^ j) = C ((j.descFactorial r : ℕ) : ℚ) * X v ^ (j - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_self,
      Nat.descFactorial_succ]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.sub_sub]
    push_cast
    simp only [map_mul, map_natCast]
    ring

/-- The bordered matrix: its row `0` is `(0, w_0, ..., w_(n-1))`, the others are `(theta_i, 1, x_i, x_i^2, ...)`. -/
noncomputable def bord (k n : ℕ) [NeZero k] (w : ℕ → ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly k n) :=
  Matrix.of (Fin.cons (Fin.cons 0 (fun j : Fin n => C (w j)))
    (fun i : Fin n => Fin.cons (X (Sum.inr i)) (fun j : Fin n => X (Sum.inl (0, i)) ^ (j : ℕ))))

variable [NeZero k]

@[simp] lemma bord_00 (w : ℕ → ℚ) : bord k n w 0 0 = 0 := rfl
@[simp] lemma bord_0s (w : ℕ → ℚ) (j : Fin n) : bord k n w 0 j.succ = C (w j) := rfl
@[simp] lemma bord_s0 (w : ℕ → ℚ) (i : Fin n) : bord k n w i.succ 0 = X (Sum.inr i) := rfl
@[simp] lemma bord_ss (w : ℕ → ℚ) (i j : Fin n) :
    bord k n w i.succ j.succ = X (Sum.inl (0, i)) ^ (j : ℕ) := rfl

lemma bord_mem (w : ℕ → ℚ) (i : Fin n) : ∀ i' ≠ i.succ, ∀ j, bord k n w i' j ∈ S' k i := by
  intro i' hi' j
  have hC : ∀ c : ℚ, (C c : Poly k n) ∈ S' k i := fun c => (S' k i).algebraMap_mem c
  have hX : ∀ v : Var k n, Sum.elim (fun p => p.2) id v ≠ i → (X v : Poly k n) ∈ S' k i :=
    fun v hv => (X_mem_supported).mpr hv
  refine Fin.cases ?_ (fun i'' => ?_) i' hi'
  · intro _
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [(S' k i).zero_mem]
    · simp only [bord_0s]; exact hC _
  · intro h
    have h' : i'' ≠ i := fun h' => h (by rw [h'])
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [bord_s0]; exact hX (Sum.inr i'') h'
    · simp only [bord_ss]; exact (S' k i).pow_mem (hX (Sum.inl (0, i'')) h') _

/-- the effect of the power sums of derivatives on the last row -/
def Nr (r : ℕ) (w : ℕ → ℚ) : ℕ → ℚ := fun j => (j.descFactorial r : ℚ) * w (j - r)

lemma power_bord (r : ℕ) (hr : 1 ≤ r) (w : ℕ → ℚ) :
    ∑ i : Fin n, (pderiv (Sum.inl ((0 : Fin k), i)))^[r] (bord k n w).det = - (bord k n (Nr r w)).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly k n) :=
    Matrix.of (Fin.cons (Fin.cons 0 (fun j : Fin n => C (Nr r w j)))
      (fun i : Fin n => fun j => (pderiv (Sum.inl ((0 : Fin k), i)))^[r] (bord k n w i.succ j)))
  have h1 : ∀ i : Fin n, (pderiv (Sum.inl ((0 : Fin k), i)))^[r] (bord k n w).det
      = ((bord k n w).updateRow i.succ (B i.succ)).det := by
    intro i
    exact row_op (S' k i) (fun p => (pderiv (Sum.inl ((0 : Fin k), i)))^[r] p)
      (iter_add _ r) (fun p q hq => iter_mul_S' i _ rfl r p q hq) _ _ (bord_mem w i)
  have h2 : (bord k n (Nr r w)).det = ((bord k n w).updateRow 0 (B 0)).det := by
    congr 1
    ext i j : 2
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Matrix.updateRow_self]
      refine Fin.cases rfl (fun j' => rfl) j
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i')]
      refine Fin.cases rfl (fun j' => rfl) j
  have h3 := det_trace (bord k n w) B
  rw [Fin.sum_univ_succ] at h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, eq_neg_iff_add_eq_zero, add_comm, h3]
  refine Finset.sum_eq_zero fun c _ => ?_
  refine Fin.cases ?_ (fun j => ?_) c
  · refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i => ?_
    rw [Matrix.updateCol_self]
    refine Fin.cases rfl (fun i' => ?_) i
    change (pderiv (Sum.inl ((0 : Fin k), i')))^[r] (X (Sum.inr i')) = 0
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply, pderiv_X_of_ne (by simp)]
    exact Function.iterate_fixed (map_zero _) _
  · have hB : ∀ i, B i j.succ = (((j : ℕ).descFactorial r : ℕ) : Poly k n) *
        (if h : r ≤ j then bord k n w i (Fin.succ ⟨j - r, by omega⟩) else 0) := by
      intro i
      by_cases h : r ≤ j
      · rw [dif_pos h]
        refine Fin.cases ?_ (fun i' => ?_) i
        · change C (Nr r w j) = _
          rw [bord_0s]; simp [Nr]
        · change (pderiv (Sum.inl ((0 : Fin k), i')))^[r] (X (Sum.inl (0, i')) ^ (j : ℕ)) = _
          rw [iter_X_pow, bord_ss]; simp
      · rw [dif_neg h, mul_zero]
        have h0 : (j : ℕ).descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        refine Fin.cases ?_ (fun i' => ?_) i
        · change C (Nr r w j) = _
          simp [Nr, h0]
        · change (pderiv (Sum.inl ((0 : Fin k), i')))^[r] (X (Sum.inl (0, i')) ^ (j : ℕ)) = _
          rw [iter_X_pow, h0]; simp
    by_cases h : r ≤ j
    · have h5 : (fun i => B i j.succ) = (((j : ℕ).descFactorial r : ℕ) : Poly k n) •
          (fun i => bord k n w i (Fin.succ ⟨j - r, by omega⟩)) := by
        funext i; rw [hB, dif_pos h]; rfl
      rw [h5, Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero, mul_zero]
      intro h'
      have := congrArg Fin.val h'
      simp at this; omega
    · refine Matrix.det_eq_zero_of_column_eq_zero j.succ fun i => ?_
      rw [Matrix.updateCol_self, hB, dif_neg h, mul_zero]

/-- the hook determinant is, up to sign, a bordered determinant -/
lemma hookDet_eq (a : ℕ) (ha : a < n) :
    (bord k n (Pi.single a 1)).det = (-1) ^ (a + 1) * hookDet k n a := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.succ ⟨a, ha⟩)]
  · simp only [bord_0s, Pi.single_eq_same, map_one, mul_one, Fin.val_succ]
    congr 1
    unfold hookDet
    congr 1
    ext i j : 2
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hj : j.val = 0
    · rw [if_pos hj]
      have : (Fin.succ (⟨a, ha⟩ : Fin n)).succAbove j = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [hj])]
        ext; simp [hj]
      rw [this, bord_s0]
    · rw [if_neg hj]
      by_cases hja : j.val ≤ a
      · rw [if_pos hja]
        have : (Fin.succ (⟨a, ha⟩ : Fin n)).succAbove j = Fin.succ ⟨j.val - 1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
          ext; simp; omega
        rw [this, bord_ss]
      · rw [if_neg hja]
        have : (Fin.succ (⟨a, ha⟩ : Fin n)).succAbove j = Fin.succ j := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
        rw [this, bord_ss]
  · intro j _ hj
    have : bord k n (Pi.single a 1) 0 j = 0 := by
      revert hj
      refine Fin.cases (fun _ => rfl) (fun j' hj => ?_) j
      have : (j' : ℕ) ≠ a := fun h => hj (by congr 1; ext; exact h)
      simp [this]
    rw [this]; simp
  · simp

lemma bord_zero (w : ℕ → ℚ) (hw : ∀ j < n, w j = 0) : (bord k n w).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
  refine Fin.cases rfl (fun j' => ?_) j
  simp [hw j' j'.2]

lemma bord_smul (c : ℚ) (w : ℕ → ℚ) : (bord k n (fun j => c * w j)).det = C c * (bord k n w).det := by
  have : bord k n (fun j => c * w j) = (bord k n w).updateRow 0 ((C c : Poly k n) • bord k n w 0) := by
    ext i j : 2
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Matrix.updateRow_self]
      refine Fin.cases (by simp) (fun j' => by simp) j
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i')]
      refine Fin.cases rfl (fun j' => rfl) j
  rw [this, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

lemma Nr_single (r a : ℕ) : Nr r (Pi.single a 1) =
    fun j => ((a + r).descFactorial r : ℚ) * (Pi.single (a + r) 1 : ℕ → ℚ) j := by
  funext j
  unfold Nr
  by_cases h : j = a + r
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, mul_zero]
    by_cases h2 : j - r = a
    · have : j < r := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr this]; simp
    · rw [Pi.single_eq_of_ne h2, mul_zero]

lemma Nr_Nr (r s : ℕ) (w : ℕ → ℚ) : Nr s (Nr r w) = Nr (r + s) w := by
  funext j
  unfold Nr
  rw [← mul_assoc, Nat.sub_sub, add_comm s r]
  congr 1
  have := @Nat.descFactorial_mul_descFactorial s (r + s) j (by omega)
  rw [Nat.add_sub_cancel] at this
  rw [← this]; push_cast; ring

end HookProof

namespace HookProof
variable {k n : ℕ} [NeZero k]

lemma dec_un (m : Mon k n) (j : Fin n) (u : Fin k) (h : m j u ≠ 0) :
    m = (m - un j u 1) + un j u 1 := by
  funext j' u'
  simp only [Pi.add_apply, Pi.sub_apply, un_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'; omega
  · simp

lemma bord_row (w : ℕ → ℚ) (u : Fin k) (hu : u ≠ 0) (i : Fin n) :
    pderiv (Sum.inl (u, i)) (bord k n w).det = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have hm : (bord k n w).det ∈ supported ℚ {v : Var k n | v ≠ Sum.inl (u, i)} := by
    refine det_mem_subalg _ _ fun a b => ?_
    refine Fin.cases ?_ (fun a => ?_) a
    · refine Fin.cases ?_ (fun b => ?_) b
      · rw [bord_00]; exact Subalgebra.zero_mem _
      · rw [bord_0s]; exact Subalgebra.algebraMap_mem _ _
    · refine Fin.cases ?_ (fun b => ?_) b
      · rw [bord_s0]; exact X_mem_supported.mpr (by simp)
      · rw [bord_ss]; exact Subalgebra.pow_mem _ (X_mem_supported.mpr (by simp [hu.symm])) _
  exact (mem_supported.mp hm h) rfl

lemma co_row (w : ℕ → ℚ) (i j : Fin n) (m : Mon k n) (u : Fin k) (hu : u ≠ 0) (h : m j u ≠ 0) :
    co i m (bord k n w).det = 0 := by
  rw [dec_un m j u h, ← co_pderiv, bord_row w u hu, map_zero]

/-- the part of a monomial without inert variables -/
noncomputable def xm (m : Mon k n) : Var k n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun p : Fin k × Fin n => m p.2 p.1) (fun _ => 0))

lemma mon_eq (i : Fin n) (m : Mon k n) : mon i m = xm m + Finsupp.single (Sum.inr i) 1 := by
  ext v
  rcases v with p | j
  · simp [xm]
  · simp [xm, Finsupp.single_apply, eq_comm]

lemma co_theta (i : Fin n) (m : Mon k n) (f : Poly k n) :
    co i m f = fac m * coeff (xm m) (pderiv (Sum.inr i) f) := by
  rw [co_def, coeff_pderiv, mon_eq]; simp [xm]

lemma bord_theta_x (w : ℕ → ℚ) (i : Fin n) :
    pderiv (Sum.inr i) (pderiv (Sum.inl ((0 : Fin k), i)) (bord k n w).det) = 0 := by
  have := row_op (S' k i) (fun p => pderiv (Sum.inr i) (pderiv (Sum.inl ((0 : Fin k), i)) p))
    (fun p q => by simp only [map_add])
    (fun p q hq => by
      change pderiv _ (pderiv _ _) = _
      rw [pderiv_mul_S' i _ rfl _ _ hq, pderiv_mul_S' i _ rfl _ _ hq]) _ _ (bord_mem w i)
  change pderiv _ (pderiv _ _) = _ at this
  rw [this]
  refine Matrix.det_eq_zero_of_row_eq_zero i.succ fun j => ?_
  rw [Matrix.updateRow_self]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [bord_s0]
    rw [pderiv_X_of_ne (by simp), map_zero]
  · simp only [bord_ss]
    have h := iter_X_pow (Sum.inl ((0 : Fin k), i)) 1 j
    simp only [Function.iterate_one] at h
    rw [h, pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_of_ne (by simp)]
    simp

lemma bord_theta (w : ℕ → ℚ) (hw : w 0 = 0) :
    ∑ i : Fin n, pderiv (Sum.inr i) (bord k n w).det = 0 := by
  rcases n with _ | n
  · simp
  let B : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) (Poly k (n + 1)) :=
    Matrix.of (Fin.cons (fun _ => 0)
      (fun i : Fin (n + 1) => fun j => pderiv (Sum.inr i) (bord k (n + 1) w i.succ j)))
  have h1 : ∀ i : Fin (n + 1), pderiv (Sum.inr i) (bord k (n + 1) w).det
      = ((bord k (n + 1) w).updateRow i.succ (B i.succ)).det := by
    intro i
    exact row_op (S' k i) (fun p => pderiv (Sum.inr i) p)
      (fun p q => map_add _ p q) (fun p q hq => pderiv_mul_S' i _ rfl p q hq) _ _ (bord_mem w i)
  have h2 : ((bord k (n + 1) w).updateRow 0 (B 0)).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
    rw [Matrix.updateRow_self]; rfl
  have h3 := det_trace (bord k (n + 1) w) B
  rw [Fin.sum_univ_succ, h2, zero_add] at h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, h3]
  refine Finset.sum_eq_zero fun c _ => ?_
  refine Fin.cases ?_ (fun j => ?_) c
  · have : (fun i => B i 0) = fun i => bord k (n + 1) w i (Fin.succ 0) := by
      funext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [bord_0s]; change (0 : Poly k (n + 1)) = C (w ((0 : Fin (n + 1)) : ℕ))
        simp [hw]
      · rw [bord_ss]; change pderiv (Sum.inr i') (X (Sum.inr i')) = _
        simp
    rw [this]
    exact Matrix.det_updateCol_eq_zero (Fin.succ_ne_zero 0)
  · refine Matrix.det_eq_zero_of_column_eq_zero j.succ fun i => ?_
    rw [Matrix.updateCol_self]
    refine Fin.cases rfl (fun i' => ?_) i
    change pderiv (Sum.inr i') (X (Sum.inl (0, i')) ^ (j : ℕ)) = 0
    rw [Derivation.leibniz_pow, pderiv_X_of_ne (by simp)]; simp

lemma sg_single (l : Fin n) (e : Fin k → ℕ) (h : ∀ u ≠ 0, e u = 0) : sg l e = un l 0 (e 0) := by
  funext j' u'
  rw [sg_apply, un_apply]
  by_cases hj : j' = l
  · by_cases hu : u' = 0
    · simp [hj, hu]
    · simp [hj, hu, h u' hu]
  · simp [hj]

lemma power_co (w : ℕ → ℚ) (r : ℕ) (hr : 1 ≤ r) (i : Fin n) (m : Mon k n) :
    ∑ l, co i (m + un l 0 r) (bord k n w).det = - co i m (bord k n (Nr r w)).det := by
  simp_rw [← co_iter]
  rw [← map_sum, power_bord r hr, map_neg]

lemma bord_good (a : ℕ) (ha1 : 1 ≤ a) (ha : a < n) : Good a (bord k n (Pi.single a 1)).det := by
  refine ⟨fun i m hm => ?_, fun m => ?_, fun e e' he he' i m => ?_, fun e he i m => ?_⟩
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp hm
    by_cases h0 : u = 0
    · subst h0
      rw [dec_un m i 0 hu, ← co_pderiv, co_theta, bord_theta_x]; simp
    · exact co_row _ i i m u h0 hu
  · simp_rw [co_theta]
    rw [← Finset.mul_sum, ← coeff_sum, bord_theta _ (Pi.single_eq_of_ne (by omega) _)]; simp
  · by_cases h : ∀ u ≠ 0, e u = 0
    · by_cases h' : ∀ u ≠ 0, e' u = 0
      · have h'' : ∀ u ≠ 0, (e + e') u = 0 := fun u hu => by simp [h u hu, h' u hu]
        have h1 : 1 ≤ e 0 := by
          by_contra hc; apply he; funext u
          by_cases hu : u = 0
          · subst hu; simp; omega
          · exact h u hu
        have h2 : 1 ≤ e' 0 := by
          by_contra hc; apply he'; funext u
          by_cases hu : u = 0
          · subst hu; simp; omega
          · exact h' u hu
        simp_rw [sg_single _ e h, sg_single _ e' h', sg_single _ _ h'']
        simp_rw [power_co _ (e' 0) h2, Finset.sum_neg_distrib, power_co _ (e 0) h1]
        rw [power_co _ _ (by simp; omega), Nr_Nr, Pi.add_apply, add_comm (e' 0)]; simp
      · push Not at h'
        obtain ⟨u, hu, hu'⟩ := h'
        have A : ∀ l l', co i (m + sg l e + sg l' e') (bord k n (Pi.single a 1)).det = 0 := fun l l' =>
          co_row _ i l' _ u hu (by simp [sg_apply, hu'])
        have B : ∀ l, co i (m + sg l (e + e')) (bord k n (Pi.single a 1)).det = 0 := fun l =>
          co_row _ i l _ u hu (by simp [sg_apply, hu'])
        simp [A, B]
    · push Not at h
      obtain ⟨u, hu, hu'⟩ := h
      have A : ∀ l l', co i (m + sg l e + sg l' e') (bord k n (Pi.single a 1)).det = 0 := fun l l' =>
        co_row _ i l _ u hu (by simp [sg_apply, hu'])
      have B : ∀ l, co i (m + sg l (e + e')) (bord k n (Pi.single a 1)).det = 0 := fun l =>
        co_row _ i l _ u hu (by simp [sg_apply, hu'])
      simp [A, B]
  · by_cases h : ∀ u ≠ 0, e u = 0
    · have hs : ∑ u, e u = e 0 := Finset.sum_eq_single 0 (fun u _ hu => h u hu) (by simp)
      rw [hs] at he
      simp_rw [sg_single _ e h]
      rw [power_co _ _ (by omega), bord_zero, map_zero, neg_zero]
      intro j hj
      rw [Nr_single]; simp only
      rw [Pi.single_eq_of_ne (by omega), mul_zero]
    · push Not at h
      obtain ⟨u, hu, hu'⟩ := h
      exact Finset.sum_eq_zero fun l _ => co_row _ i l _ u hu (by simp [sg_apply, hu'])

lemma hookDet_eq' (a : ℕ) (ha : a < n) :
    hookDet k n a = ((-1 : ℚ) ^ (a + 1)) • (bord k n (Pi.single a 1)).det := by
  rw [hookDet_eq a ha, smul_eq_C_mul, ← mul_assoc]
  simp only [map_pow, map_neg, map_one]
  rw [← mul_pow]; simp

/-! ### degrees -/

/-- degree in the inert variables -/
def wth : Var k n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma det_hom {M ι : Type*} [AddCommMonoid M] [Fintype ι] [DecidableEq ι] (w : Var k n → M)
    (A : Matrix ι ι (Poly k n)) (δ : ι → M) (h : ∀ i j, IsWeightedHomogeneous w (A i j) (δ j)) :
    IsWeightedHomogeneous w A.det (∑ j, δ j) := by
  rw [Matrix.det_apply, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => h _ _

lemma hookDet_wth (a : ℕ) (ha : a < n) : IsWeightedHomogeneous wth (hookDet k n a) 1 := by
  have h := det_hom (k := k) (n := n) wth (Matrix.of fun i j : Fin n =>
    if j.val = 0 then (X (Sum.inr i) : Poly k n)
    else X (Sum.inl (0, i)) ^ (if j.val ≤ a then j.val - 1 else j.val))
    (fun j => if j.val = 0 then 1 else 0) (by
      intro i j
      simp only [Matrix.of_apply]
      split_ifs with h
      · exact isWeightedHomogeneous_X ℚ wth (Sum.inr i)
      all_goals
        have := (isWeightedHomogeneous_X ℚ (wth (k := k) (n := n)) (Sum.inl (0, i))).pow
          (if j.val ≤ a then j.val - 1 else j.val)
        simpa [wth, *] using this)
  have hs : ∑ j : Fin n, (if j.val = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]; intro h; apply hb; ext; exact h
    · simp
  rw [hs] at h; exact h

lemma hookDet_hom (a : ℕ) : ∃ t, IsWeightedHomogeneous multidegree (hookDet k n a) t := by
  refine ⟨_, det_hom (k := k) (n := n) multidegree _
    (fun j => if j.val = 0 then 0 else (if j.val ≤ a then j.val - 1 else j.val) • Pi.single 0 1) ?_⟩
  intro i j
  simp only [Matrix.of_apply]
  by_cases h : j.val = 0
  · rw [if_pos h, if_pos h]; exact isWeightedHomogeneous_X ℚ multidegree (Sum.inr i)
  · rw [if_neg h, if_neg h]
    exact (isWeightedHomogeneous_X ℚ (multidegree (k := k) (n := n)) (Sum.inl (0, i))).pow _

lemma hom_pderiv {M : Type*} [AddCancelCommMonoid M] (w : Var k n → M) (v : Var k n)
    (f : Poly k n) (t : M) (h : IsWeightedHomogeneous w f (t + w v)) :
    IsWeightedHomogeneous w (pderiv v f) t := by
  intro s hs
  rw [coeff_pderiv] at hs
  have := h (left_ne_zero_of_mul hs)
  rw [map_add, Finsupp.weight_single, one_smul] at this
  exact add_right_cancel this

lemma hom_pderiv' (v : Var k n) (f : Poly k n) (h : ∃ t, IsWeightedHomogeneous multidegree f t) :
    ∃ t, IsWeightedHomogeneous multidegree (pderiv v f) t := by
  obtain ⟨t, h⟩ := h
  by_cases h0 : pderiv v f = 0
  · exact ⟨0, by rw [h0]; exact isWeightedHomogeneous_zero _ _ _⟩
  · obtain ⟨s, hs⟩ := ne_zero_iff.mp h0
    rw [coeff_pderiv] at hs
    have := h (left_ne_zero_of_mul hs)
    rw [map_add, Finsupp.weight_single, one_smul] at this
    exact ⟨_, hom_pderiv _ v f _ (by rw [this]; exact h)⟩

lemma wth_closed : IsClosedSpace (weightedHomogeneousSubmodule ℚ (wth (k := k) (n := n)) 1) := by
  have h1 : ∀ (u : Fin k) (i : Fin n), ∀ f ∈ weightedHomogeneousSubmodule ℚ (wth (k := k) (n := n)) 1,
      pderiv (Sum.inl (u, i)) f ∈ weightedHomogeneousSubmodule ℚ (wth (k := k) (n := n)) 1 :=
    fun u i f hf => hom_pderiv wth (Sum.inl (u, i)) f 1 hf
  refine ⟨h1, fun u v r _ f hf => ?_⟩
  refine Submodule.sum_mem _ fun i _ => ?_
  have h2 : (pderiv (Sum.inl (u, i)))^[r] f ∈ weightedHomogeneousSubmodule ℚ (wth (k := k) (n := n)) 1 := by
    clear * - h1 hf
    induction r with
    | zero => exact hf
    | succ r ih => rw [Function.iterate_succ_apply']; exact h1 _ _ _ ih
  have := (isWeightedHomogeneous_X ℚ (wth (k := k) (n := n)) (Sum.inl (v, i))).mul h2
  simpa [wth] using this

/-! ### the modules -/

lemma module_le (a : ℕ) (N : Submodule ℚ (Poly k n)) (hD : a < n → hookDet k n a ∈ N)
    (hN : IsClosedSpace N) : hookModule k n a ≤ N := by
  unfold hookModule
  split_ifs with h
  · exact sInf_le ⟨hD h, hN⟩
  · exact bot_le

lemma det_mem_module (a : ℕ) (ha : a < n) : hookDet k n a ∈ hookModule k n a := by
  unfold hookModule
  rw [if_pos ha, Submodule.mem_sInf]
  exact fun N hN => hN.1

lemma module_closed (a : ℕ) : IsClosedSpace (hookModule k n a) := by
  unfold hookModule
  split_ifs with h
  · refine ⟨fun u i f hf => ?_, fun u v r hr f hf => ?_⟩
    · rw [Submodule.mem_sInf] at hf ⊢
      exact fun N hN => hN.2.1 u i f (hf N hN)
    · rw [Submodule.mem_sInf] at hf ⊢
      exact fun N hN => hN.2.2 u v r hr f (hf N hN)
  · refine ⟨fun u i f hf => ?_, fun u v r hr f hf => ?_⟩
    · rw [Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
    · rw [Submodule.mem_bot] at hf ⊢; rw [hf]
      unfold polarization
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Function.iterate_fixed (map_zero _), mul_zero]

lemma module_wth (a : ℕ) :
    hookModule k n a ≤ weightedHomogeneousSubmodule ℚ (wth (k := k) (n := n)) 1 :=
  module_le a _ (fun h => hookDet_wth a h) wth_closed

lemma module_good (a : ℕ) (ha : 1 ≤ a) : hookModule k n a ≤ goodSub k n a :=
  module_le a _ (fun h => by
    rw [hookDet_eq' a h]; exact Submodule.smul_mem _ _ (bord_good a ha h)) (goodSub_closed a)

lemma weight_wth (s : Var k n →₀ ℕ) : Finsupp.weight wth s = ∑ i, s (Sum.inr i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [wth]

lemma eq_zero_of_co (f : Poly k n) (hf : IsWeightedHomogeneous wth f 1)
    (h : ∀ i m, co i m f = 0) : f = 0 := by
  ext s
  rw [coeff_zero]
  by_contra hs
  have h1 := hf hs
  rw [weight_wth] at h1
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, s (Sum.inr i) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => s (Sum.inr i)) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, s (Sum.inr j) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h3
  have h4 : s = mon i (fun j u => s (Sum.inl (u, j))) := by
    ext v
    rcases v with p | j
    · rfl
    · rw [mon_inr]
      split_ifs with hj
      · subst hj; omega
      · exact h3 j (by simp [hj])
  have := h i (fun j u => s (Sum.inl (u, j)))
  rw [co_def, ← h4] at this
  exact hs ((mul_eq_zero.mp this).resolve_left (fac_ne _))

end HookProof

namespace HookProof
variable {k n : ℕ}

lemma sq_trick {ι : Type*} [Fintype ι] (F : ι → ℚ) (c : ℚ) (hs : ∑ i, F i = 0) (i : ι)
    (hi : F i = c) (h : ∀ i, F i = 0 ∨ F i = c) : c = 0 := by
  have h1 : ∑ i, c * F i = 0 := by rw [← Finset.mul_sum, hs, mul_zero]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
    rcases h i with h | h <;> rw [h]
    · simp
    · exact mul_self_nonneg c)).mp h1 i (Finset.mem_univ i)
  rw [hi] at h2; exact mul_self_eq_zero.mp h2

lemma sum_sg (l : Fin n) (e : Fin k → ℕ) : ∑ j, sg l e j = e := by
  unfold sg; simp

lemma harm (i0 : Fin n) (φ : Mon k n → ℚ) (h1 : ∀ m, m i0 ≠ 0 → φ m = 0)
    (hs : ∀ σ : Equiv.Perm (Fin n), σ i0 = i0 → ∀ m, φ (fun j => m (σ j)) = φ m)
    (hp : ∀ e : Fin k → ℕ, e ≠ 0 → ∀ m, ∑ l, φ (m + sg l e) = 0) :
    ∀ t, ∀ m : Mon k n, (Finset.univ.filter fun j => m j ≠ 0).card = t → m ≠ 0 → φ m = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro m ht hm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  by_cases h0 : m i0 = 0
  swap
  · exact h1 m h0
  have hji : j ≠ i0 := by rintro rfl; exact hj h0
  obtain ⟨m', hm'0, hm'1⟩ : ∃ m' : Mon k n, m' j = 0 ∧ ∀ x ≠ j, m' x = m x :=
    ⟨Function.update m j 0, by simp, fun x hx => by simp [hx]⟩
  have hm' : m = m' + sg j (m j) := by
    funext x
    by_cases hx : x = j
    · subst hx; simp [sg, hm'0]
    · simp [sg, hx, hm'1 x hx]
  refine sq_trick (fun l => φ (m' + sg l (m j))) _ (hp _ hj m') j (by rw [← hm']) fun l => ?_
  by_cases hl : l = i0
  · left; apply h1; subst hl
    intro h
    apply hj
    have : m' l + sg l (m j) l = 0 := h
    have h3 := (add_eq_zero.mp this).2
    simpa [sg] using h3
  by_cases hl2 : m' l = 0
  · right
    have h3 : (fun x => (m' + sg j (m j)) (Equiv.swap l j x)) = m' + sg l (m j) := by
      funext x
      simp only [Pi.add_apply]
      by_cases hx : x = l
      · subst hx; rw [Equiv.swap_apply_left, hm'0, hl2]; simp [sg]
      · by_cases hx2 : x = j
        · subst hx2; rw [Equiv.swap_apply_right, hm'0, hl2]; simp [sg, hx, Ne.symm hx]
        · rw [Equiv.swap_apply_of_ne_of_ne hx hx2]; simp [sg, hx, hx2]
    try simp only
    rw [← h3, hs (Equiv.swap l j) (Equiv.swap_apply_of_ne_of_ne (Ne.symm hl) hji.symm), ← hm']
  · left
    have hlj : l ≠ j := by rintro rfl; exact hl2 hm'0
    refine ih _ ?_ _ rfl ?_
    · rw [← ht]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, by simpa using hj, by simp [sg, hm'0, Ne.symm hlj]⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hx ⊢
        by_cases hxl : x = l
        · subst hxl; rw [← hm'1 x hlj]; exact hl2
        · have hxj : x ≠ j := by rintro rfl; apply hx; simp [sg, hm'0, hxl]
          rw [← hm'1 x hxj]; intro h; apply hx; simp [sg, h, hxl]
    · intro h
      apply hl2
      have := congrFun h l
      exact (add_eq_zero.mp this).1

lemma funU (i0 : Fin n) : ∀ N : ℕ, ∀ (d : Fin k → ℕ) (φ : Mon k n → ℚ), ∑ u, d u = N →
    (∀ m, m i0 ≠ 0 → φ m = 0) →
    (∀ σ : Equiv.Perm (Fin n), σ i0 = i0 → ∀ m, φ (fun j => m (σ j)) = φ m) →
    (∀ e e' : Fin k → ℕ, e ≠ 0 → e' ≠ 0 → ∀ m,
      ∑ l, ∑ l', φ (m + sg l e + sg l' e') + ∑ l, φ (m + sg l (e + e')) = 0) →
    (∀ m, φ m ≠ 0 → ∑ j, m j = d) → (∑ l, φ (sg l d) = 0) → ∀ m, φ m = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro d φ hN h1 hs h3 hd hl
  have key : ∀ e : Fin k → ℕ, e ≠ 0 → ∀ m, ∑ l, φ (m + sg l e) = 0 := by
    intro e he
    by_cases hed : e ≤ d
    · have hde : d = (d - e) + e := by funext u; have h7 : e u ≤ d u := hed u; simp; omega
      refine ih (∑ u, (d - e) u) ?_ (d - e) (fun m => ∑ l, φ (m + sg l e)) rfl ?_ ?_ ?_ ?_ ?_
      · obtain ⟨u, hu⟩ := Function.ne_iff.mp he
        rw [← hN]
        refine Finset.sum_lt_sum (fun u _ => by simp) ⟨u, Finset.mem_univ u, ?_⟩
        have h7 : e u ≤ d u := hed u
        simp only [Pi.sub_apply, Pi.zero_apply] at hu ⊢; omega
      · intro m hm
        refine Finset.sum_eq_zero fun l _ => h1 _ ?_
        intro h
        exact hm (add_eq_zero.mp h).1
      · intro σ hσ m
        try simp only
        rw [← Equiv.sum_comp σ (fun l => φ (m + sg l e))]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hs σ hσ (m + sg (σ l) e)]
        congr 1
        funext j
        simp only [Pi.add_apply]
        congr 1
        funext u
        rw [sg_apply, sg_apply]
        simp
      · intro e1 e2 he1 he2 m
        try simp only
        have A : ∀ l, _ := fun l => h3 e1 e2 he1 he2 (m + sg l e)
        have B := Finset.sum_congr rfl (fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) => A l)
        rw [Finset.sum_const_zero, Finset.sum_add_distrib] at B
        rw [← B]
        congr 1
        · rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by congr 1; abel
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by congr 1; abel
      · intro m hm
        obtain ⟨l, -, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        have h5 := hd _ hl'
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_sg] at h5
        rw [← h5]; simp
      · try simp only
        by_cases h0 : d - e = 0
        · rw [h0] at hde ⊢
          rw [zero_add] at hde
          have : ∀ l : Fin n, (sg l 0 : Mon k n) = 0 := fun l => by simp [sg]
          simp only [this, zero_add]
          rw [← hde, hl]; simp
        · have h5 := h3 (d - e) e h0 he 0
          simp only [zero_add] at h5
          rw [← hde, hl, add_zero] at h5
          exact h5
    · intro m
      refine Finset.sum_eq_zero fun l _ => ?_
      by_contra h
      have h5 := hd _ h
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_sg] at h5
      apply hed
      rw [← h5]; intro u; simp
  intro m
  by_cases hm : m = 0
  · subst hm
    by_contra h
    have h5 := hd _ h
    simp only [Pi.zero_apply, Finset.sum_const_zero] at h5
    have : ∀ l : Fin n, (sg l d : Mon k n) = 0 := fun l => by simp [sg, ← h5]
    simp only [this] at hl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
    have hn : (n : ℚ) ≠ 0 := by have := i0.2; exact_mod_cast (by omega : n ≠ 0)
    exact h ((mul_eq_zero.mp hl).resolve_left hn)
  · exact harm i0 φ h1 hs key _ m rfl hm

/-! ### the action -/

lemma act_X (σ : Equiv.Perm (Fin n)) (v : Var k n) :
    act σ (X v) = X (Sum.map (Prod.map id σ) σ v) := rename_X _ _

lemma act_mul' (σ : Equiv.Perm (Fin n)) (f g : Poly k n) : act σ (f * g) = act σ f * act σ g :=
  map_mul (rename (Sum.map (Prod.map id σ) σ)) f g

lemma act_act (σ τ : Equiv.Perm (Fin n)) (f : Poly k n) : act σ (act τ f) = act (σ * τ) f := by
  change rename _ (rename _ f) = rename _ f
  rw [rename_rename]
  congr 2
  funext v
  rcases v with ⟨u, j⟩ | j <;> rfl

lemma act_one (f : Poly k n) : act 1 f = f := by
  change rename _ f = f
  have : (Sum.map (Prod.map id (1 : Equiv.Perm (Fin n))) (1 : Equiv.Perm (Fin n)) : Var k n → Var k n) = id := by
    funext v
    rcases v with ⟨u, j⟩ | j <;> rfl
  rw [this, rename_id]; rfl

lemma map_inj (σ : Equiv.Perm (Fin n)) :
    Function.Injective (Sum.map (Prod.map id σ) σ : Var k n → Var k n) :=
  Sum.map_injective.mpr ⟨Function.injective_id.prodMap σ.injective, σ.injective⟩

lemma act_co (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : Mon k n) (f : Poly k n) :
    co i m (act σ f) = co (σ.symm i) (fun j => m (σ j)) f := by
  have h1 : mon i m = Finsupp.mapDomain (Sum.map (Prod.map id σ) σ)
      (mon (σ.symm i) (fun j => m (σ j))) := by
    have he : (Sum.map (Prod.map id σ) σ : Var k n → Var k n) =
        (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) σ) σ) := by
      funext v; rcases v with ⟨u, j⟩ | j <;> rfl
    rw [he]
    ext v
    rw [Finsupp.mapDomain_equiv_apply]
    rcases v with ⟨u, j⟩ | j
    · simp
    · simp
  have h2 : fac (fun j => m (σ j)) = fac m := by
    unfold fac
    exact Equiv.prod_comp (Equiv.prodCongr (Equiv.refl (Fin k)) σ)
      (fun p : Fin k × Fin n => ((m p.2 p.1).factorial : ℚ))
  rw [co_def, co_def, h1, h2]
  congr 1
  exact coeff_rename_mapDomain _ (map_inj σ) _ _

lemma act_pderiv (σ : Equiv.Perm (Fin n)) (u : Fin k) (i : Fin n) (f : Poly k n) :
    act σ (pderiv (Sum.inl (u, i)) f) = pderiv (Sum.inl (u, σ i)) (act σ f) :=
  (pderiv_rename (map_inj σ) (Sum.inl (u, i)) f).symm

lemma act_iter (σ : Equiv.Perm (Fin n)) (u : Fin k) (i : Fin n) (r : ℕ) (f : Poly k n) :
    act σ ((pderiv (Sum.inl (u, i)))^[r] f) = (pderiv (Sum.inl (u, σ i)))^[r] (act σ f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', act_pderiv, ih, Function.iterate_succ_apply']

lemma act_pol (σ : Equiv.Perm (Fin n)) (u v : Fin k) (r : ℕ) (f : Poly k n) :
    act σ (polarization u v r f) = polarization u v r (act σ f) := by
  unfold polarization
  rw [map_sum, ← Equiv.sum_comp σ
    (fun i => X (Sum.inl (v, i)) * (pderiv (Sum.inl (u, i)))^[r] (act σ f))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_mul', act_X, act_iter]
  simp only [Sum.map_inl, Prod.map_apply, id]

variable [NeZero k]

lemma act_det (σ : Equiv.Perm (Fin n)) (a : ℕ) :
    act σ (hookDet k n a) = ((Equiv.Perm.sign σ : ℤ) : Poly k n) * hookDet k n a := by
  unfold hookDet
  rw [← Matrix.det_permute]
  change rename _ (Matrix.det _) = _
  rw [AlgHom.map_det]
  congr 1
  ext i j : 2
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  split_ifs <;> simp

lemma module_act (σ : Equiv.Perm (Fin n)) (a : ℕ) : ∀ f ∈ hookModule k n a, act σ f ∈ hookModule k n a := by
  have hc := module_closed (k := k) (n := n) a
  have := module_le a ((hookModule k n a).comap (act σ)) (fun ha => by
    rw [Submodule.mem_comap, act_det, ← zsmul_eq_mul]
    exact zsmul_mem (det_mem_module a ha) _) ⟨fun u i f hf => by
      rw [Submodule.mem_comap] at hf ⊢; rw [act_pderiv]; exact hc.1 _ _ _ hf,
      fun u v r hr f hf => by
      rw [Submodule.mem_comap] at hf ⊢; rw [act_pol]; exact hc.2 _ _ _ hr _ hf⟩
  exact this

lemma hom_act (σ : Equiv.Perm (Fin n)) (f : Poly k n) (d : Fin k → ℕ)
    (h : IsWeightedHomogeneous multidegree f d) : IsWeightedHomogeneous multidegree (act σ f) d := by
  intro s hs
  obtain ⟨t, rfl, ht⟩ := coeff_rename_ne_zero _ _ _ hs
  rw [← h ht, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
  refine Finsupp.sum_congr fun v _ => ?_
  rcases v with ⟨u, j⟩ | j <;> rfl

lemma piece_act (a : ℕ) (d : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ f ∈ hookPiece k n a d, act σ f ∈ hookPiece k n a d :=
  fun f hf => ⟨module_act σ a f hf.1, hom_act σ f d hf.2⟩

lemma weight_mon (i : Fin n) (m : Mon k n) : Finsupp.weight multidegree (mon i m) = ∑ j, m j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type,
    Fintype.sum_prod_type_right]
  funext u
  simp [multidegree, Finset.sum_apply, Pi.single_apply]

lemma deg_of_co (f : Poly k n) (d : Fin k → ℕ) (h : IsWeightedHomogeneous multidegree f d)
    (i : Fin n) (m : Mon k n) (hc : co i m f ≠ 0) : ∑ j, m j = d := by
  rw [← weight_mon i m]
  exact h (right_ne_zero_of_mul hc)

/-! ### upper bound -/

lemma co_inv (f : Poly k n) (σ : Equiv.Perm (Fin n)) (h : act σ f = f) (i : Fin n) (m : Mon k n) :
    co i m f = co (σ.symm i) (fun j => m (σ j)) f := by
  conv_lhs => rw [← h]
  exact act_co σ i m f

lemma co_swap (f : Poly k n) (i i' : Fin n) (h : act (Equiv.swap i i') f = f) (m : Mon k n)
    (hi : m i = 0) (hi' : m i' = 0) : co i' m f = co i m f := by
  rw [co_inv f _ h i' m]
  congr 2
  · simp
  · funext j
    by_cases h1 : j = i
    · subst h1; rw [Equiv.swap_apply_left, hi, hi']
    · by_cases h2 : j = i'
      · subst h2; rw [Equiv.swap_apply_right, hi, hi']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma inv_zero (a : ℕ) (ha : 1 ≤ a) (f : Poly k n) (hf : f ∈ hookModule k n a)
    (h : ∀ σ, act σ f = f) : f = 0 := by
  obtain ⟨g1, g2, -, -⟩ := module_good a ha hf
  refine eq_zero_of_co f (module_wth a hf) fun i m => ?_
  by_cases hi : m i = 0
  · refine sq_trick (fun i' => co i' m f) _ (g2 m) i rfl fun i' => ?_
    by_cases hi' : m i' = 0
    · right; exact co_swap f i i' (h _) m hi hi'
    · left; exact g1 i' m hi'
  · exact g1 i m hi

lemma stab_zero (a : ℕ) (ha : 1 ≤ a) (f : Poly k n) (hf : f ∈ hookModule k n a) (i0 : Fin n)
    (h : ∀ σ : Equiv.Perm (Fin n), σ i0 = i0 → act σ f = f) (h0 : ∀ m, co i0 m f = 0) : f = 0 := by
  obtain ⟨g1, g2, -, -⟩ := module_good a ha hf
  refine eq_zero_of_co f (module_wth a hf) fun i m => ?_
  by_cases hi0 : i = i0
  · rw [hi0]; exact h0 m
  by_cases hi : m i = 0
  · refine sq_trick (fun i' => co i' m f) _ (g2 m) i rfl fun i' => ?_
    by_cases hi0' : i' = i0
    · left; rw [hi0']; exact h0 m
    by_cases hi' : m i' = 0
    · right; exact co_swap f i i' (h _ (Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (Ne.symm hi0'))) m hi hi'
    · left; exact g1 i' m hi'
  · exact g1 i m hi

lemma upper (a : ℕ) (ha : 1 ≤ a) (d : Fin k → ℕ) (f : Poly k n) (hf : f ∈ hookPiece k n a d) (i0 : Fin n)
    (h : ∀ σ : Equiv.Perm (Fin n), σ i0 = i0 → act σ f = f) (hl : ∑ l, co i0 (sg l d) f = 0) : f = 0 := by
  obtain ⟨g1, g2, g3, -⟩ := module_good a ha hf.1
  refine stab_zero a ha f hf.1 i0 h ?_
  refine funU i0 _ d (fun m => co i0 m f) rfl (g1 i0) ?_ (fun e e' he he' m => g3 e e' he he' i0 m)
    (fun m hm => deg_of_co f d hf.2 i0 m hm) hl
  intro σ hσ m
  try simp only
  rw [co_inv f σ (h σ hσ) i0 m, show σ.symm i0 = i0 by rw [Equiv.symm_apply_eq, hσ]]

lemma upper0 (a : ℕ) (ha : 1 ≤ a) (d : Fin k → ℕ) (f : Poly k n) (hf : f ∈ hookModule k n a) (i0 : Fin n)
    (hd : n ≤ ∑ u, d u + a) : ∑ l, co i0 (sg l d) f = 0 := by
  have := (module_good a ha hf).2.2.2 d hd i0 0
  simpa using this

/-! ### lower bound -/

lemma shift_exists (a : ℕ) : ∀ N : ℕ, ∀ m0 : Mon k n, ∑ j, ∑ u, m0 j u = N → ∀ f ∈ hookModule k n a,
    (∃ t, IsWeightedHomogeneous multidegree f t) →
    ∃ g ∈ hookModule k n a, (∃ t, IsWeightedHomogeneous multidegree g t) ∧
      ∀ i m, co i m g = co i (m + m0) f := by
  intro N
  induction N with
  | zero =>
    intro m0 h0 f hf ht
    have : m0 = 0 := by
      funext j u
      have h1 := (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
      exact (Finset.sum_eq_zero_iff.mp h1) u (Finset.mem_univ u)
    exact ⟨f, hf, ht, fun i m => by rw [this, add_zero]⟩
  | succ N ih =>
    intro m0 h0 f hf ht
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h0]; omega : ∑ j, ∑ u, m0 j u ≠ 0)
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hm := dec_un m0 j u hu
    have hs : ∑ j', ∑ u', (un j u 1 : Mon k n) j' u' = 1 := by
      simp only [un_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have h1 : ∑ j', ∑ u', (m0 - un j u 1) j' u' = N := by
      have h2 := h0
      rw [hm] at h2
      simp only [Pi.add_apply, Finset.sum_add_distrib] at h2
      rw [hs] at h2
      exact Nat.succ_injective h2
    obtain ⟨g, hg, hgt, hgc⟩ := ih _ h1 (pderiv (Sum.inl (u, j)) f) ((module_closed a).1 u j f hf)
      (hom_pderiv' _ f ht)
    exact ⟨g, hg, hgt, fun i m => by rw [hgc, co_pderiv, add_assoc, ← hm]⟩

lemma bord_eq_smul (a : ℕ) (ha : a < n) :
    (bord k n (Pi.single a 1)).det = ((-1 : ℚ) ^ (a + 1)) • hookDet k n a := by
  rw [hookDet_eq' a ha, smul_smul, ← mul_pow]; simp

lemma Nr_bord (r a : ℕ) : (bord k n (Nr r (Pi.single a 1))).det =
    (((a + r).descFactorial r : ℕ) : ℚ) • (bord k n (Pi.single (a + r) 1)).det := by
  rw [Nr_single, bord_smul, smul_eq_C_mul]

lemma iter_mem (a : ℕ) (u : Fin k) (i : Fin n) (r : ℕ) (f : Poly k n) (hf : f ∈ hookModule k n a) :
    (pderiv (Sum.inl (u, i)))^[r] f ∈ hookModule k n a := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact (module_closed a).1 _ _ _ ih

lemma bord_mem_module (a r : ℕ) (ha : a + r < n) :
    (bord k n (Pi.single (a + r) 1)).det ∈ hookModule k n a := by
  have h0 : (bord k n (Pi.single a 1)).det ∈ hookModule k n a := by
    rw [bord_eq_smul a (by omega)]; exact Submodule.smul_mem _ _ (det_mem_module a (by omega))
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact h0
  · have h1 := power_bord (k := k) (n := n) r hr (Pi.single a 1)
    have h2 : ∑ i : Fin n, (pderiv (Sum.inl ((0 : Fin k), i)))^[r] (bord k n (Pi.single a 1)).det
        ∈ hookModule k n a := Submodule.sum_mem _ fun i _ => iter_mem a 0 i r _ h0
    rw [h1, Submodule.neg_mem_iff, Nr_bord] at h2
    have hc : (((a + r).descFactorial r : ℕ) : ℚ) ≠ 0 := by
      have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ (a + r < r))
      exact_mod_cast this
    exact (Submodule.smul_mem_iff _ hc).mp h2

lemma bord_hom (a : ℕ) (ha : a < n) : ∃ t, IsWeightedHomogeneous multidegree
    (bord k n (Pi.single a 1)).det t := by
  obtain ⟨t, ht⟩ := hookDet_hom (k := k) (n := n) a
  refine ⟨t, ?_⟩
  rw [bord_eq_smul a ha]
  exact Submodule.smul_mem (weightedHomogeneousSubmodule ℚ multidegree t) _ ht

lemma exists_gamma (i0 : Fin n) : ∃ γ : Mon k n, co i0 γ (bord k n (Pi.single (n - 1) 1)).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i0.2; omega⟩
  have ha : n + 1 - 1 < n + 1 := by omega
  have h0 : ∀ m, co i0 m (hookDet k (n + 1) (n + 1 - 1)) = 0 := fun m => by
    rw [hookDet_eq' _ ha, map_smul, hcon, smul_zero]
  let p : Var k (n + 1) → ℚ := Sum.elim (fun q => (q.2 : ℚ)) (fun i => if i = i0 then 1 else 0)
  have h1 : eval p (hookDet k (n + 1) (n + 1 - 1)) = 0 := by
    rw [eval_eq']
    refine Finset.sum_eq_zero fun s hs => ?_
    have hw := hookDet_wth (k := k) _ ha (mem_support_iff.mp hs)
    rw [weight_wth] at hw
    by_cases hi : ∃ i ≠ i0, s (Sum.inr i) ≠ 0
    · obtain ⟨i, hi, hs'⟩ := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i)), mul_zero]
      simp [p, hi, hs']
    · push Not at hi
      have h3 : s = mon i0 (fun j u => s (Sum.inl (u, j))) := by
        ext v
        rcases v with q | j
        · rfl
        · rw [mon_inr]
          split_ifs with hj
          · subst hj
            rw [Finset.sum_eq_single j (fun b _ hb => hi b hb) (by simp)] at hw
            exact hw
          · exact hi j hj
      have h4 := h0 (fun j u => s (Sum.inl (u, j)))
      rw [co_def, ← h3] at h4
      rw [(mul_eq_zero.mp h4).resolve_left (fac_ne _), zero_mul]
  unfold hookDet at h1
  rw [RingHom.map_det, Matrix.det_succ_column_zero, Finset.sum_eq_single i0] at h1
  · have h2 : (((eval p).mapMatrix (Matrix.of fun i j : Fin (n + 1) =>
        if j.val = 0 then (MvPolynomial.X (Sum.inr i) : Poly k (n + 1))
        else MvPolynomial.X (Sum.inl (0, i)) ^ (if j.val ≤ n + 1 - 1 then j.val - 1 else j.val))).submatrix
        i0.succAbove Fin.succ) = Matrix.vandermonde (fun j => ((i0.succAbove j : ℕ) : ℚ)) := by
      ext i j
      have : j.val + 1 ≤ n := j.2
      simp [Matrix.vandermonde_apply, p, this]
    rw [h2] at h1
    have h3 : (Matrix.vandermonde (fun j => ((i0.succAbove j : ℕ) : ℚ))).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro x y hxy
      simp only [Nat.cast_inj] at hxy
      exact Fin.succAbove_right_injective (Fin.ext hxy)
    simp [p, h3] at h1
  · intro b _ hb
    simp [p, hb]
  · simp

lemma lower_base (a r : ℕ) (har : a + r < n) (i0 : Fin n) :
    ∃ g ∈ hookModule k n a, IsWeightedHomogeneous multidegree g (Pi.single 0 r : Fin k → ℕ) ∧
      ∑ l, co i0 (sg l (Pi.single 0 r : Fin k → ℕ)) g ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_gamma (k := k) i0
  obtain ⟨s, hs⟩ : ∃ s, n - 1 - r = a + s := ⟨n - 1 - r - a, by omega⟩
  obtain ⟨g, hg, ⟨t, ht⟩, hgc⟩ := shift_exists a _ γ rfl _ (bord_mem_module (k := k) (n := n) a s (by omega))
    (bord_hom _ (by omega))
  have hsum : ∑ l, co i0 (sg l (Pi.single 0 r : Fin k → ℕ)) g ≠ 0 := by
    have h1 : ∀ l : Fin n, (sg l (Pi.single 0 r : Fin k → ℕ) : Mon k n) = un l 0 r := fun l => rfl
    simp_rw [hgc, h1]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h2 : ∀ l : Fin n, (un l (0 : Fin k) 0 : Mon k n) = 0 := fun l => by
        funext j u; simp [un_apply]
      simp_rw [h2, zero_add]
      rw [← hs, Nat.sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine mul_ne_zero ?_ hγ
      have := i0.2; exact_mod_cast (by omega : n ≠ 0)
    · simp_rw [add_comm _ γ]
      rw [power_co _ r hr, Nr_bord, ← hs, show n - 1 - r + r = n - 1 by omega, map_smul]
      refine neg_ne_zero.mpr (smul_ne_zero ?_ hγ)
      have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ (n - 1 < r))
      exact_mod_cast this
  refine ⟨g, hg, ?_, hsum⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have := deg_of_co g t ht i0 _ hl
  rw [sum_sg] at this
  rw [this]; exact ht

lemma lower (a : ℕ) (i0 : Fin n) : ∀ N : ℕ, ∀ d : Fin k → ℕ, ∑ u ∈ Finset.univ.erase 0, d u = N →
    a + ∑ u, d u < n → ∃ g ∈ hookModule k n a, IsWeightedHomogeneous multidegree g d ∧
      ∑ l, co i0 (sg l d) g ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro d h0 hd
    have h1 : d = Pi.single 0 (d 0) := by
      funext u
      by_cases hu : u = 0
      · subst hu; simp
      · rw [Pi.single_eq_of_ne hu]
        exact (Finset.sum_eq_zero_iff.mp h0) u (by simp [hu])
    have h2 : ∑ u, d u = d 0 := by rw [h1]; simp
    rw [h1]
    exact lower_base a (d 0) (by rw [← h2]; exact hd) i0
  | succ N ih =>
    intro d h0 hd
    obtain ⟨v, hv, hdv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h0]; omega :
      ∑ u ∈ Finset.univ.erase 0, d u ≠ 0)
    have hv0 : v ≠ 0 := by simpa using hv
    have hde : d = (d - Pi.single v 1) + Pi.single v 1 := by
      funext u
      by_cases hu : u = v
      · subst hu; simp; omega
      · simp [hu]
    set d' : Fin k → ℕ := d - Pi.single v 1 with hd'
    have s1 : ∑ u ∈ Finset.univ.erase 0, (d' + Pi.single 0 1 : Fin k → ℕ) u = N := by
      have h2 := h0
      rw [hde] at h2
      simp only [Pi.add_apply, Finset.sum_add_distrib] at h2 ⊢
      rw [Finset.sum_pi_single', if_pos hv] at h2
      rw [Finset.sum_pi_single', if_neg (by simp)]; omega
    have s2 : a + ∑ u, (d' + Pi.single 0 1 : Fin k → ℕ) u < n := by
      have h2 := hd
      rw [hde] at h2
      simp only [Pi.add_apply, Finset.sum_add_distrib] at h2 ⊢
      simp only [Finset.sum_pi_single', Finset.mem_univ, if_true] at h2 ⊢
      exact h2
    obtain ⟨g, hg, hgh, hgc⟩ := ih (d' + Pi.single 0 1) s1 s2
    refine ⟨polarization 0 v 1 g, (module_closed a).2 0 v 1 le_rfl g hg, ?_, ?_⟩
    · refine Submodule.sum_mem (weightedHomogeneousSubmodule ℚ multidegree d) fun i _ => ?_
      have h1 : IsWeightedHomogeneous multidegree (pderiv (Sum.inl ((0 : Fin k), i)) g) d' :=
        hom_pderiv multidegree _ g d' hgh
      have h2 := (isWeightedHomogeneous_X ℚ (multidegree (k := k) (n := n)) (Sum.inl (v, i))).mul h1
      rw [hde, add_comm]; exact h2
    · have h3 : ∀ l, co i0 (sg l d) (polarization 0 v 1 g) =
          (d v : ℚ) * co i0 (sg l (d' + Pi.single 0 1)) g := by
        intro l
        have h4 := split_sum (fun M => co i0 M g) 0 l d 0 v 1
        rw [zero_add] at h4
        rw [co_pol, h4]
        simp [hd']
      simp_rw [h3]
      rw [← Finset.mul_sum]
      exact mul_ne_zero (by exact_mod_cast hdv) hgc

end HookProof

namespace HookProof
variable {k n : ℕ} [NeZero k]

lemma weight_total (s : Var k n →₀ ℕ) :
    Finsupp.weight (fun _ : Var k n => 1) s = Finsupp.weight wth s + ∑ u, Finsupp.weight multidegree s u := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, hf, hg]; ring
  | single v c =>
    rcases v with ⟨u, j⟩ | j
    · simp [Finsupp.weight_single, wth, multidegree, ← Finset.mul_sum]
    · simp [Finsupp.weight_single, wth, multidegree]

lemma piece_finite (a : ℕ) (d : Fin k → ℕ) : Module.Finite ℚ (hookPiece k n a d) := by
  have h1 := weightedHomogeneousSubmodule_fg (R := ℚ) (fun _ : Var k n => 1) (fun _ => one_ne_zero)
    (1 + ∑ u, d u)
  haveI : Module.Finite ℚ (weightedHomogeneousSubmodule ℚ (fun _ : Var k n => 1) (1 + ∑ u, d u)) :=
    Module.Finite.iff_fg.mpr h1
  have h2 : hookPiece k n a d ≤ weightedHomogeneousSubmodule ℚ (fun _ : Var k n => 1) (1 + ∑ u, d u) := by
    intro f hf s hs
    rw [weight_total, module_wth a hf.1 hs, hf.2 hs]
  exact Submodule.finiteDimensional_of_le h2

lemma avg {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (ρ : Representation ℚ H V) :
    ∑ g : H, LinearMap.trace ℚ V (ρ g) = (Fintype.card H : ℚ) * Module.finrank ℚ ρ.invariants := by
  have hc : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  haveI : Invertible (Fintype.card H : ℚ) := invertibleOfNonzero hc
  rw [← (Representation.isProj_averageMap ρ).trace]
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    Representation.asAlgebraHom_of, smul_eq_mul, invOf_eq_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- the representation on a graded piece -/
noncomputable def rep (k n a : ℕ) [NeZero k] (d : Fin k → ℕ) :
    Representation ℚ (Equiv.Perm (Fin n)) (hookPiece k n a d) where
  toFun σ := (act σ).restrict (piece_act a d σ)
  map_one' := by
    ext f : 2
    exact act_one (f : Poly k n)
  map_mul' σ τ := by
    ext f : 2
    exact (act_act σ τ (f : Poly k n)).symm

lemma rep_coe (a : ℕ) (d : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) (f : hookPiece k n a d) :
    ((rep k n a d σ f : hookPiece k n a d) : Poly k n) = act σ (f : Poly k n) := rfl

lemma charM_eq (a : ℕ) (d : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) :
    charM k n a d σ = LinearMap.trace ℚ (hookPiece k n a d) (rep k n a d σ) := by
  unfold charM
  rw [dif_pos (piece_act a d σ)]; rfl

lemma sum_charM (a : ℕ) (ha : 1 ≤ a) (d : Fin k → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), charM k n a d σ = 0 := by
  haveI := piece_finite (k := k) (n := n) a d
  simp_rw [charM_eq]
  rw [avg]
  have : (rep k n a d).invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply Subtype.ext
    exact inv_zero a ha (f : Poly k n) (Submodule.mem_inf.mp f.2).1 fun σ => by
      rw [← rep_coe a d σ f, hf σ]
  rw [this]; simp

lemma finrank_stab (a : ℕ) (ha : 1 ≤ a) (d : Fin k → ℕ) (i0 : Fin n) :
    Module.finrank ℚ (Representation.invariants (k := ℚ) (V := hookPiece k n a d)
      ((rep k n a d).comp (MulAction.stabilizer (Equiv.Perm (Fin n)) i0).subtype)) =
      if a + ∑ u, d u < n then 1 else 0 := by
  haveI := piece_finite (k := k) (n := n) a d
  set H := MulAction.stabilizer (Equiv.Perm (Fin n)) i0 with hH
  set ρ : Representation ℚ H (hookPiece k n a d) := (rep k n a d).comp H.subtype with hρ
  have hinv : ∀ f ∈ ρ.invariants, ∀ σ : Equiv.Perm (Fin n), σ i0 = i0 →
      act σ (f : Poly k n) = (f : Poly k n) := by
    intro f hf σ hσ
    have h8 := hf ⟨σ, hσ⟩
    have h9 : rep k n a d σ f = f := h8
    rw [← rep_coe a d σ f, h9]
  let L : hookPiece k n a d →ₗ[ℚ] ℚ := (∑ l, co i0 (sg l d)) ∘ₗ (hookPiece k n a d).subtype
  have hL : ∀ f, L f = ∑ l, co i0 (sg l d) (f : Poly k n) := fun f => by simp [L]
  split_ifs with h
  · apply le_antisymm
    · have hinj : Function.Injective (L ∘ₗ ρ.invariants.subtype) := by
        refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
        apply Subtype.ext; apply Subtype.ext
        have h2 : L (f : hookPiece k n a d) = 0 := hf
        rw [hL] at h2
        exact upper a ha d ((f : hookPiece k n a d) : Poly k n) (f : hookPiece k n a d).2 i0 (hinv _ f.2) h2
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_self] at this
    · obtain ⟨g, hg, hgh, hgc⟩ := lower (k := k) a i0 _ d rfl h
      haveI : Invertible (Fintype.card H : ℚ) :=
        invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
      have hLρ : ∀ (σ : H) (f : hookPiece k n a d), L (ρ σ f) = L f := by
        intro σ f
        have hσ : (σ : Equiv.Perm (Fin n)) i0 = i0 := σ.2
        rw [hL, hL]
        change ∑ l, co i0 (sg l d) (act (σ : Equiv.Perm (Fin n)) (f : Poly k n)) = _
        rw [← Equiv.sum_comp (σ : Equiv.Perm (Fin n))]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [act_co, show (σ : Equiv.Perm (Fin n)).symm i0 = i0 by rw [Equiv.symm_apply_eq, hσ]]
        congr 2
        funext j u
        rw [sg_apply, sg_apply]; simp
      have hav : L (ρ.averageMap ⟨g, hg, hgh⟩) = L ⟨g, hg, hgh⟩ := by
        simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
          Representation.asAlgebraHom_of, LinearMap.smul_apply, LinearMap.sum_apply, hLρ]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, invOf_mul_self,
          one_mul]
      have hne : ρ.averageMap ⟨g, hg, hgh⟩ ≠ 0 := by
        intro h0
        rw [h0, map_zero, hL] at hav
        exact hgc hav.symm
      haveI : Nontrivial ρ.invariants :=
        ⟨⟨⟨_, ρ.averageMap_invariant ⟨g, hg, hgh⟩⟩, 0, fun h0 => hne (congrArg Subtype.val h0)⟩⟩
      exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := ρ.invariants))
  · have : ρ.invariants = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      apply Subtype.ext
      exact upper a ha d (f : Poly k n) f.2 i0 (hinv f hf)
        (upper0 a ha d (f : Poly k n) (Submodule.mem_inf.mp f.2).1 i0 (by omega))
    rw [this]; simp

lemma sum_stab (a : ℕ) (ha : 1 ≤ a) (d : Fin k → ℕ) (i0 : Fin n) :
    (n : ℚ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = i0), charM k n a d σ =
      (n.factorial : ℚ) * if a + ∑ u, d u < n then 1 else 0 := by
  haveI := piece_finite (k := k) (n := n) a d
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = i0), charM k n a d σ =
      ∑ σ : MulAction.stabilizer (Equiv.Perm (Fin n)) i0, LinearMap.trace ℚ (hookPiece k n a d)
        (((rep k n a d).comp (MulAction.stabilizer (Equiv.Perm (Fin n)) i0).subtype) σ) := by
    simp_rw [charM_eq]
    exact Finset.sum_subtype _ (fun σ => by simp [MulAction.mem_stabilizer_iff]) _
  have h2 : n * Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin n)) i0) = n.factorial := by
    have h3 := Subgroup.card_mul_index (MulAction.stabilizer (Equiv.Perm (Fin n)) i0)
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin] at h3
    rw [mul_comm]; exact h3
  rw [h1, avg, finrank_stab a ha d i0, ← mul_assoc, ← h2]
  push_cast; rfl

lemma mult_std (a : ℕ) (ha : 1 ≤ a) (hn : n ≠ 0) (d : Fin k → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), chiStandard σ * charM k n a d σ =
      (n.factorial : ℚ) * if a + ∑ u, d u < n then 1 else 0 := by
  unfold chiStandard
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sum_charM a ha d, sub_zero, Finset.card_filter]
  push_cast
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  apply mul_left_cancel₀ hn'
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i0 _ => sum_stab a ha d i0]
  simp

end HookProof

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531_c2.main := by
  intro k n a b _ ha hn d
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  refine ⟨fun c σ => HookProof.piece_act c d σ, fun c => HookProof.piece_finite c d, ?_, ?_⟩
  · unfold OMA.S_arxiv_1909_03531_c2.charInner OMA.S_arxiv_1909_03531_c2.charS
    simp only [one_mul]
    rw [Finset.sum_sub_distrib, HookProof.sum_charM a ha d, HookProof.sum_charM (a + 1) (by omega) d]
    simp
  · unfold OMA.S_arxiv_1909_03531_c2.charInner OMA.S_arxiv_1909_03531_c2.charS
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, HookProof.mult_std a ha (by omega) d,
      HookProof.mult_std (a + 1) (by omega) (by omega) d, ← mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hf, one_mul]
    by_cases h1 : ∑ u, d u = b
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, sub_zero]
    · rw [if_neg h1]
      by_cases h2 : a + ∑ u, d u < n
      · rw [if_pos h2, if_pos (by omega), sub_self]
      · rw [if_neg h2, if_neg (by omega), sub_self]
