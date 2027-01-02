import OMAStatements.S_arxiv_1905_05723_c2
import Mathlib

/-!
Proof of arxiv-1905.05723-c2. Source of the argument: A. S. Buch and C. Wang, Positivity determines the quantum
cohomology of Grassmannians, https://arxiv.org/abs/1905.05723 (Lemma basis2basis and the case of positive `α` in the
proof of Theorem classify_qdeform). Differences: the given basis `τ` is used to expand the Schubert classes, so that no
basis theorem for the Schubert classes is needed; degrees are read off with the ring endomorphism `c_i ↦ 2^i c_i`,
`q ↦ 2^n q`; the Seidel action of `c_m` is read off from the determinants; and the sum of the sizes along a Seidel orbit
is computed with a telescoping quadratic potential.
-/

open Polynomial Function


namespace QHU

section core
variable {A : Type} [CommRing A] [Algebra ℚ[X] A] {L : Type} [Fintype L] [DecidableEq L]

lemma pow2_mul_eq_smul (a : ℕ) (x : A) : (2 : A) ^ a * x = ((2 : ℚ[X]) ^ a) • x := by
  rw [Algebra.smul_def, map_pow, map_ofNat]

lemma grade (τ : Module.Basis L ℚ[X] A) (deg : L → ℕ) (n : ℕ) (φ : A →+* A)
    (hsc : ∀ (f : ℚ[X]) (x : A), φ (f • x) = (f.comp (C ((2 : ℚ) ^ n) * X)) • φ x)
    (hφ : ∀ l, φ (τ l) = 2 ^ deg l * τ l) (x : A) (d : ℕ) (hx : φ x = 2 ^ d * x) (w : L) (i : ℕ)
    (h : (τ.repr x w).coeff i ≠ 0) : i * n + deg w = d := by
  have e1 : φ x = ∑ l, ((τ.repr x l).comp (C ((2 : ℚ) ^ n) * X) * 2 ^ deg l) • τ l := by
    conv_lhs => rw [← τ.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsc, hφ, pow2_mul_eq_smul, smul_smul]
  have e2 : (τ.repr (φ x)) w = (τ.repr x w).comp (C ((2 : ℚ) ^ n) * X) * 2 ^ deg w := by
    rw [e1, τ.repr_sum_self]
  rw [hx, pow2_mul_eq_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at e2
  have e3 := congrArg (fun p => p.coeff i) e2
  have c2 : ∀ a : ℕ, (2 : ℚ[X]) ^ a = C ((2 : ℚ) ^ a) := fun a => by rw [C_pow]; rfl
  simp only [c2, coeff_C_mul, coeff_mul_C, comp_C_mul_X_coeff] at e3
  have e4 : (2 : ℚ) ^ d = 2 ^ (i * n + deg w) := by
    have : (τ.repr x w).coeff i * ((2 : ℚ) ^ d - 2 ^ (i * n + deg w)) = 0 := by
      rw [pow_add, mul_comm i n, pow_mul]; linear_combination e3
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 h
    · linarith
  exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) e4).symm

lemma X_smul_cancel (τ : Module.Basis L ℚ[X] A) {x y : A} (h : (X : ℚ[X]) • x = (X : ℚ[X]) • y) : x = y := by
  apply τ.repr.injective
  ext1 w
  have := congrArg (fun z => τ.repr z w) h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ X_ne_zero this

def NN (f : ℚ[X]) : Prop := ∀ i, 0 ≤ f.coeff i

lemma NN.mul {f g : ℚ[X]} (hf : NN f) (hg : NN g) : NN (f * g) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma NN.sum_eq_zero {f : L → ℚ[X]} (hf : ∀ l, NN (f l)) (h : ∑ l, f l = 0) (l : L) : f l = 0 := by
  ext i
  have h1 := congrArg (fun p => p.coeff i) h
  simp only [finsetSum_coeff, coeff_zero] at h1 ⊢
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hf l i)).mp h1 l (Finset.mem_univ l)

/-- Two mutually inverse (up to `q`) basis elements map basis elements to multiples of basis elements. -/
lemma single (τ : Module.Basis L ℚ[X] A) (hnn : ∀ u v w, NN (τ.repr (τ u * τ v) w)) (a b : L)
    (hab : τ a * τ b = algebraMap ℚ[X] A X) (v w w' : L)
    (hw : τ.repr (τ a * τ v) w ≠ 0) (hw' : τ.repr (τ a * τ v) w' ≠ 0) : w = w' := by
  by_contra hne
  have e0 : τ b * (τ a * τ v) = (X : ℚ[X]) • τ v := by
    rw [Algebra.smul_def, ← hab]; ring
  have e1 : ∀ x, x ≠ v → ∑ l, τ.repr (τ a * τ v) l * τ.repr (τ b * τ l) x = 0 := by
    intro x hx
    have h1 : τ b * (τ a * τ v) = ∑ l, τ.repr (τ a * τ v) l • (τ b * τ l) := by
      conv_lhs => rw [← τ.sum_repr (τ a * τ v)]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
    have h2 := congrArg (fun z => τ.repr z x) (h1.symm.trans e0)
    simpa [map_sum, Finsupp.finsetSum_apply, τ.repr_self, Finsupp.single_apply, hx.symm] using h2
  have e2 : ∀ l, τ.repr (τ a * τ v) l ≠ 0 → τ b * τ l = τ.repr (τ b * τ l) v • τ v := by
    intro l hl
    apply τ.repr.injective
    ext1 x
    by_cases hx : x = v
    · subst hx; simp
    · have := NN.sum_eq_zero (fun l => (hnn a v l).mul (hnn b l x)) (e1 x hx) l
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hl
      · simp [h, Finsupp.single_apply, Ne.symm hx]
  have h1 := e2 w hw
  have h2 := e2 w' hw'
  set g := τ.repr (τ b * τ w) v
  set g' := τ.repr (τ b * τ w') v
  have e3 : ∀ l, τ a * (τ b * τ l) = (X : ℚ[X]) • τ l := fun l => by
    rw [Algebra.smul_def, ← hab]; ring
  have e4 : g' • (τ b * τ w) = g • (τ b * τ w') := by
    rw [h1, h2, smul_smul, smul_smul, mul_comm]
  have e5 : (X : ℚ[X]) • (g' • τ w) = (X : ℚ[X]) • (g • τ w') := by
    have := congrArg (fun z => τ a * z) e4
    simp only [mul_smul_comm, e3] at this
    rw [smul_comm, this, smul_comm]
  have e6 := X_smul_cancel τ e5
  have e7 : g' = 0 := by
    have := congrArg (fun z => τ.repr z w) e6
    simpa [Finsupp.single_apply, Ne.symm hne] using this
  rw [e7, zero_smul] at h2
  have e8 := e3 w'
  rw [h2, mul_zero] at e8
  have e9 := X_smul_cancel τ (x := τ w') (y := 0) (by rw [← e8, smul_zero])
  exact τ.ne_zero w' e9

theorem core (τ : Module.Basis L ℚ[X] A) (σ : L → A) (deg : L → ℕ) (n : ℕ)
    (up : L → L) (hup : Injective up) (dl : L → ℕ) (hdl : ∀ l, dl l = 0 ∨ dl l = 1)
    (a b o : L) (h0 : σ o = 1) (hb : up b = o) (hb1 : dl b = 1)
    (ha : deg a < n) (hbn : deg b < n)
    (H1 : ∀ l, σ a * σ l = (X : ℚ[X]) ^ dl l • σ (up l))
    (hdeg : ∀ l, deg (up l) + n * dl l = deg l + deg a) (hdegb : deg a + deg b = n)
    (φ : A →+* A)
    (hsc : ∀ (f : ℚ[X]) (x : A), φ (f • x) = (f.comp (C ((2 : ℚ) ^ n) * X)) • φ x)
    (hφ : ∀ l, φ (τ l) = 2 ^ deg l * τ l) (hφσ : ∀ l, φ (σ l) = 2 ^ deg l * σ l)
    (H3 : ∀ l, ∃ y, σ l = τ l + (X : ℚ[X]) • y)
    (hnn : ∀ u v w, NN (τ.repr (τ u * τ v) w))
    (hsum : ∀ l μ, (∀ p, deg (up^[p] μ) ≤ deg (up^[p] l)) → deg μ = deg l) :
    ∀ l, τ l = σ l := by
  have G := grade τ deg n φ hsc hφ
  -- constant coefficients
  have K : ∀ l w, (τ.repr (σ l) w).coeff 0 = if l = w then 1 else 0 := by
    intro l w
    obtain ⟨y, hy⟩ := H3 l
    rw [hy]
    by_cases h : l = w <;> simp [Finsupp.single_apply, h]
  have K' : ∀ l w, deg w = deg l → τ.repr (σ l) w = if l = w then 1 else 0 := by
    intro l w hw
    ext i
    by_cases hi : i = 0
    · subst hi; rw [K]; split_ifs <;> simp
    · have h1 : (τ.repr (σ l) w).coeff i = 0 := by
        by_contra hc
        have := G _ _ (hφσ l) w i hc
        have hn : 0 < n := by omega
        have : 0 < i * n := Nat.mul_pos (Nat.pos_of_ne_zero hi) hn
        omega
      rw [h1]; split_ifs <;> simp [coeff_one, hi]
  have E : ∀ l, (∀ w, τ.repr (σ l) w ≠ 0 → deg w = deg l) → τ l = σ l := by
    intro l hl
    apply τ.repr.injective
    ext1 w
    rw [τ.repr_self, Finsupp.single_apply]
    by_cases hw : deg w = deg l
    · rw [K' l w hw]
    · have h1 : τ.repr (σ l) w = 0 := by by_contra hc; exact hw (hl w hc)
      rw [h1, if_neg]; rintro rfl; exact hw rfl
  have small : ∀ l, deg l < n → τ l = σ l := by
    intro l hl
    apply E
    intro w hw
    obtain ⟨i, hi⟩ : ∃ i, (τ.repr (σ l) w).coeff i ≠ 0 := by
      by_contra hc; push Not at hc; exact hw (by ext i; simp [hc i])
    have h1 := G _ _ (hφσ l) w i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; omega
    · have := Nat.le_mul_of_pos_left n h; omega
  have ta := small a ha
  have tb := small b hbn
  have hab : τ a * τ b = algebraMap ℚ[X] A X := by
    rw [ta, tb, H1, hb, h0, hb1, pow_one, Algebra.smul_def, mul_one]
  have hba : τ b * τ a = algebraMap ℚ[X] A X := by rw [mul_comm, hab]
  -- key: a product congruent to a Schubert class is a basis element
  have key : ∀ c c', τ c * τ c' = algebraMap ℚ[X] A X → ∀ v w, σ c * σ v = σ w → τ c = σ c →
      deg c + deg v = deg w → τ c * τ v = τ w := by
    intro c c' hcc v w hvw hc hd
    have k0 : (τ.repr (τ c * τ v) w).coeff 0 = 1 := by
      obtain ⟨y, hy⟩ := H3 v
      have : τ c * τ v = σ w - (X : ℚ[X]) • (σ c * y) := by
        rw [← hvw, hy, hc, mul_add, mul_smul_comm]; ring
      rw [this]
      simp [K]
    have hne : τ.repr (τ c * τ v) w ≠ 0 := by
      intro h; rw [h] at k0; simp at k0
    have hφp : φ (τ c * τ v) = 2 ^ deg w * (τ c * τ v) := by
      rw [map_mul, hφ, hφ, ← hd, pow_add]; ring
    apply τ.repr.injective
    ext1 x
    rw [τ.repr_self, Finsupp.single_apply]
    split_ifs with hx
    · subst hx
      ext i
      by_cases hi : i = 0
      · subst hi; rw [k0]; simp
      · rw [coeff_one, if_neg (by omega)]
        by_contra hco
        have := G _ _ hφp w i hco
        have hn : 0 < n := by omega
        have : 0 < i * n := Nat.mul_pos (Nat.pos_of_ne_zero hi) hn
        omega
    · by_contra hco
      exact hx (single τ hnn c c' hcc v w x hne hco)
  have S : ∀ l, σ a * τ l = (X : ℚ[X]) ^ dl l • τ (up l) := by
    intro l
    have hd := hdeg l
    rcases hdl l with h | h
    · have h1 := H1 l
      rw [h, pow_zero, one_smul] at h1 ⊢
      rw [h] at hd
      rw [← ta]
      exact key a b hab l (up l) h1 ta (by omega)
    · have h1 := H1 l
      rw [h, pow_one] at h1 ⊢
      rw [h] at hd
      have hab' : σ a * σ b = algebraMap ℚ[X] A X := by rw [← ta, ← tb, hab]
      have h2 : σ b * σ (up l) = σ l := by
        apply X_smul_cancel τ
        rw [← mul_smul_comm, ← h1, Algebra.smul_def, ← hab']; ring
      have h3 := key b a hba (up l) l h2 tb (by omega)
      rw [← h3, ← ta, Algebra.smul_def, ← hab]; ring
  have R : ∀ l w, (X : ℚ[X]) ^ dl l * τ.repr (σ (up l)) (up w) = τ.repr (σ l) w * X ^ dl w := by
    intro l w
    have h1 : σ a * σ l = ∑ u, (τ.repr (σ l) u * X ^ dl u) • τ (up u) := by
      conv_lhs => rw [← τ.sum_repr (σ l)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_smul_comm, S, smul_smul]
    rw [H1] at h1
    have h2 := congrArg (fun z => τ.repr z (up w)) h1
    simpa [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hup.eq_iff] using h2
  have R' : ∀ p l w, τ.repr (σ l) w ≠ 0 → τ.repr (σ (up^[p] l)) (up^[p] w) ≠ 0 := by
    intro p
    induction p with
    | zero => intro l w h; simpa using h
    | succ p ih =>
      intro l w h
      rw [iterate_succ_apply, iterate_succ_apply]
      apply ih
      intro hc
      have := R l w
      rw [hc, mul_zero] at this
      exact mul_ne_zero h (pow_ne_zero _ X_ne_zero) this.symm
  intro l
  apply E
  intro w hw
  apply hsum
  intro p
  obtain ⟨i, hi⟩ : ∃ i, (τ.repr (σ (up^[p] l)) (up^[p] w)).coeff i ≠ 0 := by
    by_contra hc; push Not at hc; exact R' p l w hw (by ext i; simp [hc i])
  have h1 := G _ _ (hφσ _) _ i hi
  omega

/-- Averaging over a cycle: sizes along orbits have the same sum. -/
lemma orbit_sum (S Q : L → ℤ) (up : L → L) (hup : Injective up) (c0 : ℤ)
    (hQ : ∀ l, Q (up l) - Q l = 2 * S l + c0) (l μ : L) (h : ∀ p, S (up^[p] μ) ≤ S (up^[p] l)) :
    S μ = S l := by
  let e : Equiv.Perm L := Equiv.ofBijective up (Finite.injective_iff_bijective.mp hup)
  have he : ∀ (p : ℕ) x, (e ^ p) x = up^[p] x := fun p x => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  have hN : 0 < orderOf e := orderOf_pos e
  have per : ∀ x, up^[orderOf e] x = x := fun x => by rw [← he, pow_orderOf_eq_one]; rfl
  have tot : ∀ x, 2 * ∑ p ∈ Finset.range (orderOf e), S (up^[p] x) + orderOf e * c0 = 0 := by
    intro x
    have h1 := Finset.sum_range_sub (fun p => Q (up^[p] x)) (orderOf e)
    simp only [iterate_succ_apply', hQ, per, iterate_zero, id] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    simpa using h1
  have hs : ∑ p ∈ Finset.range (orderOf e), S (up^[p] μ) = ∑ p ∈ Finset.range (orderOf e), S (up^[p] l) := by
    have := tot μ; have := tot l; linarith
  have := (Finset.sum_eq_sum_iff_of_le (fun p _ => h p)).mp hs 0 (Finset.mem_range.mpr hN)
  simpa using this
end core
end QHU
namespace QHU
section dets
variable {A : Type} [CommRing A]

lemma neg_one_pow_mul_self' (r : ℕ) : (-1 : A) ^ r * (-1) ^ r = 1 := by
  rw [← mul_pow]; simp

lemma det_shift (r : ℕ) (s : ℤ → A) (c : ℕ → A)
    (hrec : ∀ p : ℤ, 1 ≤ p → s p = ∑ i : Fin (r + 1), (-1) ^ (i : ℕ) * c i * s (p - 1 - (i : ℕ)))
    (a : Fin (r + 1) → ℤ) (ha : ∀ i, 1 ≤ a i + (r + 1)) :
    c r * Matrix.det (Matrix.of fun i j : Fin (r + 1) => s (a i + (j : ℕ))) =
      Matrix.det (Matrix.of fun i j : Fin (r + 1) => s (a i + 1 + (j : ℕ))) := by
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) A := Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => A) ((-1) ^ (r - (i : ℕ)) * c (r - i))
      (fun j' => if i = j'.succ then 1 else 0) j
  have hD : D.det = c r := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last r)]
    · have h1 : D.submatrix Fin.succ (Fin.last r).succAbove = 1 := by
        ext i j
        simp [D, Matrix.one_apply]
      rw [h1, Matrix.det_one]
      simp only [D, Matrix.of_apply, Fin.lastCases_last, Fin.val_last, Fin.val_zero, Nat.sub_zero, mul_one]
      rw [← mul_assoc, neg_one_pow_mul_self', one_mul]
    · intro j _ hj
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp [D, (Fin.succ_ne_zero j').symm]
    · simp
  have hM : (Matrix.of fun i j : Fin (r + 1) => s (a i + 1 + (j : ℕ))) =
      (Matrix.of fun i j : Fin (r + 1) => s (a i + (j : ℕ))) * D := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [D, Matrix.of_apply, Fin.lastCases_last, Fin.val_last]
      rw [hrec _ (by have := ha i; omega), ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl := l.is_le
      have e1 : ((Fin.revPerm l : Fin (r + 1)) : ℕ) = r - l := by simp [Fin.val_rev]
      rw [e1]
      have e2 : a i + 1 + (r : ℤ) - 1 - ((r - (l : ℕ) : ℕ) : ℤ) = a i + (l : ℕ) := by omega
      rw [e2]; ring
    · simp only [D, Matrix.of_apply, Fin.lastCases_castSucc, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      simp; ring
  rw [hM, Matrix.det_mul, hD, mul_comm]

lemma det_top (r : ℕ) (s : ℤ → A) (T : A) (hneg : ∀ p : ℤ, p < 0 → s p = 0) (hs0 : s 0 = 1)
    (a : Fin (r + 1) → ℤ) (h0 : ∀ j : ℕ, j < r → s (a 0 + 1 + j) = 0)
    (h1 : s (a 0 + 1 + r) = (-1) ^ r * T) :
    Matrix.det (Matrix.of fun i j : Fin (r + 1) => s (a i + 1 + (j : ℕ))) =
      T * Matrix.det (Matrix.of fun i j : Fin (r + 1) =>
        s ((Fin.snoc (α := fun _ => ℤ) (fun i : Fin r => a i.succ + 1) (-(r : ℤ)) : Fin (r + 1) → ℤ) i + (j : ℕ))) := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last r)]
  · rw [Matrix.det_succ_row _ (Fin.last r), Finset.sum_eq_single (Fin.last r)]
    · simp only [Matrix.of_apply, Fin.val_last, Fin.snoc_last, neg_add_cancel, hs0, h1, mul_one]
      rw [← mul_assoc, neg_one_pow_mul_self', one_mul, pow_add, neg_one_pow_mul_self', one_mul]
      congr 2
      ext i j
      simp
    · intro j _ hj
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have := j'.is_lt
      simp only [Matrix.of_apply, Fin.snoc_last, Fin.val_castSucc]
      rw [hneg _ (by omega)]; simp
    · simp
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    simp only [Matrix.of_apply, Fin.val_castSucc]
    rw [h0 _ j'.is_lt]; simp
  · simp

lemma det_scale (m : ℕ) (s : ℤ → A) (φ : A →+* A) (h2 : IsUnit (2 : A))
    (hneg : ∀ p : ℤ, p < 0 → s p = 0) (hφ : ∀ p : ℕ, φ (s p) = 2 ^ p * s p) (l : Fin m → ℕ) :
    φ (Matrix.det (Matrix.of fun i j : Fin m => s ((l i : ℤ) + (j : ℕ) - (i : ℕ)))) =
      2 ^ (∑ i, l i) * Matrix.det (Matrix.of fun i j : Fin m => s ((l i : ℤ) + (j : ℕ) - (i : ℕ))) := by
  set M := Matrix.of fun i j : Fin m => s ((l i : ℤ) + (j : ℕ) - (i : ℕ)) with hM
  have e1 : (Matrix.of fun i j : Fin m => (2 : A) ^ (i : ℕ) * (φ.mapMatrix M) i j) =
      Matrix.of fun i j : Fin m => (2 : A) ^ (l i) * (Matrix.of fun i j : Fin m => (2 : A) ^ (j : ℕ) * M i j) i j := by
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hM]
    by_cases hp : (l i : ℤ) + (j : ℕ) - (i : ℕ) < 0
    · rw [hneg _ hp]; simp
    · obtain ⟨p, hp'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
      rw [hp', hφ, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2; omega
  have e2 := congrArg Matrix.det e1
  rw [Matrix.det_mul_column, Matrix.det_mul_column, Matrix.det_mul_row, ← RingHom.map_det,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at e2
  refine (h2.pow (∑ i : Fin m, (i : ℕ))).mul_left_cancel ?_
  rw [e2]; ring
end dets
end QHU
namespace QHU
open OMA.S_arxiv_1905_05723_c2

/-! ### The dual sequence, the grading and the relations -/

lemma chern_zero {m i : ℕ} (h : m ≤ i) : chern m i = 0 := by
  unfold chern; rw [dif_neg (by omega)]

lemma sigmaInt_neg (m : ℕ) {p : ℤ} (h : p < 0) : sigmaInt m p = 0 := by
  unfold sigmaInt; rw [if_pos h]

lemma sigmaInt_nat (m p : ℕ) : sigmaInt m (p : ℤ) = sigma m p := by
  unfold sigmaInt; rw [if_neg (by omega), Int.toNat_natCast]

lemma sigma_zero (m : ℕ) : sigma m 0 = 1 := by rw [sigma]

lemma sigmaInt_rec (m : ℕ) (p : ℤ) (hp : 1 ≤ p) :
    sigmaInt m p = ∑ i : Fin m, (-1) ^ (i : ℕ) * chern m i * sigmaInt m (p - 1 - (i : ℕ)) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, p = ((t + 1 : ℕ) : ℤ) := ⟨(p - 1).toNat, by omega⟩
  rw [sigmaInt_nat, sigma]
  let F : ℕ → PolyRing m := fun i => (-1) ^ i * chern m i * sigmaInt m ((t : ℤ) - i)
  have e1 : ∑ i : Fin (t + 1), (-1) ^ (i : ℕ) * chern m i * sigma m (t - i) = ∑ i : Fin (t + 1), F i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.is_le
    simp only [F]
    rw [show (t : ℤ) - (i : ℕ) = ((t - i : ℕ) : ℤ) by omega, sigmaInt_nat]
  have e2 : ∑ i : Fin m, (-1) ^ (i : ℕ) * chern m i * sigmaInt m (((t + 1 : ℕ) : ℤ) - 1 - (i : ℕ)) =
      ∑ i : Fin m, F i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F]
    rw [show ((t + 1 : ℕ) : ℤ) - 1 - (i : ℕ) = (t : ℤ) - (i : ℕ) by push_cast; ring]
  rw [e1, e2, Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range F]
  have a1 : ∑ i ∈ Finset.range (t + 1), F i = ∑ i ∈ Finset.range (m + (t + 1)), F i := by
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · simp only [Finset.mem_range] at hi ⊢; omega
    · simp only [Finset.mem_range] at hi
      simp only [F]; rw [sigmaInt_neg m (by omega), mul_zero]
  have a2 : ∑ i ∈ Finset.range m, F i = ∑ i ∈ Finset.range (m + (t + 1)), F i := by
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · simp only [Finset.mem_range] at hi ⊢; omega
    · simp only [Finset.mem_range] at hi
      simp only [F]; rw [chern_zero (by omega), mul_zero, zero_mul]
  rw [a1, a2]

/-- The ring endomorphism `c_i ↦ 2^i c_i`, `q ↦ 2^n q`, which detects degrees. -/
noncomputable def scale (m n : ℕ) : PolyRing m →+* PolyRing m :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (compRingHom (C ((2 : ℚ) ^ n) * X)))
    (fun i => 2 ^ ((i : ℕ) + 1) * MvPolynomial.X i)

lemma scale_C (m n : ℕ) (f : ℚ[X]) :
    scale m n (MvPolynomial.C f) = MvPolynomial.C (f.comp (C ((2 : ℚ) ^ n) * X)) := by
  simp [scale]

lemma scale_chern (m n i : ℕ) : scale m n (chern m i) = 2 ^ (i + 1) * chern m i := by
  unfold chern
  split_ifs with h
  · simp [scale]
  · simp

lemma scale_sigma (m n p : ℕ) : scale m n (sigma m p) = 2 ^ p * sigma m p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero => simp [sigma_zero]
    | succ t =>
      rw [sigma, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.is_le
      rw [map_mul, map_mul, scale_chern, ih _ (by omega), map_pow, map_neg, map_one]
      have : (2 : PolyRing m) ^ (t + 1) = 2 ^ ((i : ℕ) + 1) * 2 ^ (t - (i : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

lemma scale_homog (m n d : ℕ) (P : PolyRing m)
    (h : ∀ (s : Fin m →₀ ℕ) (e : ℕ), (MvPolynomial.coeff s P).coeff e ≠ 0 →
      e * n + ∑ i : Fin m, s i * ((i : ℕ) + 1) = d) : scale m n P = 2 ^ d * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : (MvPolynomial.coeff s P).comp (C ((2 : ℚ) ^ n) * X) * 2 ^ (∑ i : Fin m, s i * ((i : ℕ) + 1)) =
      2 ^ d * MvPolynomial.coeff s P := by
    have c2 : ∀ a : ℕ, (2 : ℚ[X]) ^ a = C ((2 : ℚ) ^ a) := fun a => by rw [C_pow]; rfl
    ext e
    rw [c2, c2, coeff_mul_C, coeff_C_mul, comp_C_mul_X_coeff]
    by_cases h0 : (MvPolynomial.coeff s P).coeff e = 0
    · rw [h0]; simp
    · rw [← h s e h0, pow_add, mul_comm e n, pow_mul]; ring
  rw [MvPolynomial.monomial_eq, map_mul, scale_C, Finsupp.prod_fintype _ _ (by simp), map_prod]
  have e2 : ∏ i : Fin m, scale m n (MvPolynomial.X i ^ s i) =
      MvPolynomial.C (2 ^ (∑ i : Fin m, s i * ((i : ℕ) + 1))) * ∏ i : Fin m, (MvPolynomial.X i : PolyRing m) ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : scale m n (MvPolynomial.X i) = 2 ^ ((i : ℕ) + 1) * MvPolynomial.X i := by simp [scale]
    rw [map_pow, this, mul_pow, ← pow_mul, map_pow, map_ofNat, mul_comm (s i)]
  rw [e2, ← mul_assoc, ← MvPolynomial.C_mul, e1, MvPolynomial.C_mul, map_pow, map_ofNat, mul_assoc]

lemma scale_relations (m k : ℕ) : relations m k ≤ (relations m k).comap (scale m (m + k)) := by
  unfold relations
  rw [Ideal.span_le]
  rintro x (⟨p, h1, h2, rfl⟩ | hx)
  · rw [SetLike.mem_coe, Ideal.mem_comap, scale_sigma]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨p, h1, h2, rfl⟩))
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have : scale m (m + k) (sigma m (m + k) + (-1) ^ m * MvPolynomial.C (X : ℚ[X])) =
        2 ^ (m + k) * (sigma m (m + k) + (-1) ^ m * MvPolynomial.C (X : ℚ[X])) := by
      rw [map_add, map_mul, scale_sigma, scale_C, X_comp, map_pow, map_neg, map_one, MvPolynomial.C_mul,
        C_pow, MvPolynomial.C_pow]
      have : (MvPolynomial.C (C (2 : ℚ)) : PolyRing m) = 2 := by
        rw [show (C (2 : ℚ) : ℚ[X]) = 2 from rfl, map_ofNat]
      rw [this]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))

/-- The degree-detecting endomorphism of the quantum cohomology ring. -/
noncomputable def scaleQ (m k : ℕ) : QH m k →+* QH m k :=
  Ideal.quotientMap (relations m k) (scale m (m + k)) (scale_relations m k)

lemma scaleQ_mk (m k : ℕ) (P : PolyRing m) :
    scaleQ m k (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (scale m (m + k) P) := by
  simp [scaleQ]

lemma algebraMap_eq (m k : ℕ) (f : ℚ[X]) :
    algebraMap ℚ[X] (QH m k) f = Ideal.Quotient.mk (relations m k) (MvPolynomial.C f) := rfl

lemma smul_eq (m k : ℕ) (f : ℚ[X]) (x : QH m k) : f • x = algebraMap ℚ[X] (QH m k) f * x :=
  Algebra.smul_def f x

lemma scaleQ_smul (m k : ℕ) (f : ℚ[X]) (x : QH m k) :
    scaleQ m k (f • x) = (f.comp (C ((2 : ℚ) ^ (m + k)) * X)) • scaleQ m k x := by
  rw [smul_eq, smul_eq, map_mul, algebraMap_eq, algebraMap_eq, scaleQ_mk, scale_C]

lemma scaleQ_homog (m k d : ℕ) (x : QH m k) (h : IsHomogeneousOfDegree d x) : scaleQ m k x = 2 ^ d * x := by
  obtain ⟨P, rfl, hP⟩ := h
  rw [scaleQ_mk, scale_homog m (m + k) d P hP, map_mul, map_pow, map_ofNat]

/-- The image of `σ_p` in the quantum cohomology ring. -/
noncomputable def sq (m k : ℕ) (p : ℤ) : QH m k := Ideal.Quotient.mk (relations m k) (sigmaInt m p)

lemma schubert_eq {m k : ℕ} (l : BoxPartition m k) :
    schubert l = Matrix.det (Matrix.of fun i j : Fin m => sq m k ((l.1 i : ℤ) + (j : ℕ) - (i : ℕ))) := by
  unfold schubert
  exact RingHom.map_det (n := Fin m) (R := PolyRing m) (S := QH m k) (Ideal.Quotient.mk (relations m k)) _

lemma isUnit_two (m k : ℕ) : IsUnit (2 : QH m k) := by
  have h : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (by norm_num)
  have h2 := h.map (algebraMap ℚ[X] (QH m k))
  rwa [show (C (2 : ℚ) : ℚ[X]) = 2 from rfl, map_ofNat] at h2

lemma scaleQ_schubert {m k : ℕ} (l : BoxPartition m k) : scaleQ m k (schubert l) = 2 ^ size l * schubert l := by
  rw [schubert_eq]
  refine det_scale m (sq m k) (scaleQ m k) (isUnit_two m k) (fun p hp => ?_) (fun p => ?_) l.1
  · unfold sq; rw [sigmaInt_neg m hp, map_zero]
  · unfold sq; rw [scaleQ_mk, sigmaInt_nat, scale_sigma, map_mul, map_pow, map_ofNat]

/-! ### The Seidel shift -/

/-- The first Seidel shift of a partition in the rectangle. -/
def up {r k : ℕ} (l : BoxPartition (r + 1) k) : BoxPartition (r + 1) k :=
  if h : l.1 0 < k then
    ⟨fun i => l.1 i + 1, fun i j hij => Nat.add_le_add_right (l.2.1 hij) 1,
      fun i => lt_of_le_of_lt (l.2.1 (Fin.zero_le i)) h⟩
  else
    ⟨Fin.snoc (α := fun _ => ℕ) (fun i : Fin r => l.1 i.succ) 0, by
      intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; simp
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact l.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hij)), by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]; exact l.2.2 _⟩

/-- The power of `q` in the Seidel action: `1` when `λ_1 = k`, and `0` otherwise. -/
def dl {r k : ℕ} (l : BoxPartition (r + 1) k) : ℕ := if l.1 0 < k then 0 else 1

lemma up_lt {r k : ℕ} {l : BoxPartition (r + 1) k} (h : l.1 0 < k) (i) : (up l).1 i = l.1 i + 1 := by
  unfold up; rw [dif_pos h]

lemma up_castSucc {r k : ℕ} {l : BoxPartition (r + 1) k} (h : ¬ l.1 0 < k) (i : Fin r) :
    (up l).1 i.castSucc = l.1 i.succ := by
  unfold up; rw [dif_neg h]; simp

lemma up_last {r k : ℕ} {l : BoxPartition (r + 1) k} (h : ¬ l.1 0 < k) : (up l).1 (Fin.last r) = 0 := by
  unfold up; rw [dif_neg h]; simp

lemma top_eq {r k : ℕ} {l : BoxPartition (r + 1) k} (h : ¬ l.1 0 < k) : l.1 0 = k :=
  le_antisymm (l.2.2 0) (not_lt.mp h)

lemma up_injective {r k : ℕ} : Injective (up : BoxPartition (r + 1) k → _) := by
  intro l μ h
  have hi : ∀ i, (up l).1 i = (up μ).1 i := fun i => by rw [h]
  apply Subtype.ext
  funext i
  by_cases h1 : l.1 0 < k <;> by_cases h2 : μ.1 0 < k
  · have := hi i; rw [up_lt h1, up_lt h2] at this; omega
  · have := hi (Fin.last r); rw [up_lt h1, up_last h2] at this; omega
  · have := hi (Fin.last r); rw [up_last h1, up_lt h2] at this; omega
  · refine Fin.cases ?_ (fun i' => ?_) i
    · rw [top_eq h1, top_eq h2]
    · have := hi i'.castSucc; rwa [up_castSucc h1, up_castSucc h2] at this

lemma size_up {r k : ℕ} (l : BoxPartition (r + 1) k) :
    size (up l) + (r + 1 + k) * dl l = size l + (r + 1) := by
  unfold size dl
  by_cases h : l.1 0 < k
  · simp [up_lt h, h, Finset.sum_add_distrib]
  · rw [if_neg h, Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i => l.1 i), up_last h, top_eq h]
    simp only [up_castSucc h]; ring

/-- The quadratic potential that telescopes along Seidel orbits. -/
def pot {r k : ℕ} (l : BoxPartition (r + 1) k) : ℤ :=
  ∑ i : Fin (r + 1), (((l.1 i : ℤ) - (i : ℕ)) ^ 2 + ((r : ℤ) + 1 + k - 2 * (k + 1)) * ((l.1 i : ℤ) - (i : ℕ)))

lemma pot_up {r k : ℕ} (l : BoxPartition (r + 1) k) :
    pot (up l) - pot l = 2 * (size l : ℤ) +
      (((r : ℤ) + 1) * (1 + ((r : ℤ) + 1 + k - 2 * (k + 1))) - 2 * ∑ i : Fin (r + 1), ((i : ℕ) : ℤ)) := by
  have hs : (size l : ℤ) = ∑ i, (l.1 i : ℤ) := by unfold size; push_cast; rfl
  set b : ℤ := (r : ℤ) + 1 + k - 2 * (k + 1) with hb
  have key : ∑ i : Fin (r + 1), (((l.1 i : ℤ) - (i : ℕ) + 1) ^ 2 + b * ((l.1 i : ℤ) - (i : ℕ) + 1)) - pot l =
      2 * (size l : ℤ) + (((r : ℤ) + 1) * (1 + b) - 2 * ∑ i : Fin (r + 1), ((i : ℕ) : ℤ)) := by
    unfold pot
    rw [← hb, ← Finset.sum_sub_distrib, hs, Finset.mul_sum, Finset.mul_sum]
    have : ((r : ℤ) + 1) * (1 + b) = ∑ i : Fin (r + 1), (1 + b) := by simp
    rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← key]
  congr 1
  unfold pot
  rw [← hb]
  by_cases h : l.1 0 < k
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [up_lt h]; push_cast; ring
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (r + 1) =>
      (((l.1 i : ℤ) - (i : ℕ) + 1) ^ 2 + b * ((l.1 i : ℤ) - (i : ℕ) + 1))), up_last h, top_eq h, add_comm]
    congr 1
    · simp only [Fin.val_last, Fin.val_zero, hb]; push_cast; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [up_castSucc h]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring

/-! ### The Seidel action on Schubert classes -/

lemma sq_rec (r k : ℕ) (p : ℤ) (hp : 1 ≤ p) :
    sq (r + 1) k p = ∑ i : Fin (r + 1), (-1) ^ (i : ℕ) * Ideal.Quotient.mk (relations (r + 1) k) (chern (r + 1) i) *
      sq (r + 1) k (p - 1 - (i : ℕ)) := by
  unfold sq
  rw [sigmaInt_rec _ _ hp, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma sq_mid (m k p : ℕ) (h1 : k < p) (h2 : p < m + k) : sq m k p = 0 := by
  unfold sq
  rw [sigmaInt_nat, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨p, h1, h2, rfl⟩)

lemma sq_top (r k : ℕ) : sq (r + 1) k ((r + 1 + k : ℕ) : ℤ) = (-1) ^ r * algebraMap ℚ[X] (QH (r + 1) k) X := by
  have h : Ideal.Quotient.mk (relations (r + 1) k)
      (sigma (r + 1) (r + 1 + k) + (-1) ^ (r + 1) * MvPolynomial.C (X : ℚ[X])) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Or.inr rfl)
  rw [map_add, map_mul, map_pow, map_neg, map_one, ← algebraMap_eq] at h
  unfold sq
  rw [sigmaInt_nat]
  linear_combination h

lemma seidel (r k : ℕ) (l : BoxPartition (r + 1) k) :
    Ideal.Quotient.mk (relations (r + 1) k) (chern (r + 1) r) * schubert l =
      (X : ℚ[X]) ^ dl l • schubert (up l) := by
  have e0 : ∀ μ : BoxPartition (r + 1) k, schubert μ =
      Matrix.det (Matrix.of fun i j : Fin (r + 1) => sq (r + 1) k (((μ.1 i : ℤ) - (i : ℕ)) + (j : ℕ))) := by
    intro μ
    rw [schubert_eq]
    congr 2; ext i j; congr 1; ring
  rw [e0 l, det_shift r (sq (r + 1) k) (fun i => Ideal.Quotient.mk (relations (r + 1) k) (chern (r + 1) i))
    (sq_rec r k) _ (fun i => by have := i.is_le; omega), e0 (up l)]
  unfold dl
  by_cases h : l.1 0 < k
  · rw [if_pos h, pow_zero, one_smul]
    congr 2; ext i j; rw [up_lt h]; congr 1; push_cast; ring
  · rw [if_neg h, pow_one, smul_eq,
      det_top r (sq (r + 1) k) (algebraMap ℚ[X] (QH (r + 1) k) X)
        (fun p hp => by unfold sq; rw [sigmaInt_neg _ hp, map_zero])
        (by unfold sq; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, sigmaInt_nat, sigma_zero, map_one])]
    · congr 3; ext i j; congr 2
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [up_last h]; simp
      · rw [up_castSucc h]; simp; ring
    · intro j hj
      rw [top_eq h]
      have := sq_mid (r + 1) k (k + 1 + j) (by omega) (by omega)
      rw [← this]; congr 1
    · rw [top_eq h, ← sq_top]; congr 1; simp only [Fin.val_zero]; push_cast; ring

/-- The empty partition. -/
def zeroP (r k : ℕ) : BoxPartition (r + 1) k := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩

/-- The partition with a single row of length `k`. -/
def rowP (r k : ℕ) : BoxPartition (r + 1) k :=
  ⟨fun i => if i = 0 then k else 0, fun i j hij => by
    dsimp only
    by_cases hj : j = 0
    · subst hj; rw [Fin.le_zero_iff.mp hij]
    · simp [hj], fun i => by dsimp only; split_ifs <;> omega⟩

lemma up_rowP (r k : ℕ) : up (rowP r k) = zeroP r k := by
  have h : ¬ (rowP r k).1 0 < k := by simp [rowP]
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [up_last h]; rfl
  · rw [up_castSucc h]; simp [rowP, zeroP]

lemma schubert_zeroP (r k : ℕ) : schubert (zeroP r k) = 1 := by
  rw [schubert_eq, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [zeroP, Matrix.of_apply]
    rw [show ((0 : ℕ) : ℤ) + (i : ℕ) - (i : ℕ) = ((0 : ℕ) : ℤ) by ring]
    unfold sq; rw [sigmaInt_nat, sigma_zero, map_one]
  · intro i j hij
    have : (j : ℕ) < (i : ℕ) := hij
    simp only [zeroP, Matrix.of_apply]
    unfold sq; rw [sigmaInt_neg _ (by omega), map_zero]

end QHU

open OMA.S_arxiv_1905_05723_c2 QHU in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723_c2.main := by
  intro m k hm hk τ hhom hdef hnn
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have : Finite (BoxPartition (r + 1) k) := by
    refine Finite.of_injective (β := Fin (r + 1) → Fin (k + 1))
      (fun l i => ⟨l.1 i, Nat.lt_succ_of_le (l.2.2 i)⟩) fun l μ h => ?_
    apply Subtype.ext; funext i
    have := congrFun h i
    simpa using this
  have := Fintype.ofFinite (BoxPartition (r + 1) k)
  classical
  have hz : (zeroP r k).1 0 < k := by simp [zeroP]; omega
  have sz : size (zeroP r k) = 0 := by simp [size, zeroP]
  have sr : size (rowP r k) = k := by simp [size, rowP]
  have su : size (up (zeroP r k)) = r + 1 := by
    have := size_up (zeroP r k); rw [dl, if_pos hz, sz] at this; omega
  have ea : Ideal.Quotient.mk (relations (r + 1) k) (chern (r + 1) r) = schubert (up (zeroP r k)) := by
    have := seidel r k (zeroP r k)
    rwa [dl, if_pos hz, pow_zero, one_smul, schubert_zeroP, mul_one] at this
  refine core τ schubert size (r + 1 + k) up up_injective dl (fun l => ?_) (up (zeroP r k)) (rowP r k) (zeroP r k)
    (schubert_zeroP r k) (up_rowP r k) (by simp [dl, rowP]) (by omega) (by omega) (fun l => ?_) (fun l => ?_)
    (by omega) (scaleQ (r + 1) k) (scaleQ_smul (r + 1) k) (fun l => scaleQ_homog _ _ _ _ (hhom l))
    scaleQ_schubert (fun l => ?_) hnn ?_
  · unfold dl; split_ifs <;> simp
  · rw [← ea]; exact seidel r k l
  · rw [su]; exact size_up l
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hdef l)
    refine ⟨-y, ?_⟩
    rw [Algebra.smul_def]
    unfold q at hy
    linear_combination hy
  · intro l μ h
    have := orbit_sum (fun l => (size l : ℤ)) pot up up_injective _ pot_up l μ (fun p => by exact_mod_cast h p)
    exact_mod_cast this
