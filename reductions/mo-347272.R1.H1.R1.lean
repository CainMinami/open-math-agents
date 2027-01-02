import OMAReductions.R_mo_347272_R1

-- Reduction mo-347272.R1.H1.R1 of step mo-347272.R1.H1
-- Credit: @MonMothma1ABY

/-!
Directed walks and the elimination of marked edges

For a fixed number of pairs of vertex sets, record the number of walks of
each length from the first set to the second. The pairs can overlap and
can depend on the input. We reduce the doubling estimate to counting
these records and a separate interpolation question about polynomial pairs.

The use of marked walks and rational substitution is inspired by Q. Tang
and W. Wang, Logarithmic asymptotics for the number of graphs determined
by their spectrum, sections 2 and 5 (https://hexagonmath.org/pdf/2612.08567v1).
Their graph result concerns undirected graphs. Here the endpoints are
ordered. Each new source and sink has its own return edge, and only that
edge is varied to recover the associated walk sequence. In particular,
no symmetry of the original matrix or of its resolvent is used.

A family of 2^b different records gives 2^b different lists of characteristic
polynomials indexed by the settings of k switches. With the interpolation
estimate, replacing one switch by a common r-vertex attachment costs at
most one bit. The result has at least 2^(b-k) different characteristic
polynomials in dimension m + k*(r+2). We choose m and r to hit 2*n exactly.
-/

namespace OMA.R_mo_347272_R1_H1_R1

open OMA.S_mo_347272 Filter Matrix Polynomial

/-- Count directed walks with independently chosen input and output sets.
Each measurement is a sequence of natural numbers. The number of measurements
may depend on the requested accuracy, but stays fixed as the order grows.
Repeating rows of U and columns of V allows all pairings between two
fixed-length lists of sets to be recorded using just these diagonal entries. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ (b : ℕ) (A : Fin (2^b) → Matrix (Fin n) (Fin n) ℕ)
      (U : Fin (2^b) → Matrix (Fin k) (Fin n) ℕ)
      (V : Fin (2^b) → Matrix (Fin n) (Fin k) ℕ),
      (1-δ)*(n:ℝ)^2 ≤ b ∧ b ≤ n^2 ∧
      (∀ x i j, A x i j ≤ 1) ∧ (∀ x i j, U x i j ≤ 1) ∧ (∀ x i j, V x i j ≤ 1) ∧
      Function.Injective (fun x => fun (l : Fin k) (s : ℕ) =>
        (U x * A x ^ s * V x) l l)

/-- A single rational substitution for a finite collection of lists of
polynomial pairs. The entries are individually realizable, and need not
come from the same graph. Multiplication by the common denominator turns
the substitution into a polynomial identity. Only half the lists must
remain distinguishable, even with an arbitrarily small linear vertex budget.
A possible route is Lemma 5.1 and the one-mark substitution in Section 8
of Tang and Wang. Adding a source and sink turns a set-to-set resolvent
into a single entry with an extra factor of 1/t^2. This suggests clearing
common denominators separately for each possible background term. -/
def H2 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ (r d : ℕ), δ*n ≤ r → d + 1 ≤ n^2 →
    ∀ P : Fin (2^(d+1)) → (Fin k → Bool) → Bool → Polynomial ℂ,
      (∀ x z t, ∃ A : Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (A.charpoly = P x z t)) →
      Function.Injective P →
      ∃ (D : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (e : Fin (2^d) → Fin (2^(d+1))),
        (∀ i j, D i j = 0 ∨ D i j = 1) ∧
        Function.Injective (fun x => fun z =>
          D.charpoly * P (e x) z false + D.charmatrix.adjugate a b *
            (P (e x) z true - P (e x) z false))

section
variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
  {R : Type} [CommRing R]

/-- Affine dependence on one entry. -/
theorem edge_det (A : Matrix N N R) (i j : N) (z : R) :
    (A - Matrix.single i j z).det =
      A.det + z * ((A - Matrix.single i j 1).det - A.det) := by
  let row := fun k : N => if j = k then (-1 : R) else 0
  have upd (c : R) : A - Matrix.single i j c = A.updateRow i (A i + c • row) := by
    ext a b
    by_cases hi : i = a
    · subst a
      by_cases hj : j = b <;> simp [row, hj, sub_eq_add_neg]
    · simp [hi, Matrix.updateRow_ne (Ne.symm hi)]
  rw [upd, upd, Matrix.det_updateRow_add, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, one_smul]
  ring

/-- Clear the denominator of the effective edge by scaling just row i
and eliminating its new entries with the adjugate of the second block. -/
theorem border_det [IsDomain R] (A : Matrix N N R) (D : Matrix M M R) (h : D.det ≠ 0)
    (i j : N) (a b : M) :
    (Matrix.fromBlocks A (-Matrix.single i a 1) (-Matrix.single b j 1) D).det =
      D.det * A.det + D.adjugate a b * ((A - Matrix.single i j 1).det - A.det) := by
  let B : Matrix N M R := -Matrix.single i a 1
  let E : Matrix M N R := -Matrix.single b j 1
  let F : Matrix N M R := B * D.adjugate
  let T : Matrix N N R := Matrix.diagonal (fun x => if x = i then D.det else 1)
  have dt : T.det = D.det := by
    simp [T, Matrix.det_diagonal]
  have tb : T * B = D.det • B := by
    ext x y
    by_cases hx : x = i
    · simp [T, Matrix.diagonal_mul, hx]
    · simp [T, B, Matrix.diagonal_mul, hx, Ne.symm hx]
  have fd : F * D = T * B := by
    rw [tb]
    simp [F, Matrix.mul_assoc, Matrix.adjugate_mul]
  have fe : F * E = Matrix.single i j (D.adjugate a b) := by
    simp only [F, B, E, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    ext x y
    by_cases hx : x = i
    · subst x
      by_cases hy : y = j
      · subst y
        simp
      · simp [Ne.symm hy]
    · rw [Matrix.mul_assoc, Matrix.single_mul_apply_of_ne _ _ _ _ _ hx]
      simp [Ne.symm hx]
  have key := Matrix.det_mul (Matrix.fromBlocks T (-F) 0 1) (Matrix.fromBlocks A B E D)
  rw [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul, Matrix.one_mul,
    zero_add, zero_add, Matrix.neg_mul, Matrix.neg_mul, fd, add_neg_cancel, fe,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, dt,
    ← sub_eq_add_neg, edge_det] at key
  have scale : T * A = A.updateRow i (D.det • A i) := by
    ext x y
    by_cases hx : x = i <;> simp [T, Matrix.diagonal_mul, Matrix.updateRow_apply, hx]
  have base : (T * A).det = D.det * A.det := by
    rw [scale, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have step : (T * A - Matrix.single i j 1).det =
      D.det * A.det + ((A - Matrix.single i j 1).det - A.det) := by
    have tsub : T * (A - Matrix.single i j 1) =
        (T * A) - Matrix.single i j D.det := by
      rw [Matrix.mul_sub]
      congr 1
      ext x y
      simp only [T, Matrix.diagonal_mul, Matrix.single_apply]
      split_ifs <;> grind
    have q := Matrix.det_mul T (A - Matrix.single i j 1)
    rw [tsub, edge_det, dt, base] at q
    apply mul_left_cancel₀ h
    linear_combination q
  rw [step,base] at key
  apply mul_left_cancel₀ h
  change D.det * (Matrix.fromBlocks A B E D).det = _
  rw [← key]
  ring
end

section
variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
  {R : Type} [CommRing R]

theorem char_edge (A : Matrix N N R) (i j : N) :
    (A + Matrix.single i j 1).charmatrix =
      A.charmatrix - Matrix.single i j 1 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.single_apply, map_add]
  split <;> simp
  ring

/-- The two cross edges and the common auxiliary block replace a switch. -/
theorem edge_poly [IsDomain R] (A : Matrix N N R) (D : Matrix M M R)
    (i j : N) (a b : M) :
    (Matrix.fromBlocks A (Matrix.single i a 1) (Matrix.single b j 1) D).charpoly =
      D.charpoly * A.charpoly + D.charmatrix.adjugate a b *
        ((A + Matrix.single i j 1).charpoly - A.charpoly) := by
  simp only [Matrix.charpoly, Matrix.charmatrix_fromBlocks, Matrix.map_single, map_one, char_edge]
  exact border_det _ _ D.charpoly_monic.ne_zero _ _ _ _

/-- The difference of the two settings gives an oriented cofactor. -/
theorem toggle (A : Matrix N N R) (i j : N) :
    (A + Matrix.single i j 1).charpoly =
      A.charpoly - A.charmatrix.adjugate j i := by
  have up : A.charmatrix - Matrix.single i j 1 =
      A.charmatrix.updateRow i (A.charmatrix i + (-1 : Polynomial R) • Pi.single j 1) := by
    ext a b
    by_cases hi : i = a
    · subst a
      by_cases hj : j = b
      · subst b
        simp [sub_eq_add_neg]
      · simp [hj]
    · simp [hi, Ne.symm hi]
  rw [Matrix.charpoly, char_edge, up, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, Matrix.adjugate_apply, Matrix.charpoly]
  ring

end

section
variable {N : Type} [Fintype N] [DecidableEq N] {R : Type} [CommRing R]

theorem leading [Nontrivial R] (A : Matrix N N R) :
    A.charpoly.coeff (Fintype.card N) = 1 := by
  rw [← A.charpoly_natDegree_eq_dim, Polynomial.coeff_natDegree]
  exact A.charpoly_monic

/-- The top coefficient vanishes, even after multiplying by a power of A. -/
theorem low [Nontrivial R] (A : Matrix N N R) (i j : N) (s : ℕ) :
    (((A ^ s).map Polynomial.C * A.charmatrix.adjugate) i j).coeff (Fintype.card N) = 0 := by
  rw [Matrix.mul_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x _
  have h := congrArg (fun p : Polynomial R => p.coeff (Fintype.card N)) (toggle A j x)
  rw [leading, Polynomial.coeff_sub, leading] at h
  have z := sub_eq_self.mp h.symm
  rw [Matrix.map_apply, Polynomial.coeff_C_mul, z, mul_zero]

/-- Shift the walk length by one using the adjugate identity. -/
theorem walk_step (A : Matrix N N R) (i j : N) (s : ℕ) :
    ((A ^ (s+1)).map Polynomial.C * A.charmatrix.adjugate) i j =
      X * ((A ^ s).map Polynomial.C * A.charmatrix.adjugate) i j -
        A.charpoly * Polynomial.C ((A ^ s) i j) := by
  have e := congrArg (fun M : Matrix N N (Polynomial R) =>
    ((A^s).map Polynomial.C * M) i j) A.charmatrix.mul_adjugate
  rw [← Matrix.mul_assoc, Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at e
  rw [pow_succ, Matrix.map_mul, eq_sub_iff_add_eq, add_comm]
  have diag : (A ^ s).map Polynomial.C * Matrix.diagonal (fun _ => X) =
      (X : Polynomial R) • (A ^ s).map Polynomial.C := by
    apply Matrix.ext
    intro x y
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.scalar_apply, RingHom.mapMatrix_apply, diag, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at e
  exact (sub_eq_iff_eq_add.mp e).symm

/-- Knowing both switch settings recovers every walk count in the reverse
direction. At each step the top coefficient determines the term to subtract. -/
theorem recover_walk [Nontrivial R] (A B : Matrix N N R) (i j : N)
    (p : A.charpoly = B.charpoly)
    (q : (A + Matrix.single j i 1).charpoly = (B + Matrix.single j i 1).charpoly)
    (s : ℕ) : (A^s) i j = (B^s) i j := by
  rw [toggle, toggle, p] at q
  have aux (k : ℕ) :
      ((A ^ k).map Polynomial.C * A.charmatrix.adjugate) i j =
        ((B ^ k).map Polynomial.C * B.charmatrix.adjugate) i j ∧
      (A^k) i j = (B^k) i j := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C),
        Matrix.one_mul, Matrix.one_mul]
      exact ⟨sub_right_inj.mp q, rfl⟩
    | succ k ih =>
      have h : ((A ^ (k+1)).map Polynomial.C * A.charmatrix.adjugate) i j =
          ((B ^ (k+1)).map Polynomial.C * B.charmatrix.adjugate) i j := by
        rw [walk_step, walk_step, ih.1, ih.2, p]
      refine ⟨h, ?_⟩
      have la := low A i j (k+1+1)
      have lb := low B i j (k+1+1)
      rw [walk_step, h, Polynomial.coeff_sub, Polynomial.coeff_mul_C, leading, one_mul,
        sub_eq_zero] at la
      rw [walk_step, Polynomial.coeff_sub, Polynomial.coeff_mul_C, leading, one_mul,
        sub_eq_zero] at lb
      exact la.symm.trans lb
  exact (aux s).2

end

/-- A source and a sink turn a walk between two sets into a walk of
length two more between single vertices. The sink has no outgoing edges. -/
theorem input_output {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (U : Matrix (Fin k) (Fin n) ℕ) (V : Matrix (Fin n) (Fin k) ℕ)
    (ha : ∀ i j, A i j ≤ 1) (hu : ∀ i j, U i j ≤ 1) (hv : ∀ i j, V i j ≤ 1) :
    ∃ B : Matrix (Fin k ⊕ (Fin n ⊕ Fin k)) (Fin k ⊕ (Fin n ⊕ Fin k)) ℕ,
      (∀ i j, B i j ≤ 1) ∧
      (∀ l, B (Sum.inr (Sum.inr l)) (Sum.inl l) = 0) ∧
      ∀ (l : Fin k) (s : ℕ), (B ^ (s+2)) (Sum.inl l) (Sum.inr (Sum.inr l)) =
        (U * A ^ s * V) l l := by
  let B := Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℕ)
    (Matrix.fromCols U (0 : Matrix (Fin k) (Fin k) ℕ))
    (0 : Matrix (Fin n ⊕ Fin k) (Fin k) ℕ)
    (Matrix.fromBlocks A V (0 : Matrix (Fin k) (Fin n) ℕ) (0 : Matrix (Fin k) (Fin k) ℕ))
  refine ⟨B, ?_, fun _ => rfl, ?_⟩
  · rintro (i|i|i) (j|j|j) <;> first | exact ha _ _ | exact hu _ _ | exact hv _ _ | exact Nat.zero_le _
  intro l s
  have no (q : ℕ) (j : Fin k) : (B^(q+1)) (Sum.inl l) (Sum.inl j) = 0 := by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun x _ => by cases x <;> simp [B])
  have mid (q : ℕ) (j : Fin n) :
      (B^(q+1)) (Sum.inl l) (Sum.inr (Sum.inl j)) = (U * A^q) l j := by
    induction q generalizing j with
    | zero => rw [pow_zero, Matrix.mul_one, pow_one]; rfl
    | succ q ih =>
      rw [pow_succ B, pow_succ A, ← Matrix.mul_assoc, Matrix.mul_apply,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [no, ih, zero_mul, Finset.sum_const_zero, zero_add]
      simp [B]
  rw [pow_succ B (s+1), Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Matrix.mul_apply]
  simp only [no, mid, zero_mul, Finset.sum_const_zero, zero_add]
  simp [B]

/-- Number the enlarged graph and transport its counts to the complex field. -/
theorem mark_walks {n k b : ℕ} (A : Fin (2^b) → Matrix (Fin n) (Fin n) ℕ)
    (U : Fin (2^b) → Matrix (Fin k) (Fin n) ℕ)
    (V : Fin (2^b) → Matrix (Fin n) (Fin k) ℕ)
    (ha : ∀ x i j, A x i j ≤ 1) (hu : ∀ x i j, U x i j ≤ 1) (hv : ∀ x i j, V x i j ≤ 1)
    (hi : Function.Injective (fun x => fun (l : Fin k) (s : ℕ) =>
      (U x * A x ^ s * V x) l l)) :
    ∃ (T : Fin (2^b) → Matrix (Fin (k+(n+k))) (Fin (k+(n+k))) ℂ)
      (u v : Fin k → Fin (k+(n+k))),
      (∀ x i j, T x i j = 0 ∨ T x i j = 1) ∧
      (∀ x l, T x (u l) (v l) = 0) ∧
      Function.Injective (fun l => (u l, v l)) ∧
      Function.Injective (fun x => fun (l : Fin k) (s : ℕ) => (T x ^ s) (v l) (u l)) := by
  choose B bits empty path using fun x => input_output (A x) (U x) (V x) (ha x) (hu x) (hv x)
  let e : Fin k ⊕ (Fin n ⊕ Fin k) ≃ Fin (k+(n+k)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let T := fun x => (Matrix.reindexAlgEquiv ℂ ℂ e) ((B x).map (Nat.castRingHom ℂ))
  let u := fun l => e (Sum.inr (Sum.inr l))
  let v := fun l => e (Sum.inl l)
  refine ⟨T, u, v, ?_, ?_, ?_, ?_⟩
  · intro x i j
    have a := bits x (e.symm i) (e.symm j)
    change ((B x (e.symm i) (e.symm j) : ℕ) : ℂ) = 0 ∨
      ((B x (e.symm i) (e.symm j) : ℕ) : ℂ) = 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a with h|h <;> simp [h]
  · intro x l
    simp [T, u, v, Matrix.reindex_apply, empty]
  · intro i j he
    exact Sum.inl.inj (e.injective (congrArg Prod.snd he))
  · intro x y he
    apply hi
    funext l s
    have q := congrFun (congrFun he l) (s+2)
    have val (z) : (T z ^ (s+2)) (v l) (u l) =
        ((U z * A z ^ s * V z) l l : ℕ) := by
      unfold T
      rw [← _root_.map_pow, ← Matrix.map_pow]
      simp [u, v, Matrix.reindex_apply, path]
    simp only [val] at q
    exact_mod_cast q

/-- Independently set each vacant return edge to zero or one. Comparing
the all-zero setting with each single change recovers the original data. -/
theorem cube {n k b : ℕ} (A : Fin (2^b) → Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin k → Fin n) (bits : ∀ x i j, A x i j = 0 ∨ A x i j = 1)
    (vac : ∀ x l, A x (u l) (v l) = 0)
    (dist : Function.Injective (fun l => (u l, v l)))
    (walk : Function.Injective (fun x => fun (l : Fin k) (s : ℕ) => (A x ^ s) (v l) (u l))) :
    ∃ M : Fin (2^b) → (Fin k → Bool) → Matrix (Fin n) (Fin n) ℂ,
      (∀ x z i j, M x z i j = 0 ∨ M x z i j = 1) ∧
      (∀ x z l, M x (Function.update z l true) =
        M x (Function.update z l false) + Matrix.single (u l) (v l) 1) ∧
      Function.Injective (fun x => fun z => (M x z).charpoly) := by
  classical
  let M := fun x (z : Fin k → Bool) => Matrix.of fun i j =>
    if ∃ l, u l = i ∧ v l = j ∧ z l = true then (1 : ℂ) else A x i j
  have active (x) (z : Fin k → Bool) (l) : M x z (u l) (v l) = if z l then 1 else 0 := by
    simp only [M, Matrix.of_apply]
    have eqv : (∃ p, u p = u l ∧ v p = v l ∧ z p = true) ↔ z l = true := by
      constructor
      · rintro ⟨p,hu,hv,hz⟩
        have eq : p = l := dist (Prod.ext hu hv)
        exact eq ▸ hz
      exact fun h => ⟨l,rfl,rfl,h⟩
    simp only [eqv, vac]
  have sw (x) (z : Fin k → Bool) (l) : M x (Function.update z l true) =
      M x (Function.update z l false) + Matrix.single (u l) (v l) 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : u l = i ∧ v l = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [active]
    · have aux (t : Bool) :
          (∃ p, u p = i ∧ v p = j ∧ Function.update z l t p = true) ↔
          (∃ p, u p = i ∧ v p = j ∧ z p = true) := by
        constructor <;> rintro ⟨p,hu,hv,hz⟩ <;>
          have hp : p ≠ l := by rintro rfl; exact h ⟨hu,hv⟩
        · exact ⟨p,hu,hv,by simpa [hp] using hz⟩
        · exact ⟨p,hu,hv,by simpa [hp] using hz⟩
      simp only [M, Matrix.of_apply, aux, Matrix.add_apply, Matrix.single_apply, h,
        if_false, add_zero]
  refine ⟨M, ?_, sw, ?_⟩
  · intro x z i j
    simp only [M, Matrix.of_apply]
    split
    · exact Or.inr rfl
    · exact bits x i j
  · let z : Fin k → Bool := fun _ => false
    have base (x) : M x z = A x := by
      ext i j
      simp [M, z]
    have changeOne (x l) : M x (Function.update z l true) =
        A x + Matrix.single (u l) (v l) 1 := by
      have hz : Function.update z l false = z := by
        exact Function.update_eq_self l z
      rw [sw, hz, base]
    intro x y h
    apply walk
    funext l s
    have e0 := congrFun h z
    have e1 := congrFun h (Function.update z l true)
    simp only [base] at e0
    simp only [changeOne] at e1
    exact recover_walk (A x) (A y) (v l) (u l) e0 e1 s

theorem join_bits {N M : Type} [DecidableEq N] [DecidableEq M]
    (A : Matrix N N ℂ) (D : Matrix M M ℂ) (i j : N) (a b : M)
    (ha : ∀ x y, A x y = 0 ∨ A x y = 1) (hd : ∀ x y, D x y = 0 ∨ D x y = 1) :
    ∀ x y, (Matrix.fromBlocks A (Matrix.single i a 1) (Matrix.single b j 1) D) x y = 0 ∨
      (Matrix.fromBlocks A (Matrix.single i a 1) (Matrix.single b j 1) D) x y = 1 := by
  rintro (x|x) (y|y)
  · exact ha _ _
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.single_apply]
    split <;> simp
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.single_apply]
    split <;> simp
  · exact hd _ _

theorem join_single {N M : Type} [DecidableEq N] [DecidableEq M]
    (A : Matrix N N ℂ) (D : Matrix M M ℂ) (B : Matrix N M ℂ) (E : Matrix M N ℂ)
    (i j : N) :
    Matrix.fromBlocks (A + Matrix.single i j 1) B E D =
      Matrix.fromBlocks A B E D + Matrix.single (Sum.inl i) (Sum.inl j) 1 := by
  apply Matrix.ext
  rintro (x|x) (y|y) <;> simp [Matrix.single_apply]

theorem reindex_plus {N M : Type} [DecidableEq N] [DecidableEq M] (e : N ≃ M)
    (A : Matrix N N ℂ) (i j : N) :
    Matrix.reindex e e (A + Matrix.single i j 1) =
      Matrix.reindex e e A + Matrix.single (e i) (e j) 1 := by
  apply Matrix.ext
  intro x y
  simp [Matrix.reindex_apply, Matrix.single_apply, e.eq_symm_apply]
/-- Apply the same attachment at every setting of the remaining switches.
Retain the subfamily supplied by the interpolation estimate. -/
theorem remove_one {k n r d : ℕ} (δ : ℝ)
    (hn : ∀ (r d : ℕ), δ*n ≤ r → d+1 ≤ n^2 →
      ∀ P : Fin (2^(d+1)) → (Fin k → Bool) → Bool → Polynomial ℂ,
        (∀ x z t, ∃ A : Matrix (Fin n) (Fin n) ℂ,
          (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (A.charpoly = P x z t)) →
        Function.Injective P →
        ∃ (D : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (e : Fin (2^d) → Fin (2^(d+1))),
          (∀ i j, D i j = 0 ∨ D i j = 1) ∧
          Function.Injective (fun x => fun z =>
            D.charpoly * P (e x) z false + D.charmatrix.adjugate a b *
              (P (e x) z true - P (e x) z false)))
    (hr : δ*n ≤ r) (hd : d+1 ≤ n^2)
    (A : Fin (2^(d+1)) → (Fin (k+1) → Bool) → Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin (k+1) → Fin n)
    (bits : ∀ x z i j, A x z i j = 0 ∨ A x z i j = 1)
    (sw : ∀ x z l, A x (Function.update z l true) =
      A x (Function.update z l false) + Matrix.single (u l) (v l) 1)
    (inj : Function.Injective (fun x => fun z => (A x z).charpoly)) :
    ∃ (M : Fin (2^d) → (Fin k → Bool) → Matrix (Fin (n+r)) (Fin (n+r)) ℂ)
      (u' v' : Fin k → Fin (n+r)),
      (∀ x z i j, M x z i j = 0 ∨ M x z i j = 1) ∧
      (∀ x z l, M x (Function.update z l true) =
        M x (Function.update z l false) + Matrix.single (u' l) (v' l) 1) ∧
      Function.Injective (fun x => fun z => (M x z).charpoly) := by
  let front := fun (t : Bool) (z : Fin k → Bool) => Fin.cons (α := fun _ => Bool) t z
  let P := fun x z t => (A x (front t z)).charpoly
  have ip : Function.Injective P := by
    intro x y hxy
    apply inj
    funext z
    have q := congrFun (congrFun hxy (Fin.tail z)) (z 0)
    simpa only [P, front, Fin.cons_self_tail] using q
  obtain ⟨D,a,b,e,db,di⟩ := hn r d hr hd P
    (fun x z t => ⟨_,bits x (front t z),rfl⟩) ip
  let f : Fin n ⊕ Fin r ≃ Fin (n+r) := finSumFinEquiv
  let B := Matrix.single (u 0) a (1:ℂ)
  let E := Matrix.single b (v 0) (1:ℂ)
  let M := fun x z =>
    Matrix.reindex f f (Matrix.fromBlocks (A (e x) (front false z)) B E D)
  refine ⟨M, fun l => f (Sum.inl (u l.succ)), fun l => f (Sum.inl (v l.succ)), ?_, ?_, ?_⟩
  · intro x z i j
    exact join_bits _ D (u 0) (v 0) a b (bits _ _) db (f.symm i) (f.symm j)
  · intro x z l
    simp only [M, front, Fin.cons_update, sw, join_single, reindex_plus]
  · have rel (x z) : (M x z).charpoly =
        D.charpoly * P (e x) z false + D.charmatrix.adjugate a b *
          (P (e x) z true - P (e x) z false) := by
      have update (t : Bool) : Function.update (front false z) 0 t = front t z := by
        funext l
        cases l using Fin.cases <;> simp [front]
      have s := sw (e x) (front false z) 0
      rw [update,update] at s
      simp only [M, B, E, P, Matrix.charpoly_reindex, edge_poly, s]
    simp_rw [rel]
    exact di

/-- Remove k switches, adding k*r vertices and losing at most k bits. -/
theorem eliminate (mix : H2) (δ : ℝ) (hp : 0 < δ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), δ*((n+k*r:ℕ):ℝ) ≤ r → d+k ≤ n^2 →
      ∀ (A : Fin (2^(d+k)) → (Fin k → Bool) → Matrix (Fin n) (Fin n) ℂ)
        (u v : Fin k → Fin n),
      (∀ x z i j, A x z i j = 0 ∨ A x z i j = 1) →
      (∀ x z l, A x (Function.update z l true) =
        A x (Function.update z l false) + Matrix.single (u l) (v l) 1) →
      Function.Injective (fun x => fun z => (A x z).charpoly) →
      ∃ M : Fin (2^d) → Matrix (Fin (n+k*r)) (Fin (n+k*r)) ℂ,
        (∀ x i j, M x i j = 0 ∨ M x i j = 1) ∧
        Function.Injective (fun x => (M x).charpoly) := by
  induction k with
  | zero =>
    filter_upwards with n
    intro r d _ _ A u v bits _ inj
    rw [zero_mul, add_zero]
    let z : Fin 0 → Bool := fun _ => false
    refine ⟨fun x => A x z, fun x => bits x z, ?_⟩
    intro x y e
    apply inj
    funext w
    rw [Subsingleton.elim w z]
    exact e
  | succ k ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp ih
    filter_upwards [eventually_ge_atTop N, mix k δ hp] with n hn step
    intro r d hr hd A u v bits sw inj
    have hr' : δ*(n:ℝ) ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) hr
      exact_mod_cast Nat.le_add_right n (k.succ*r)
    obtain ⟨B, U, V, hB, sB, iB⟩ :=
      remove_one (k := k) (d := d+k) δ step hr' hd A u v bits sw inj
    have eql : n + k.succ * r = n+r+k*r := by rw [Nat.succ_mul]; omega
    rw [eql] at hr ⊢
    exact hN (n+r) (by omega) r d hr
      (le_trans (by omega : d+k ≤ n^2) (Nat.pow_le_pow_left (by omega) 2))
      B U V hB sB iB

/-- Reserve the vertices for all endpoints and attachments, including rounding. -/
theorem room (k : ℕ) (η : ℝ) (hη : 0 < η) (small : η ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∃ r m : ℕ,
      n ≤ m ∧ k+(m+k) + k*r = 2*n ∧
      (η / (4*((k:ℝ)+1)))*((2*n:ℕ):ℝ) ≤ r ∧
      ∀ b : ℕ, (1-η)*(m:ℝ)^2 ≤ b →
        k ≤ b ∧ (4-9*η)*(n:ℝ)^2 ≤ ((b-k:ℕ):ℝ) := by
  let δ := η / (4*((k:ℝ)+1))
  have pd : 0 < δ := by unfold δ; positivity
  have eq : δ * (4*((k:ℝ)+1)) = η := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (3/δ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have large := (div_le_iff₀ pd).mp (hN.trans (by exact_mod_cast hn : (N:ℝ) ≤ n))
  let r := ⌈δ*((2*n:ℕ):ℝ)⌉₊
  have lo : δ*((2*n:ℕ):ℝ) ≤ r := Nat.le_ceil _
  have hi : (r:ℝ) < δ*((2*n:ℕ):ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  push_cast at hi
  have kr : (k:ℝ)*(r+2) ≤ η*n := by
    rw [← eq]
    nlinarith [mul_le_mul_of_nonneg_left (show (r:ℝ)+2 ≤ δ*4*n by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) k)]
  have le : k*(r+2) ≤ n := by
    have q : (k:ℝ)*(r+2) ≤ n := kr.trans (by nlinarith)
    exact_mod_cast q
  let m := 2*n - k*(r+2)
  have e : m+k*(r+2) = 2*n := Nat.sub_add_cancel (by omega)
  have side : k+(m+k)+k*r = 2*n := by rw [Nat.mul_add] at e; omega
  refine ⟨r, m, by omega, side, lo, ?_⟩
  intro b hb
  have ec : (m:ℝ) + k*(r+2) = 2*n := by exact_mod_cast e
  have cost : (k:ℝ) ≤ η*(n:ℝ)^2 := by
    have rp : (0:ℝ) ≤ r := by positivity
    have kr2 : 0 ≤ (k:ℝ)*r := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hη.le]
  have g : (4-8*η)*(n:ℝ)^2 ≤ b := by
    have low : (4-4*η)*(n:ℝ)^2 ≤ (m:ℝ)^2 := by
      nlinarith [sq_nonneg ((m:ℝ)-2*n), mul_le_mul_of_nonneg_right kr (Nat.cast_nonneg (α:=ℝ) n)]
    have upper : (m:ℝ)^2 ≤ 4*(n:ℝ)^2 := by
      have q : (m:ℝ) ≤ 2*n := by nlinarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left upper hη.le]
  have kb : k ≤ b := by
    have t : (k:ℝ) ≤ b := by
      nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (n:ℝ))]
    exact_mod_cast t
  refine ⟨kb, ?_⟩
  rw [Nat.cast_sub kb]
  linarith

/-- The zero matrix supplies a class and every class has a binary representative. -/
theorem class_bounds (n : ℕ) : 0 < f n ∧ f n ≤ 2^(n^2) := by
  classical
  let b : (Fin n → Fin n → Bool) → ZeroOneMat n := fun u =>
    ⟨Matrix.of fun i j => if u i j then 1 else 0, by
      intro i j
      simp only [Matrix.of_apply]
      split <;> simp⟩
  have hb : Function.Surjective b := by
    intro M
    refine ⟨fun i j => decide (M.1 i j = 1), ?_⟩
    apply Subtype.ext
    ext i j
    rcases M.2 i j with h|h <;> simp [b,h]
  have hs := (Quot.mk_surjective (r := Similar n)).comp hb
  unfold f
  have : Finite (Quot (Similar n)) := Finite.of_surjective _ hs
  constructor
  · have : Nonempty (Quot (Similar n)) := ⟨Quot.mk _ (b (fun _ _ => false))⟩
    exact Nat.card_pos
  refine (Nat.card_le_card_of_surjective _ hs).trans ?_
  simp [Nat.card_eq_fintype_card, ← pow_mul, sq]

/-- The characteristic polynomial descends to the specified quotient. -/
theorem spectrum_lower {n : ℕ} {ι : Type} [Finite ι]
    (A : ι → ZeroOneMat n)
    (hinj : Function.Injective (fun i => (A i).1.charpoly)) :
    Nat.card ι ≤ f n := by
  classical
  let c : Quot (Similar n) → Polynomial ℂ :=
    Quot.lift (fun X => X.1.charpoly) (by
      rintro X Y ⟨P,h⟩
      rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul])
  have : Finite (Quot (Similar n)) := Nat.finite_of_card_ne_zero (class_bounds n).1.ne'
  refine Nat.card_le_card_of_injective (fun i => Quot.mk (Similar n) (A i)) ?_
  exact fun i j h => hinj (congrArg c h)

theorem doubling_of_many (ε : ℝ) (n : ℕ) {b : ℕ}
    (hb : (4-ε)*(n:ℝ)^2 ≤ (b:ℝ)) (h : 2^b ≤ f (2*n)) :
    2*(Real.log (f n) / Real.log 2) + (2-ε)*(n:ℝ)^2 ≤ Real.log (f (2*n)) / Real.log 2 := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ub : Real.log (f n) / Real.log 2 ≤ (n:ℝ)^2 := by
    have l := Real.log_le_log (Nat.cast_pos.mpr (class_bounds n).1 : (0:ℝ) < f n)
      (show (f n:ℝ) ≤ 2^(n^2) by exact_mod_cast (class_bounds n).2)
    rw [Real.log_pow] at l
    apply (div_le_iff₀ logpos).mpr
    exact_mod_cast l
  have l := Real.log_le_log (show (0:ℝ) < 2^b by positivity)
    (show (2:ℝ)^b ≤ f (2*n) by exact_mod_cast h)
  rw [Real.log_pow] at l
  exact le_trans (by linarith : _ ≤ (b:ℝ)) ((le_div_iff₀ logpos).mpr l)

theorem main : H1 → H2 → OMA.R_mo_347272_R1.H1 := by
  intro data mix ε pos
  let η := min (ε/9) (1/4)
  have hp : 0 < η := lt_min (by linarith) (by norm_num)
  have he : 9*η ≤ ε := by linarith [min_le_left (ε/9) (1/4)]
  obtain ⟨k, obs⟩ := data η hp
  let δ := η / (4*((k:ℝ)+1))
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp obs
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eliminate mix δ pd k)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop L,
    room k η hp (min_le_right _ _)] with n hn hl space
  obtain ⟨r,m,hm,eq,hr,cost⟩ := space
  obtain ⟨b,B,U,V,hb,ub,ab,bu,bv,io⟩ := hK m (by omega)
  obtain ⟨kb,lowb⟩ := cost b hb
  obtain ⟨A,u,v,bits,vac,dist,walk⟩ := mark_walks B U V ab bu bv io
  obtain ⟨M,mb,sw,mi⟩ := cube A u v bits vac dist walk
  have hi : b-k+k ≤ (k+(m+k))^2 :=
    le_trans (by omega : b-k+k ≤ m^2) (Nat.pow_le_pow_left (by omega) 2)
  have res := hL (k+(m+k)) (by omega) r (b-k) (by rwa [eq]) hi
  rw [Nat.sub_add_cancel kb] at res
  have out := res M u v mb sw mi
  rw [eq] at out
  obtain ⟨T, binary, sep⟩ := out
  have many := spectrum_lower (ι := Fin (2^(b-k))) (n := 2*n)
    (fun x => ⟨T x, binary x⟩) sep
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at many
  apply doubling_of_many ε n _ many
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ))]

end OMA.R_mo_347272_R1_H1_R1
