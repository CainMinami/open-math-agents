import OMAStatements.S_mo_364759
import Mathlib

namespace OMA.P_mo_364759

open Matrix OMA.S_mo_364759

variable {n : ℕ}

lemma realify_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A * B) = realify A * realify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, realify]
  fin_cases a <;> fin_cases b <;>
    simp [Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib, sub_eq_add_neg,
      Finset.sum_neg_distrib] <;> ring

lemma realify_one : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> by_cases h' : a = b <;> simp [h, h']

lemma realify_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    realify Aᴴ = (realify A)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp

lemma realify_mem_orth {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ unitaryGroup (Fin n) ℂ) :
    realify A ∈ orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, ← realify_conjTranspose, ← realify_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hA, realify_one]

lemma diag_mem_U (d : Fin n → ℂ) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ ↔ ∀ i, d i * (starRingEnd ℂ) (d i) = 1 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_eq_diagonal_iff]
  rfl

lemma diag_mem_SU (d : Fin n → ℂ) :
    diagonal d ∈ specialUnitaryGroup (Fin n) ℂ ↔
      (∀ i, d i * (starRingEnd ℂ) (d i) = 1) ∧ ∏ i, d i = 1 := by
  rw [mem_specialUnitaryGroup_iff, diag_mem_U, det_diagonal]

/-- The complex linear part of the block `(i, j)` of a real matrix (times 2). -/
def cA (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) : ℂ :=
  ⟨G (i, 0) (j, 0) + G (i, 1) (j, 1), G (i, 1) (j, 0) - G (i, 0) (j, 1)⟩

/-- The complex antilinear part of the block `(i, j)` of a real matrix (times 2). -/
def cB (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) : ℂ :=
  ⟨G (i, 0) (j, 0) - G (i, 1) (j, 1), G (i, 1) (j, 0) + G (i, 0) (j, 1)⟩

lemma block_eq (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d d' : Fin n → ℂ)
    (h : G * realify (diagonal d) = realify (diagonal d') * G) (i j : Fin n) :
    cA G i j * d j = d' i * cA G i j ∧
      cB G i j * (starRingEnd ℂ) (d j) = d' i * cB G i j := by
  have e := fun a b => congrFun (congrFun h (i, a)) (j, b)
  simp only [Fin.forall_fin_two] at e
  simp [Matrix.mul_apply, Fintype.sum_prod_type, realify, diagonal_apply, apply_ite Complex.re,
    apply_ite Complex.im, Finset.sum_add_distrib] at e
  obtain ⟨⟨_, _⟩, _, _⟩ := e
  constructor <;> apply Complex.ext <;> simp [cA, cB] <;> linarith

lemma entries_zero (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n)
    (hA : cA G i j = 0) (hB : cB G i j = 0) : ∀ a b, G (i, a) (j, b) = 0 := by
  intro a b
  simp [cA, cB, Complex.ext_iff] at hA hB
  fin_cases a <;> fin_cases b <;> simp <;> linarith [hA.1, hA.2, hB.1, hB.2]

/-- What the normalizer condition gives for the blocks. -/
def Hyp (A B : Fin n → Fin n → ℂ) : Prop :=
  ∀ d : Fin n → ℂ, (∀ i, d i * (starRingEnd ℂ) (d i) = 1) → ∏ i, d i = 1 →
    ∃ d' : Fin n → ℂ, ∏ i, d' i = 1 ∧
      ∀ i j, (A i j ≠ 0 → d' i = d j) ∧ (B i j ≠ 0 → d' i = (starRingEnd ℂ) (d j))

/-- The test element with value `I` at `j`, `-I` at `m` and 1 elsewhere. -/
def tri (j m : Fin n) : Fin n → ℂ :=
  Pi.mulSingle j Complex.I * Pi.mulSingle m (-Complex.I)

lemma structure_lemma (hn : 3 ≤ n) (A B : Fin n → Fin n → ℂ) (H : Hyp A B)
    (hrow : ∀ i, ∃ j, A i j ≠ 0 ∨ B i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0 ∨ B i j ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i j, j ≠ σ i → A i j = 0 ∧ B i j = 0) ∧
      ((∀ i j, B i j = 0) ∨ (∀ i j, A i j = 0)) := by
  have test : ∀ j m, ∃ d' : Fin n → ℂ, ∏ i, d' i = 1 ∧ ∀ i k,
      (A i k ≠ 0 → d' i = tri j m k) ∧ (B i k ≠ 0 → d' i = (starRingEnd ℂ) (tri j m k)) :=
    fun j m => H _ (fun x => by simp [tri, Pi.mulSingle_apply]; split_ifs <;> simp)
      (by simp [tri, Finset.prod_mul_distrib])
  choose τ hτ using hrow
  have off : ∀ i j, j ≠ τ i → A i j = 0 ∧ B i j = 0 := by
    intro i j hj
    obtain ⟨m, hmj, hmi⟩ := Fin.exists_ne_and_ne_of_two_lt j (τ i) hn
    obtain ⟨d', -, h⟩ := test j m
    have e : d' i = 1 := by
      rcases (hτ i).imp (h i _).1 (h i _).2 with e | e <;>
        simp [e, tri, hj.symm, hmi.symm]
    exact ⟨by_contra fun c => by
        simpa [tri, e, hmj.symm, Complex.ext_iff] using (h i j).1 c,
      by_contra fun c => by simpa [tri, e, hmj.symm, Complex.ext_iff] using (h i j).2 c⟩
  have τb : Function.Bijective τ := Finite.surjective_iff_bijective.1 fun j => by
    obtain ⟨i, hi⟩ := hcol j
    exact ⟨i, by_contra fun c => by have := off i j (Ne.symm c); tauto⟩
  refine ⟨Equiv.ofBijective τ τb, off, ?_⟩
  by_contra! hc
  obtain ⟨⟨i, j, hB⟩, k, l, hA⟩ := hc
  obtain rfl : j = τ i := by_contra fun h => hB (off i j h).2
  obtain rfl : l = τ k := by_contra fun h => hA (off k l h).1
  have hik : k ≠ i := fun c => by
    rw [c] at hA
    obtain ⟨m, hm, -⟩ := Fin.exists_ne_and_ne_of_two_lt (τ i) (τ i) hn
    obtain ⟨d', -, h⟩ := test (τ i) m
    have := ((h i _).1 hA).symm.trans ((h i _).2 hB)
    norm_num [tri, hm.symm, Complex.ext_iff] at this
  obtain ⟨d', hp, h⟩ := test (τ k) (τ i)
  have key : d' = Pi.mulSingle k Complex.I * Pi.mulSingle i Complex.I := by
    funext x
    by_cases h1 : x = k
    · rw [h1, (h k _).1 hA]
      simp [tri, hik, τb.1.eq_iff]
    by_cases h2 : x = i
    · rw [h2, (h i _).2 hB]
      simp [tri, hik.symm, τb.1.eq_iff]
    rcases (hτ x).imp (h x _).1 (h x _).2 with e | e <;>
      simp [e, tri, h1, h2, τb.1.eq_iff]
  simp [key, Finset.prod_mul_distrib] at hp
  norm_num at hp

lemma perm_mem_U (σ : Equiv.Perm (Fin n)) : σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
  simp

/-- The matrix of the complex conjugation. -/
def cmat (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  diagonal fun p => if p.2 = 0 then 1 else -1

lemma cmat_mem (n : ℕ) : cmat n ∈ orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, cmat, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  split_ifs <;> simp

lemma hyp_of_mem (g : orthogonalGroup (Fin n × Fin 2) ℝ)
    (hg : g ∈ Subgroup.normalizer (torus n)) : Hyp (cA g.1) (cB g.1) := by
  intro d hd hp
  have hSU : diagonal d ∈ specialUnitaryGroup (Fin n) ℂ := (diag_mem_SU d).2 ⟨hd, hp⟩
  let t : orthogonalGroup (Fin n × Fin 2) ℝ := ⟨_, realify_mem_orth hSU.1⟩
  obtain ⟨d', hd', e⟩ := (Subgroup.mem_set_normalizer_iff.1 hg t).1 ⟨d, hSU, rfl⟩
  have e2 : g.1 * realify (diagonal d) = realify (diagonal d') * g.1 := by
    rw [← e]
    exact congrArg Subtype.val (inv_mul_cancel_right (g * t) g).symm
  refine ⟨d', ((diag_mem_SU d').1 hd').2, fun i j => ?_⟩
  obtain ⟨h1, h2⟩ := block_eq g.1 d d' e2 i j
  exact ⟨fun hA => mul_left_cancel₀ hA (by rw [h1, mul_comm]),
    fun hB => mul_left_cancel₀ hB (by rw [h2, mul_comm])⟩

lemma row_nonzero (g : orthogonalGroup (Fin n × Fin 2) ℝ) (i : Fin n) :
    ∃ j, cA g.1 i j ≠ 0 ∨ cB g.1 i j ≠ 0 := by
  by_contra! h
  exact (UnitaryGroup.det_isUnit g).ne_zero (det_eq_zero_of_row_eq_zero (i, 0) fun q =>
    entries_zero g.1 i q.1 (h q.1).1 (h q.1).2 0 q.2)

lemma col_nonzero (g : orthogonalGroup (Fin n × Fin 2) ℝ) (j : Fin n) :
    ∃ i, cA g.1 i j ≠ 0 ∨ cB g.1 i j ≠ 0 := by
  by_contra! h
  exact (UnitaryGroup.det_isUnit g).ne_zero (det_eq_zero_of_column_eq_zero (j, 0) fun p =>
    entries_zero g.1 p.1 j (h p.1).1 (h p.1).2 p.2 0)

lemma decomp (g : orthogonalGroup (Fin n × Fin 2) ℝ) (σ : Equiv.Perm (Fin n))
    (off : ∀ i j, j ≠ σ i → cA g.1 i j = 0 ∧ cB g.1 i j = 0) (hB : ∀ i j, cB g.1 i j = 0) :
    g ∈ Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) := by
  have hz : ∀ i j, j ≠ σ i → ∀ a b, g.1 (i, a) (j, b) = 0 :=
    fun i j h => entries_zero g.1 i j (off i j h).1 (off i j h).2
  have hb : ∀ i j, g.1 (i, 1) (j, 1) = g.1 (i, 0) (j, 0) ∧
      g.1 (i, 0) (j, 1) = -g.1 (i, 1) (j, 0) := by
    intro i j
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 (hB i j)
    simp [cB] at h1 h2
    constructor <;> linarith
  let e : Fin n → ℂ := fun i => ⟨g.1 (i, 0) (σ i, 0), g.1 (i, 1) (σ i, 0)⟩
  have he : diagonal e ∈ unitaryGroup (Fin n) ℂ := by
    rw [diag_mem_U]
    intro i
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff _ ℝ).1 g.2) (i, 0)) (i, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (σ i)] at h
    · simp [hb] at h
      rw [Complex.mul_conj]
      exact_mod_cast (Complex.normSq_mk _ _).trans h
    · exact fun l hl => by simp [hz i l hl]
  have hg : g.1 = realify (diagonal e) * realify (σ.permMatrix ℂ) := by
    rw [← realify_mul]
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : σ i = j
    · subst h
      fin_cases a <;> fin_cases b <;> simp [realify, e, hb, PEquiv.toMatrix_apply]
    · simp [realify, h, hz i j (Ne.symm h), PEquiv.toMatrix_apply]
  rw [show g = ⟨_, realify_mem_orth he⟩ * ⟨_, realify_mem_orth (perm_mem_U σ)⟩ from
    Subtype.ext hg]
  exact mul_mem (Subgroup.subset_closure (.inl (.inl ⟨e, he, rfl⟩)))
    (Subgroup.subset_closure (.inr ⟨σ, rfl⟩))

lemma mul_cmat (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) :
    cA (G * cmat n) i j = cB G i j ∧ cB (G * cmat n) i j = cA G i j := by
  constructor <;> apply Complex.ext <;>
    simp [cA, cB, cmat, Matrix.mul_diagonal, sub_eq_add_neg]

lemma mem_norm_of (g : orthogonalGroup (Fin n × Fin 2) ℝ) (f : ℂ →+* ℂ) (σ : Equiv.Perm (Fin n))
    (hf : ∀ z, f (f z) = z) (hs : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (hc : ∀ d, g.1 * realify (diagonal d) = realify (diagonal fun i => f (d (σ i))) * g.1) :
    g ∈ Subgroup.normalizer (torus n) := by
  have key : ∀ (τ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
      diagonal d ∈ specialUnitaryGroup (Fin n) ℂ →
      diagonal (fun i => f (d (τ i))) ∈ specialUnitaryGroup (Fin n) ℂ := by
    intro τ d hd
    rw [diag_mem_SU] at hd ⊢
    exact ⟨fun i => by rw [← hs, ← map_mul, hd.1, map_one],
      by rw [← map_prod, Equiv.prod_comp τ d, hd.2, map_one]⟩
  refine Subgroup.mem_set_normalizer_iff.2 fun t => ⟨?_, ?_⟩
  · rintro ⟨d, hd, e⟩
    refine ⟨_, key σ d hd, ?_⟩
    have h : g * t = ⟨_, realify_mem_orth (key σ d hd).1⟩ * g :=
      Subtype.ext ((congrArg (g.1 * ·) e).trans (hc d))
    rw [h, mul_inv_cancel_right]
  · rintro ⟨d, hd, e⟩
    refine ⟨_, key σ.symm d hd, ?_⟩
    have h := hc fun i => f (d (σ.symm i))
    simp only [hf, Equiv.symm_apply_apply] at h
    rw [← e] at h
    have h2 : ⟨_, realify_mem_orth (key σ.symm d hd).1⟩ = t := mul_left_cancel
      (Subtype.ext (h.trans (congrArg Subtype.val (inv_mul_cancel_right (g * t) g))))
    exact (congrArg Subtype.val h2).symm

lemma le_closure (hn : 3 ≤ n) (g : orthogonalGroup (Fin n × Fin 2) ℝ)
    (hg : g ∈ Subgroup.normalizer (torus n)) :
    g ∈ Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) := by
  obtain ⟨σ, off, hB | hA⟩ := structure_lemma hn _ _ (hyp_of_mem g hg)
    (row_nonzero g) (col_nonzero g)
  · exact decomp g σ off hB
  · let c : orthogonalGroup (Fin n × Fin 2) ℝ := ⟨cmat n, cmat_mem n⟩
    have hc : c ∈ Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) :=
      Subgroup.subset_closure (.inl (.inr rfl))
    refine (Subgroup.mul_mem_cancel_right _ hc).1
      (decomp (g * c) σ (fun i j h => ?_) fun i j => ?_)
    · simpa [c, mul_cmat, and_comm] using off i j h
    · simpa [c, mul_cmat] using hA i j

lemma closure_le_norm :
    Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) ≤
      Subgroup.normalizer (torus n) := by
  rw [Subgroup.closure_le]
  rintro g ((⟨e, -, he⟩ | hg) | ⟨σ, hσ⟩)
  · refine mem_norm_of g (RingHom.id ℂ) 1 (fun _ => rfl) (fun _ => rfl) fun d => ?_
    rw [he, ← realify_mul, ← realify_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]
  · refine mem_norm_of g (starRingEnd ℂ) 1 Complex.conj_conj (fun _ => rfl) fun d => ?_
    rw [show g.1 = cmat n from hg]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [cmat, diagonal_mul, mul_diagonal]
    by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;> simp [realify, hij]
  · refine mem_norm_of g (RingHom.id ℂ) σ (fun _ => rfl) (fun _ => rfl) fun d => ?_
    rw [hσ, ← realify_mul, ← realify_mul]
    congr 1
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases h : σ i = j <;> simp [h, PEquiv.toMatrix_apply, mul_comm]

end OMA.P_mo_364759

theorem OMA.solution : type_of% @OMA.S_mo_364759.main := by
  intro k _
  exact le_antisymm (OMA.P_mo_364759.le_closure (by omega)) OMA.P_mo_364759.closure_le_norm
