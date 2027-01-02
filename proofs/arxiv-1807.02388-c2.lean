import OMAStatements.S_arxiv_1807_02388_c2

open OMA.S_arxiv_1807_02388_c2

namespace OMA.P_arxiv_1807_02388_c2

def T {F : Type} [Field F] {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (m i a : Fin N) : F :=
  ∑ c, if c < m then K i c * K c a else 0

def EqE {F : Type} [Field F] (q : F) {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (i j a b : Fin N) : Prop :=
  (if i = b then q else 1) * (if i = j then q else 1) * (K i a * K j b)
    + (if i = b then (if i = j then q else 1) * (q - q⁻¹) * T K b j a else 0)
    + (if i < j then (q - q⁻¹) * ((if j = b then q else 1) * (K j a * K i b)
        + if j = b then (q - q⁻¹) * T K b i a else 0) else 0)
  = (if a = b then q else 1) * ((if a = j then q else 1) * (K i a * K j b)
        + if a = j then (q - q⁻¹) * T K j i b else 0)
    + (if a < b then (q - q⁻¹) * ((if b = j then q else 1) * (K i b * K j a)
        + if b = j then (q - q⁻¹) * T K j i a else 0) else 0)

lemma R21_mul {F : Type} [Field F] (q : F) {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
    (i j : Fin N) (c : Fin N × Fin N) :
    ((rMatrix q N).submatrix Prod.swap Prod.swap * M) (i, j) c =
      (if i = j then q else 1) * M (i, j) c + if i < j then (q - q⁻¹) * M (j, i) c else 0 := by
  have h : ∀ x : Fin N × Fin N, (rMatrix q N).submatrix Prod.swap Prod.swap (i, j) x =
      (if x = (i, j) then (if i = j then q else 1) else 0) +
      (if x = (j, i) then (if i < j then q - q⁻¹ else 0) else 0) := by
    rintro ⟨x, y⟩
    simp only [Matrix.submatrix_apply, rMatrix, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases h1 : x = i <;> by_cases h2 : y = j
    · subst h1; subst h2
      by_cases h3 : x = y
      · subst h3; simp
      · simp [h3, Ne.symm h3]
    · subst h1
      have : ¬ (j = y) := fun h => h2 h.symm
      simp only [this, h2, false_and, and_false, if_false]
      by_cases h3 : j = x ∧ x = y
      · exact absurd (h3.1.trans h3.2) this
      · have h4 : ¬ (x = j ∧ y = x) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
        simp [h3, h4]
    · subst h2
      have : ¬ (i = x) := fun h => h1 h.symm
      by_cases h3 : y = x ∧ i = y
      · exact absurd (h3.2.trans h3.1) this
      · have h4 : ¬ (x = y ∧ y = i) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
        simp only [this, h1, h4, false_and, and_false, if_false]
        by_cases h5 : y = x ∧ i = y
        · exact absurd h5 h3
        · rw [if_neg (fun h => h5 h.1)]; simp
    · have h1' : ¬ (i = x) := fun h => h1 h.symm
      have h2' : ¬ (j = y) := fun h => h2 h.symm
      simp only [h1, h1', h2', false_and, and_false, if_false, zero_add]
      by_cases h5 : x = j ∧ y = i
      · obtain ⟨rfl, rfl⟩ := h5
        simp
      · rw [if_neg (fun h => h5 ⟨h.1.1.symm, h.1.2.symm⟩), if_neg h5]
  rw [Matrix.mul_apply]
  simp only [h, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma mul_R {F : Type} [Field F] (q : F) {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
    (a b : Fin N) (r : Fin N × Fin N) :
    (M * rMatrix q N) r (a, b) =
      (if a = b then q else 1) * M r (a, b) + if a < b then (q - q⁻¹) * M r (b, a) else 0 := by
  have h : ∀ x : Fin N × Fin N, rMatrix q N x (a, b) =
      (if x = (a, b) then (if a = b then q else 1) else 0) +
      (if x = (b, a) then (if a < b then q - q⁻¹ else 0) else 0) := by
    intro x
    simp only [rMatrix, Prod.swap_prod_mk]
    by_cases h1 : x = (a, b)
    · subst h1
      by_cases h3 : a = b
      · subst h3; simp
      · simp [h3]
    · by_cases h2 : x = (b, a)
      · subst h2; simp only [h1]; simp
      · simp [h1, h2]
  rw [Matrix.mul_apply]
  simp only [h, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  congr 1
  · split_ifs <;> ring
  · split_ifs <;> ring

lemma mul_K1 {F : Type} [Field F] {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
    (K : Matrix (Fin N) (Fin N) F) (a b : Fin N) (r : Fin N × Fin N) :
    (M * Matrix.kronecker K 1 : Matrix (Fin N × Fin N) (Fin N × Fin N) F) r (a, b) = ∑ c, M r (c, b) * K c a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma K1_mul {F : Type} [Field F] {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
    (K : Matrix (Fin N) (Fin N) F) (i j : Fin N) (r : Fin N × Fin N) :
    (Matrix.kronecker K 1 * M : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (i, j) r = ∑ c, K i c * M (c, j) r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma A_entry {F : Type} [Field F] (q : F) {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (i j a b : Fin N) :
    ((rMatrix q N).submatrix Prod.swap Prod.swap * Matrix.kronecker 1 K * rMatrix q N : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (i, j) (a, b) =
    (if a = b then q else 1) * ((if i = j then q else 1) * (if i = a then K j b else 0)
        + if i < j then (q - q⁻¹) * (if j = a then K i b else 0) else 0)
    + if a < b then (q - q⁻¹) * ((if i = j then q else 1) * (if i = b then K j a else 0)
        + if i < j then (q - q⁻¹) * (if j = b then K i a else 0) else 0) else 0 := by
  rw [mul_R, R21_mul, R21_mul]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

lemma aux1 {F : Type} [Field F] (P1 P2 P3 P4 P5 P6 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] [Decidable P6] (u v w s t e1 e2 h : F) :
    (e1 * (e2 * (if P1 then v else 0) + if P3 then h * (if P2 then w else 0) else 0)
      + if P4 then h * (e2 * (if P5 then s else 0) + if P3 then h * (if P6 then t else 0) else 0) else 0) * u =
    (if P1 then e1 * e2 * (u * v) else 0) + (if P2 then (if P3 then h * (e1 * (u * w)) else 0) else 0)
      + (if P5 then e2 * h else 0) * (if P4 then s * u else 0)
      + (if P3 then (if P6 then h * h else 0) else 0) * (if P4 then t * u else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    by_cases h5 : P5 <;> by_cases h6 : P6 <;>
    simp only [h1, h2, h3, h4, h5, h6, if_true, if_false] <;> ring

lemma aux2 {F : Type} [Field F] (P1 P2 P3 P4 P5 P6 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] [Decidable P6] (u v w s t e1 e2 h : F) :
    u * (e1 * (e2 * (if P1 then v else 0) + if P4 then h * (if P5 then w else 0) else 0)
      + if P3 then h * (e2 * (if P2 then s else 0) + if P4 then h * (if P6 then t else 0) else 0) else 0) =
    (if P1 then e1 * (e2 * (u * v)) else 0) + (if P2 then (if P3 then h * (e2 * (u * s)) else 0) else 0)
      + (if P5 then e1 * h else 0) * (if P4 then u * w else 0)
      + (if P3 then (if P6 then h * h else 0) else 0) * (if P4 then u * t else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    by_cases h5 : P5 <;> by_cases h6 : P6 <;>
    simp only [h1, h2, h3, h4, h5, h6, if_true, if_false] <;> ring

lemma RE_iff {F : Type} [Field F] (q : F) {N : ℕ} (K : Matrix (Fin N) (Fin N) F) :
    ReflectionEquation q K ↔ ∀ i j a b, EqE q K i j a b := by
  have hL : ∀ i j a b, ((rMatrix q N).submatrix Prod.swap Prod.swap * Matrix.kronecker 1 K * rMatrix q N *
      Matrix.kronecker K 1 : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (i, j) (a, b) =
      (if i = b then q else 1) * (if i = j then q else 1) * (K i a * K j b)
    + (if i = b then (if i = j then q else 1) * (q - q⁻¹) * T K b j a else 0)
    + (if i < j then (q - q⁻¹) * ((if j = b then q else 1) * (K j a * K i b)
        + if j = b then (q - q⁻¹) * T K b i a else 0) else 0) := by
    intro i j a b
    rw [mul_K1]
    simp only [A_entry]
    have : ∀ c, ((if c = b then q else 1) * ((if i = j then q else 1) * (if i = c then K j b else 0)
        + if i < j then (q - q⁻¹) * (if j = c then K i b else 0) else 0)
        + if c < b then (q - q⁻¹) * ((if i = j then q else 1) * (if i = b then K j c else 0)
        + if i < j then (q - q⁻¹) * (if j = b then K i c else 0) else 0) else 0) * K c a =
        (if i = c then (if c = b then q else 1) * (if i = j then q else 1) * (K c a * K j b) else 0)
        + (if j = c then (if i < j then (q - q⁻¹) * ((if c = b then q else 1) * (K c a * K i b)) else 0) else 0)
        + (if i = b then (if i = j then q else 1) * (q - q⁻¹) else 0) * (if c < b then K j c * K c a else 0)
        + (if i < j then (if j = b then (q - q⁻¹) * (q - q⁻¹) else 0) else 0) *
          (if c < b then K i c * K c a else 0) := by
      intro c
      exact aux1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
    simp only [T]
    generalize (∑ c, if c < b then K j c * K c a else 0) = S1
    generalize (∑ c, if c < b then K i c * K c a else 0) = S2
    split_ifs <;> ring
  have hR : ∀ i j a b, (Matrix.kronecker K 1 * ((rMatrix q N).submatrix Prod.swap Prod.swap *
      Matrix.kronecker 1 K * rMatrix q N) : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (i, j) (a, b) =
      (if a = b then q else 1) * ((if a = j then q else 1) * (K i a * K j b)
        + if a = j then (q - q⁻¹) * T K j i b else 0)
    + (if a < b then (q - q⁻¹) * ((if b = j then q else 1) * (K i b * K j a)
        + if b = j then (q - q⁻¹) * T K j i a else 0) else 0) := by
    intro i j a b
    rw [K1_mul]
    simp only [A_entry]
    have : ∀ c, K i c * ((if a = b then q else 1) * ((if c = j then q else 1) * (if c = a then K j b else 0)
        + if c < j then (q - q⁻¹) * (if j = a then K c b else 0) else 0)
        + if a < b then (q - q⁻¹) * ((if c = j then q else 1) * (if c = b then K j a else 0)
        + if c < j then (q - q⁻¹) * (if j = b then K c a else 0) else 0) else 0) =
        (if c = a then (if a = b then q else 1) * ((if c = j then q else 1) * (K i c * K j b)) else 0)
        + (if c = b then (if a < b then (q - q⁻¹) * ((if c = j then q else 1) * (K i c * K j a)) else 0) else 0)
        + (if j = a then (if a = b then q else 1) * (q - q⁻¹) else 0) * (if c < j then K i c * K c b else 0)
        + (if a < b then (if j = b then (q - q⁻¹) * (q - q⁻¹) else 0) else 0) *
          (if c < j then K i c * K c a else 0) := by
      intro c
      exact aux2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
    simp only [T, eq_comm (a := j)]
    generalize (∑ c, if c < j then K i c * K c b else 0) = S1
    generalize (∑ c, if c < j then K i c * K c a else 0) = S2
    split_ifs <;> ring
  unfold ReflectionEquation EqE
  rw [Matrix.mul_assoc (Matrix.kronecker K 1), Matrix.mul_assoc (Matrix.kronecker K 1)]
  constructor
  · intro h i j a b
    rw [← hL, ← hR, h]
  · intro h
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [hL, hR]
    exact h i j a b

lemma T_eq {F : Type} [Field F] {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (m i a s : Fin N)
    (h : ∀ c, c ≠ i → c ≠ s → K i c = 0) :
    T K m i a = (if i < m then K i i * K i a else 0) + if s < m ∧ s ≠ i then K i s * K s a else 0 := by
  have : ∀ c, (if c < m then K i c * K c a else 0) =
      (if c = i then (if c < m then K i c * K c a else 0) else 0) +
      (if c = s then (if c < m ∧ c ≠ i then K i c * K c a else 0) else 0) := by
    intro c
    by_cases h1 : c = i
    · simp [h1]
    · by_cases h2 : c = s
      · simp only [h1, h2, if_true, if_false, zero_add]
        subst h2; simp [h1]
      · simp [h1, h2, h c h1 h2]
  unfold T
  rw [Finset.sum_congr rfl fun c _ => this c]
  simp [Finset.sum_add_distrib]

section fwd
variable {F : Type} [Field F] {q : F} {N : ℕ} {K : Matrix (Fin N) (Fin N) F}

lemma h_ne (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq
  field_simp at h
  linear_combination h

lemma q_ne_one (hq : q ^ 2 ≠ 1) : q - 1 ≠ 0 := by
  intro h
  apply hq
  have : q = 1 := by linear_combination h
  rw [this]; ring

lemma qi_ne_one (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) : q⁻¹ - 1 ≠ 0 := by
  intro h
  apply q_ne_one hq
  field_simp at h
  linear_combination -h

lemma f_row (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) {i a b : Fin N}
    (ha : a ≠ i) (hb : b ≠ i) (h1 : K i a ≠ 0) (h2 : K i b ≠ 0) : a = b := by
  by_contra hab
  have e := H i i a b
  simp only [EqE, hab, ha, hb, ha.symm, hb.symm, lt_irrefl, if_true, if_false, one_mul, add_zero] at e
  have h3 := mul_ne_zero h1 h2
  rcases lt_or_ge a b with h | h
  · rw [if_pos h] at e
    exact mul_ne_zero (qi_ne_one hq0 hq) h3 (by linear_combination e)
  · rw [if_neg (not_lt.mpr h)] at e
    exact mul_ne_zero (q_ne_one hq) h3 (by linear_combination e)

lemma f_row0 (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) {i a : Fin N}
    (ha : a ≠ i) (h1 : K i a ≠ 0) : ∀ c, c ≠ i → c ≠ a → K i c = 0 := by
  intro c hc hca
  by_contra h
  exact hca (f_row hq0 hq H hc ha h h1)

lemma f_min (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) {i b : Fin N}
    (hb : b ≠ i) (h1 : K i b ≠ 0) : (i < b → K i i = 0) ∧ (b < i → K b b = 0) := by
  have e := H i i i b
  have t := T_eq K i i b b (f_row0 hq0 hq H hb h1)
  simp only [EqE, hb, hb.symm, lt_irrefl, if_true, if_false, one_mul, add_zero, t, zero_add, and_true,
    ne_eq, not_false_eq_true] at e
  have hh := h_ne hq0 hq
  constructor
  · intro h
    rw [if_pos h, if_neg (not_lt.mpr h.le)] at e
    have : (q - q⁻¹) * (K i i * K i b) = 0 := by linear_combination -e
    simpa [hh, h1] using this
  · intro h
    rw [if_pos h, if_neg (not_lt.mpr h.le)] at e
    have : (q - q⁻¹) * (K b b * K i b) = 0 := by linear_combination -e
    simpa [hh, h1] using this

lemma f_A (H : ∀ i j a b, EqE q K i j a b) {i m a : Fin N} (h1 : i ≠ m) (h2 : m ≠ a) (h3 : i ≠ a) :
    K i m * K m a + (if i < m then (q - q⁻¹) * (K m m * K i a) else 0) =
      q * (K i m * K m a) + (q - q⁻¹) * T K m i a + if m < a then (q - q⁻¹) * (K i a * K m m) else 0 := by
  have e := H i m m a
  simpa only [EqE, h1, h2, h3, h1.symm, h2.symm, h3.symm, if_true, if_false, one_mul, add_zero] using e

lemma f_two (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) {i m a : Fin N}
    (h1 : i ≠ m) (h2 : m ≠ a) (h3 : i ≠ a) (hi : K i m ≠ 0) (hm : K m a ≠ 0) : False := by
  have r := f_row0 hq0 hq H h1.symm hi
  have e := f_A H h1 h2 h3
  rw [T_eq K m i a m r, r a h3.symm h2.symm] at e
  simp only [lt_irrefl, false_and, if_false, mul_zero, zero_mul, ite_self, add_zero] at e
  exact mul_ne_zero (q_ne_one hq) (mul_ne_zero hi hm) (by linear_combination -e)

lemma f_sym (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0)
    {a b : Fin N} (hab : a ≠ b) (h : K a b ≠ 0) : K b a ≠ 0 := by
  have hm := f_min hq0 hq H hab.symm h
  rcases lt_or_gt_of_ne hab with hl | hl
  · have h0 := hm.1 hl
    have : ∃ c, K c a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hd (Matrix.det_eq_zero_of_column_eq_zero a hc)
    obtain ⟨c, hc⟩ := this
    have hca : c ≠ a := by rintro rfl; exact hc h0
    by_cases hcb : c = b
    · subst hcb; exact hc
    · exact (f_two hq0 hq H hca hab hcb hc h).elim
  · have h0 := hm.2 hl
    have : ∃ c, K b c ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hd (Matrix.det_eq_zero_of_row_eq_zero b hc)
    obtain ⟨c, hc⟩ := this
    have hca : b ≠ c := by rintro rfl; exact hc h0
    by_cases hcb : a = c
    · subst hcb; exact hc
    · exact (f_two hq0 hq H hab hca hcb h hc).elim

lemma f_nest (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0)
    {a b c d : Fin N} (hab : a < b) (hcd : c < d) (hac : a < c) (h1 : K a b ≠ 0) (h2 : K c d ≠ 0) :
    d < b := by
  by_contra hdb
  have hbc : b ≠ c := by
    rintro rfl
    exact f_two hq0 hq H hab.ne hcd.ne (hab.trans hcd).ne h1 h2
  have hbd : b ≠ d := by
    rintro rfl
    exact hac.ne (f_row hq0 hq H hab.ne hcd.ne (f_sym hq0 hq H hd hab.ne h1) (f_sym hq0 hq H hd hcd.ne h2))
  have hlt : b < d := lt_of_le_of_ne (not_lt.mp hdb) hbd
  have e := H a c d b
  have had : a ≠ d := (hac.trans hcd).ne
  simp only [EqE, hab.ne, hac.ne, had, had.symm, hcd.ne, hcd.ne', hbc, hbc.symm, hbd.symm, hac, if_true,
    if_false, one_mul, add_zero, zero_add, not_lt.mpr hlt.le] at e
  exact mul_ne_zero (h_ne hq0 hq) (mul_ne_zero h2 h1) (by linear_combination e)

lemma f_B (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) {a b : Fin N} (hab : a < b) :
    T K b a a = T K a b b + K b b * K a a := by
  have e := H b a a b
  simp only [EqE, hab.ne, hab.ne', hab, if_true, if_false, one_mul, add_zero, not_lt.mpr hab.le] at e
  exact mul_left_cancel₀ (h_ne hq0 hq) (by linear_combination e)

lemma f_diag (hd : K.det ≠ 0) {u : Fin N} (hu : ∀ c, c ≠ u → K u c = 0) : K u u ≠ 0 := by
  intro h
  apply hd
  apply Matrix.det_eq_zero_of_row_eq_zero u
  intro c
  by_cases hc : c = u
  · rw [hc, h]
  · exact hu c hc

lemma T_un {u : Fin N} (hu : ∀ c, c ≠ u → K u c = 0) (m a : Fin N) :
    T K m u a = if u < m then K u u * K u a else 0 := by
  rw [T_eq K m u a u (fun c hc _ => hu c hc)]
  simp

lemma f_pos (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0)
    {a b u : Fin N} (hab : a < b) (h1 : K a b ≠ 0) (hu : ∀ c, c ≠ u → K u c = 0) : a < u ∧ u < b := by
  have hud := f_diag hd hu
  have h0 := (f_min hq0 hq H hab.ne' h1).1 hab
  have h2 := f_sym hq0 hq H hd hab.ne h1
  have hua : u ≠ a := by rintro rfl; exact h1 (hu b hab.ne')
  have hub : u ≠ b := by rintro rfl; exact h2 (hu a hab.ne)
  have ra := f_row0 hq0 hq H hab.ne' h1
  constructor
  · by_contra h
    have hl : u < a := lt_of_le_of_ne (not_lt.mp h) hua
    have e := f_B hq0 hq H hl
    rw [T_un hu, T_eq K u a a b ra, h0, if_pos hl, if_neg (not_lt.mpr hl.le),
      if_neg (fun h => absurd (hl.trans hab) (not_lt.mpr h.1.le))] at e
    exact mul_ne_zero hud hud (by linear_combination e)
  · by_contra h
    have hl : b < u := lt_of_le_of_ne (not_lt.mp h) hub.symm
    have e := f_B hq0 hq H (hab.trans hl)
    rw [T_un hu, T_eq K u a a b ra, h0, if_pos (hab.trans hl), if_pos ⟨hl, hab.ne'⟩,
      if_neg (not_lt.mpr (hab.trans hl).le)] at e
    exact mul_ne_zero h1 h2 (by linear_combination e)

lemma f_down (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0)
    {u a : Fin N} (hua : u < a) (h : ∃ b, a < b ∧ K a b ≠ 0) : ∃ b, u < b ∧ K u b ≠ 0 := by
  obtain ⟨b, hab, h1⟩ := h
  by_cases hu : ∀ c, c ≠ u → K u c = 0
  · exact absurd (f_pos hq0 hq H hd hab h1 hu).1 (not_lt.mpr hua.le)
  · push Not at hu
    obtain ⟨v, hv, h2⟩ := hu
    rcases lt_or_gt_of_ne hv with hl | hl
    · have := f_nest hq0 hq H hd hl hab (hl.trans hua) (f_sym hq0 hq H hd hv.symm h2) h1
      exact absurd (this.trans hua) (not_lt.mpr hab.le)
    · exact ⟨v, hl, h2⟩
end fwd

lemma initseg {N : ℕ} (P : Fin N → Prop) (hP : ∀ u a, u < a → P a → P u) :
    ∃ l ≤ N, ∀ a, P a ↔ (a : ℕ) < l := by
  classical
  by_cases h : ∃ k, ∃ hk : k < N, ¬ P ⟨k, hk⟩
  · obtain ⟨hk, hn⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hk.le, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · by_contra hc
      rcases Nat.lt_or_ge (Nat.find h) a with h1 | h1
      · exact hn (hP _ a h1 ha)
      · have : a = ⟨Nat.find h, hk⟩ := Fin.ext (by simp only; omega)
        exact hn (this ▸ ha)
    · have := Nat.find_min h ha
      push Not at this
      exact this a.2
  · push Not at h
    exact ⟨N, le_rfl, fun a => ⟨fun _ => a.2, fun _ => h a a.2⟩⟩

lemma f_rev {F : Type} [Field F] {q : F} {n : ℕ} {K : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0) :
    ∀ m : ℕ, ∀ a b : Fin (n + 1), (a : ℕ) = m → a < b → K a b ≠ 0 → b = a.rev := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b ham hab h1
  rcases lt_trichotomy b a.rev with h | h | h
  · exfalso
    by_cases hu : ∀ c, c ≠ a.rev → K a.rev c = 0
    · exact absurd (f_pos hq0 hq H hd hab h1 hu).2 (not_lt.mpr h.le)
    · push Not at hu
      obtain ⟨e, he, h2⟩ := hu
      rcases lt_or_gt_of_ne he with hl | hl
      · have h3 := f_sym hq0 hq H hd he.symm h2
        rcases lt_trichotomy e a with h4 | h4 | h4
        · have := ih e (by rw [← ham]; exact h4) e a.rev rfl hl h3
          exact h4.ne (Fin.rev_injective this).symm
        · subst h4
          exact h.ne (f_row hq0 hq H hab.ne' hl.ne' h1 h3)
        · exact absurd (f_nest hq0 hq H hd hab hl h4 h1 h3) (not_lt.mpr h.le)
      · exact absurd (f_nest hq0 hq H hd hab hl (hab.trans h) h1 h2) (not_lt.mpr (h.trans hl).le)
  · exact h
  · exfalso
    have hlt : b.rev < a := by
      rw [Fin.lt_def, Fin.val_rev] at *
      omega
    obtain ⟨b', hb', h2⟩ := f_down hq0 hq H hd hlt ⟨b, hab, h1⟩
    have := ih b.rev (by rw [← ham]; exact hlt) b.rev b' rfl hb' h2
    rw [Fin.rev_rev] at this
    subst this
    have := f_row hq0 hq H hb'.ne hab.ne (f_sym hq0 hq H hd hb'.ne h2) (f_sym hq0 hq H hd hab.ne h1)
    exact hlt.ne this

lemma forward {F : Type} [Field F] [CharZero F] (hsq : ∀ a : F, IsSquare a) {q : F} {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) (H : ∀ i j a b, EqE q K i j a b) (hd : K.det ≠ 0) :
    ∃ (l : ℕ) (lam mu : F) (z : Fin (n + 1) → F), 2 * l ≤ n + 1 ∧ lam ≠ 0 ∧ mu ≠ 0 ∧
      (∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) ∧ K = kMatrix l lam mu z := by
  obtain ⟨l, hlN, hl⟩ := initseg (fun a => ∃ b, a < b ∧ K a b ≠ 0) (fun u a h => f_down hq0 hq H hd h)
  have hrev := fun a b => f_rev hq0 hq H hd _ a b rfl
  have low : ∀ a : Fin (n + 1), (a : ℕ) < l → a < a.rev ∧ K a a.rev ≠ 0 ∧ K a.rev a ≠ 0 ∧ K a a = 0 := by
    intro a ha
    obtain ⟨b, hab, h1⟩ := (hl a).mpr ha
    have := hrev a b hab h1
    subst this
    exact ⟨hab, h1, f_sym hq0 hq H hd hab.ne h1, (f_min hq0 hq H hab.ne' h1).1 hab⟩
  have h2l : 2 * l ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · omega
    · have := (low ⟨l - 1, by omega⟩ (by simp only; omega)).1
      rw [Fin.lt_def, Fin.val_rev] at this
      simp only at this
      omega
  have off : ∀ a b, a ≠ b → K a b ≠ 0 → b = a.rev ∧ ((a : ℕ) < l ∨ (b : ℕ) < l) := by
    intro a b hab h
    rcases lt_or_gt_of_ne hab with h1 | h1
    · exact ⟨hrev a b h1 h, Or.inl ((hl a).mp ⟨b, h1, h⟩)⟩
    · have h2 := f_sym hq0 hq H hd hab h
      have h3 := hrev b a h1 h2
      exact ⟨by rw [h3, Fin.rev_rev], Or.inr ((hl b).mp ⟨a, h1, h2⟩)⟩
  have mid : ∀ u : Fin (n + 1), l ≤ u → (u : ℕ) + l < n + 1 → ∀ c, c ≠ u → K u c = 0 := by
    intro u h1 h2 c hc
    by_contra h
    obtain ⟨h3, h4⟩ := off u c hc.symm h
    subst h3
    rw [Fin.val_rev] at h4
    omega
  have rowu : ∀ a : Fin (n + 1), (a : ℕ) < l → ∀ c, c ≠ a.rev → c ≠ a → K a.rev c = 0 := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := low a ha
    exact f_row0 hq0 hq H h1.ne h3
  have rowl : ∀ a : Fin (n + 1), (a : ℕ) < l → ∀ c, c ≠ a → c ≠ a.rev → K a c = 0 := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := low a ha
    exact f_row0 hq0 hq H h1.ne' h2
  have midmid : ∀ u v : Fin (n + 1), l ≤ u → (u : ℕ) + l < n + 1 → l ≤ v → (v : ℕ) + l < n + 1 → u < v →
      K u u = K v v := by
    intro u v h1 h2 h3 h4 huv
    have e := f_B hq0 hq H huv
    rw [T_un (mid u h1 h2), T_un (mid v h3 h4), if_pos huv, if_neg (not_lt.mpr huv.le), zero_add] at e
    exact mul_right_cancel₀ (f_diag hd (mid u h1 h2)) e
  have midup : ∀ a u : Fin (n + 1), (a : ℕ) < l → l ≤ u → (u : ℕ) + l < n + 1 →
      K u u * K u u = K a a.rev * K a.rev a + K u u * K a.rev a.rev := by
    intro a u ha h1 h2
    have hu : u < a.rev := by rw [Fin.lt_def, Fin.val_rev]; omega
    have hau : a < u := by rw [Fin.lt_def]; omega
    have e := f_B hq0 hq H hu
    rw [T_un (mid u h1 h2), T_eq K u a.rev a.rev a (rowu a ha), if_pos hu, if_neg (not_lt.mpr hu.le),
      if_pos ⟨hau, (low a ha).1.ne⟩] at e
    linear_combination e
  have pp : ∀ a c : Fin (n + 1), (a : ℕ) < l → (c : ℕ) < l → a < c →
      K c c.rev * K c.rev c = K a a.rev * K a.rev a := by
    intro a c ha hc hac
    have h1 := (low c hc).1
    have h2 : c.rev < a.rev := Fin.rev_lt_rev.mpr hac
    have e := f_B hq0 hq H (h1.trans h2)
    rw [T_eq K a.rev c c c.rev (rowl c hc), T_eq K c a.rev a.rev a (rowu a ha), (low c hc).2.2.2,
      if_pos (h1.trans h2), if_neg (not_lt.mpr (h1.trans h2).le), if_pos ⟨h2, h1.ne'⟩,
      if_pos ⟨hac, (low a ha).1.ne⟩] at e
    simp only [mul_zero, ite_self, zero_add, add_zero] at e
    linear_combination e
  have dd : ∀ a c : Fin (n + 1), (a : ℕ) < l → (c : ℕ) < l → a < c → K c.rev c.rev = K a.rev a.rev := by
    intro a c ha hc hac
    have h1 := (low c hc).1
    have h2 : c.rev < a.rev := Fin.rev_lt_rev.mpr hac
    have h3 := h1.trans h2
    have e := f_A (q := q) H h3.ne h2.ne' h1.ne
    rw [T_eq K a.rev c c.rev c.rev (rowl c hc), (low c hc).2.2.2, rowl c hc a.rev h3.ne' h2.ne'] at e
    have h4 := lt_asymm h2
    simp only [h3, h2, h4, h1.ne', ne_eq, not_false_eq_true, and_self, if_true, if_false, zero_mul, mul_zero,
      zero_add, add_zero] at e
    have e2 := mul_left_cancel₀ (h_ne hq0 hq) e
    exact (mul_left_cancel₀ (low c hc).2.1 (by linear_combination e2)).symm
  have key : ∃ lam mu : F, lam ≠ 0 ∧ mu ≠ 0 ∧ (∀ a : Fin (n + 1), (a : ℕ) < l →
      K a a.rev * K a.rev a = -(lam * mu) ∧ K a.rev a.rev = lam + mu) ∧
      ∀ u : Fin (n + 1), l ≤ u → (u : ℕ) + l < n + 1 → K u u = lam := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · refine ⟨K 0 0, 1, f_diag hd (mid 0 (by simp [h0]) (by simp [h0])), one_ne_zero,
        fun a ha => by omega, fun u h1 h2 => ?_⟩
      rcases eq_or_ne u 0 with h | h
      · rw [h]
      · exact (midmid 0 u (by simp [h0]) (by simp [h0]) h1 h2 (Fin.pos_iff_ne_zero.mpr h)).symm
    · have hz0 : ((0 : Fin (n + 1)) : ℕ) < l := h0
      have hp := low 0 hz0
      have hpp := mul_ne_zero hp.2.1 hp.2.2.1
      have all : ∀ a : Fin (n + 1), (a : ℕ) < l →
          K a a.rev * K a.rev a = K 0 (Fin.rev 0) * K (Fin.rev 0) 0 ∧
          K a.rev a.rev = K (Fin.rev 0) (Fin.rev 0) := by
        intro a ha
        rcases eq_or_ne a 0 with h | h
        · subst h; exact ⟨rfl, rfl⟩
        · exact ⟨pp 0 a hz0 ha (Fin.pos_iff_ne_zero.mpr h), dd 0 a hz0 ha (Fin.pos_iff_ne_zero.mpr h)⟩
      generalize K 0 (Fin.rev 0) * K (Fin.rev 0) 0 = p at all hpp
      generalize K (Fin.rev 0) (Fin.rev 0) = d at all
      rcases Nat.lt_or_ge (2 * l) (n + 1) with h3 | h3
      · let u : Fin (n + 1) := ⟨l, by omega⟩
        have hu1 : l ≤ (u : ℕ) := le_rfl
        have hu2 : (u : ℕ) + l < n + 1 := by simp only [u]; omega
        have hud := f_diag hd (mid u hu1 hu2)
        have e := midup 0 u hz0 hu1 hu2
        rw [(all 0 hz0).1, (all 0 hz0).2] at e
        refine ⟨K u u, -p / K u u, hud, div_ne_zero (neg_ne_zero.mpr hpp) hud, fun a ha => ?_, ?_⟩
        · rw [(all a ha).1, (all a ha).2]
          constructor
          · field_simp
          · field_simp
            linear_combination -e
        · intro v h1 h2
          rcases lt_trichotomy u v with h | h | h
          · exact (midmid u v hu1 hu2 h1 h2 h).symm
          · rw [h]
          · exact midmid v u h1 h2 hu1 hu2 h
      · obtain ⟨r, hr⟩ := hsq (d ^ 2 + 4 * p)
        have h2 : (2 : F) ≠ 0 := two_ne_zero
        have e1 : (d + r) / 2 * ((d - r) / 2) = -p := by
          field_simp
          linear_combination hr
        have e3 : (d + r) / 2 * ((d - r) / 2) ≠ 0 := by rw [e1]; exact neg_ne_zero.mpr hpp
        refine ⟨(d + r) / 2, (d - r) / 2, left_ne_zero_of_mul e3, right_ne_zero_of_mul e3,
          fun a ha => ?_, fun u h1 h2 => by omega⟩
        rw [(all a ha).1, (all a ha).2, e1]
        constructor
        · ring
        · field_simp; ring
  obtain ⟨lam, mu, hlam, hmu, hval, hmid⟩ := key
  refine ⟨l, lam, mu, fun b => K b.rev b, h2l, hlam, hmu, fun a ha => ?_, ?_⟩
  · simp only [Fin.rev_rev]
    rw [mul_comm]
    exact (hval a ha).1
  · ext a b
    unfold kMatrix
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      split_ifs with h1 h2
      · exact (low a h1).2.2.2
      · exact hmid a (not_lt.mp h1) h2
      · have h3 : (a.rev : ℕ) < l := by rw [Fin.val_rev]; omega
        have := (hval a.rev h3).2
        rwa [Fin.rev_rev] at this
    · rw [if_neg hab]
      split_ifs with h
      · show K a b = K b.rev b
        rw [← h.1]
      · by_contra hne
        obtain ⟨h3, h4⟩ := off a b hab hne
        apply h
        refine ⟨by rw [h3, Fin.rev_rev], ?_⟩
        rcases h4 with h4 | h4
        · right; rw [h3, Fin.val_rev]; omega
        · left; exact h4

section bwd
variable {F : Type} [Field F] {n l : ℕ} {lam mu : F} {z : Fin (n + 1) → F}

lemma k_off {a b : Fin (n + 1)} (h1 : a ≠ b) (h2 : b ≠ a.rev) : kMatrix l lam mu z a b = 0 := by
  unfold kMatrix
  rw [if_neg h1, if_neg]
  rintro ⟨h, _⟩
  exact h2 (by rw [h, Fin.rev_rev])

lemma k_low {a : Fin (n + 1)} (h : (a : ℕ) < l) : kMatrix l lam mu z a a = 0 := by
  simp [kMatrix, h]

lemma k_mid {a : Fin (n + 1)} (h : l ≤ (a : ℕ)) (h2 : (a : ℕ) + l < n + 1) :
    kMatrix l lam mu z a a = lam := by
  simp [kMatrix, not_lt.mpr h, h2]

lemma k_up {a : Fin (n + 1)} (h : l ≤ (a : ℕ)) (h2 : n + 1 ≤ (a : ℕ) + l) :
    kMatrix l lam mu z a a = lam + mu := by
  simp [kMatrix, not_lt.mpr h, not_lt.mpr h2]

lemma k_midoff {a b : Fin (n + 1)} (h : l ≤ (a : ℕ)) (h2 : (a : ℕ) + l < n + 1) (hab : a ≠ b) :
    kMatrix l lam mu z a b = 0 := by
  unfold kMatrix
  rw [if_neg hab, if_neg]
  rintro ⟨h3, h4⟩
  have := congrArg Fin.val h3
  rw [Fin.val_rev] at this
  omega

lemma k_z {b : Fin (n + 1)} (h : (b : ℕ) < l ∨ n + 1 ≤ (b : ℕ) + l) (h2 : 2 * l ≤ n + 1) :
    kMatrix l lam mu z b.rev b = z b := by
  unfold kMatrix
  rw [if_neg, if_pos ⟨rfl, h⟩]
  intro h3
  have := congrArg Fin.val h3
  rw [Fin.val_rev] at this
  omega

lemma k_pp (h2 : 2 * l ≤ n + 1) (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu))
    {a : Fin (n + 1)} (h : (a : ℕ) < l ∨ n + 1 ≤ (a : ℕ) + l) :
    kMatrix l lam mu z a a.rev * kMatrix l lam mu z a.rev a = -(lam * mu) := by
  have h3 : (a.rev : ℕ) < l ∨ n + 1 ≤ (a.rev : ℕ) + l := by rw [Fin.val_rev]; omega
  have e := k_z (lam := lam) (mu := mu) (z := z) h3 h2
  rw [Fin.rev_rev] at e
  rw [k_z h h2, e]
  rcases h with h | h
  · rw [mul_comm]; exact hz a h
  · have := hz a.rev (by rw [Fin.val_rev]; omega)
    rwa [Fin.rev_rev] at this

lemma k_T (m i a : Fin (n + 1)) : T (kMatrix l lam mu z) m i a =
    (if i < m then kMatrix l lam mu z i i * kMatrix l lam mu z i a else 0) +
    if i.rev < m ∧ i.rev ≠ i then kMatrix l lam mu z i i.rev * kMatrix l lam mu z i.rev a else 0 :=
  T_eq _ m i a i.rev fun c h1 h2 => k_off h1.symm h2

lemma b_A (h2 : 2 * l ≤ n + 1) {m i a : Fin (n + 1)} (h3 : i ≠ m) (h4 : a ≠ m) (h5 : i ≠ a) :
    T (kMatrix l lam mu z) m i a = ((if i < m then 1 else 0) + (if a < m then 1 else 0) - 1) *
      (kMatrix l lam mu z m m * kMatrix l lam mu z i a) := by
  rw [k_T]
  by_cases ha : a = i.rev
  · subst ha
    rcases Nat.lt_or_ge (i : ℕ) l with h | h
    · have hr : l ≤ (i.rev : ℕ) ∧ n + 1 ≤ (i.rev : ℕ) + l := by rw [Fin.val_rev]; omega
      rw [k_low h, k_up hr.1 hr.2]
      rcases Nat.lt_or_ge (m : ℕ) l with hm | hm
      · rw [k_low hm, if_neg (c := i.rev < m ∧ _) (fun h => by have := Fin.lt_def.mp h.1; omega)]
        simp
      · rw [if_pos (c := i < m) (Fin.lt_def.mpr (by omega)), if_pos (c := i < m) (Fin.lt_def.mpr (by omega))]
        by_cases h6 : i.rev < m
        · have := Fin.lt_def.mp h6
          rw [if_pos h6, if_pos ⟨h6, h5.symm⟩, k_up hm (by omega)]
          ring
        · rw [if_neg h6, if_neg (fun h => h6 h.1)]
          ring
    · rcases Nat.lt_or_ge ((i : ℕ) + l) (n + 1) with h6 | h6
      · rw [k_midoff h h6 h5]
        simp
      · have hr : (i.rev : ℕ) < l := by rw [Fin.val_rev]; omega
        rw [k_low hr, k_up h h6]
        rcases Nat.lt_or_ge (m : ℕ) l with hm | hm
        · rw [k_low hm, if_neg (c := i < m) (fun h => by have := Fin.lt_def.mp h; omega)]
          simp
        · rw [if_pos (c := i.rev < m) (Fin.lt_def.mpr (by omega))]
          by_cases h7 : i < m
          · have := Fin.lt_def.mp h7
            rw [if_pos h7, if_pos h7, k_up hm (by omega)]
            simp
          · rw [if_neg h7, if_neg h7]
            simp
  · have h6 : a ≠ i.rev.rev := by rw [Fin.rev_rev]; exact h5.symm
    rw [k_off h5 ha, k_off (fun h => ha h.symm) h6]
    simp

lemma b_C {i b : Fin (n + 1)} (h2 : 2 * l ≤ n + 1) (h : i ≠ b) : T (kMatrix l lam mu z) i i b =
    if i < b then -(kMatrix l lam mu z i i * kMatrix l lam mu z i b) else 0 := by
  rw [k_T, if_neg (lt_irrefl i), zero_add]
  by_cases ha : b = i.rev
  · subst ha
    rcases Nat.lt_or_ge (i : ℕ) l with h1 | h1
    · have hr : i < i.rev := by rw [Fin.lt_def, Fin.val_rev]; omega
      rw [if_neg (fun h => lt_asymm h.1 hr), k_low h1]; simp
    · rcases Nat.lt_or_ge ((i : ℕ) + l) (n + 1) with h6 | h6
      · rw [k_midoff h1 h6 h]; simp
      · have hr : (i.rev : ℕ) < l := by rw [Fin.val_rev]; omega
        rw [if_neg (c := i < i.rev) (fun h => by have := Fin.lt_def.mp h; omega), k_low hr]; simp
  · have h6 : b ≠ i.rev.rev := by rw [Fin.rev_rev]; exact h.symm
    rw [k_off h ha, k_off (fun h => ha h.symm) h6]
    simp

lemma b_C' {i a : Fin (n + 1)} (h2 : 2 * l ≤ n + 1) (h : i ≠ a) : T (kMatrix l lam mu z) a i a =
    if a < i then -(kMatrix l lam mu z a a * kMatrix l lam mu z i a) else 0 := by
  rw [k_T]
  by_cases ha : a = i.rev
  · subst ha
    rw [if_neg (c := i.rev < i.rev ∧ _) (fun h => lt_irrefl _ h.1), add_zero]
    rcases Nat.lt_or_ge (i : ℕ) l with h1 | h1
    · have hr : i < i.rev := by rw [Fin.lt_def, Fin.val_rev]; omega
      rw [if_neg (c := i.rev < i) (lt_asymm hr), k_low h1]; simp
    · rcases Nat.lt_or_ge ((i : ℕ) + l) (n + 1) with h6 | h6
      · rw [k_midoff h1 h6 h]; simp
      · have hr : (i.rev : ℕ) < l := by rw [Fin.val_rev]; omega
        rw [if_neg (c := i < i.rev) (fun h => by have := Fin.lt_def.mp h; omega), k_low hr]; simp
  · have h6 : a ≠ i.rev.rev := by rw [Fin.rev_rev]; exact h.symm
    rw [k_off h ha, k_off (fun h => ha h.symm) h6]
    simp

lemma b_B (h2 : 2 * l ≤ n + 1) (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu))
    {a b : Fin (n + 1)} (h : a < b) : T (kMatrix l lam mu z) b a a =
      T (kMatrix l lam mu z) a b b + kMatrix l lam mu z b b * kMatrix l lam mu z a a := by
  rw [k_T, k_T, if_pos h, if_neg (lt_asymm h)]
  have hab := Fin.lt_def.mp h
  have outer : ∀ c : Fin (n + 1), (c : ℕ) < l ∨ n + 1 ≤ (c : ℕ) + l → c.rev ≠ c := by
    intro c hc h
    have := congrArg Fin.val h
    rw [Fin.val_rev] at this
    omega
  have hiff : (a.rev < b ↔ b.rev < a) := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega
  have hmidz : ∀ c : Fin (n + 1), l ≤ (c : ℕ) → (c : ℕ) + l < n + 1 → ∀ m : Fin (n + 1),
      (if c.rev < m ∧ c.rev ≠ c then kMatrix l lam mu z c c.rev * kMatrix l lam mu z c.rev c else 0) = 0 := by
    intro c h3 h4 m
    split_ifs with h5
    · rw [k_midoff h3 h4 h5.2.symm, zero_mul]
    · rfl
  have hout : ∀ c : Fin (n + 1), ((c : ℕ) < l ∨ n + 1 ≤ (c : ℕ) + l) → ∀ m : Fin (n + 1),
      (if c.rev < m ∧ c.rev ≠ c then kMatrix l lam mu z c c.rev * kMatrix l lam mu z c.rev c else 0) =
        if c.rev < m then -(lam * mu) else 0 := by
    intro c h3 m
    rw [k_pp h2 hz h3]
    simp [outer c h3]
  rcases Nat.lt_or_ge (a : ℕ) l with a1 | a1
  · rw [hout a (Or.inl a1), k_low a1]
    by_cases hr : b.rev < a
    · have hb : l ≤ (b : ℕ) ∧ n + 1 ≤ (b : ℕ) + l := by
        rw [Fin.lt_def, Fin.val_rev] at hr; omega
      rw [hout b (Or.inr hb.2), if_pos hr, if_pos (hiff.mpr hr)]; ring
    · rw [if_neg (c := b.rev < a ∧ _) (fun h => hr h.1), if_neg (fun h => hr (hiff.mp h))]; ring
  · rcases Nat.lt_or_ge ((a : ℕ) + l) (n + 1) with a2 | a2
    · rw [hmidz a a1 a2, k_mid a1 a2]
      rcases Nat.lt_or_ge ((b : ℕ) + l) (n + 1) with b2 | b2
      · rw [hmidz b (by omega) b2, k_mid (by omega) b2]; ring
      · rw [hout b (Or.inr b2), k_up (by omega) b2, if_pos]
        · ring
        · rw [Fin.lt_def, Fin.val_rev]; omega
    · have hr : b.rev < a := by rw [Fin.lt_def, Fin.val_rev]; omega
      rw [hout a (Or.inr a2), hout b (Or.inr (by omega)), k_up a1 a2, k_up (by omega) (by omega),
        if_pos hr, if_pos (hiff.mpr hr)]
      ring

lemma b_0 {i m a : Fin (n + 1)} (h1 : i ≠ m) (h2 : m ≠ a) (h3 : i ≠ a) :
    kMatrix l lam mu z i m * kMatrix l lam mu z m a = 0 := by
  by_cases h : m = i.rev
  · subst h
    rw [k_off h2 (by rw [Fin.rev_rev]; exact h3.symm), mul_zero]
  · rw [k_off h1 h, zero_mul]

lemma b_row {i a b : Fin (n + 1)} (h1 : i ≠ a) (h2 : i ≠ b) (h3 : a ≠ b) :
    kMatrix l lam mu z i a * kMatrix l lam mu z i b = 0 := by
  by_cases h : a = i.rev
  · subst h
    rw [k_off h2 h3.symm, mul_zero]
  · rw [k_off h1 h, zero_mul]

lemma b_col {i j a : Fin (n + 1)} (h1 : i ≠ a) (h2 : j ≠ a) (h3 : i ≠ j) :
    kMatrix l lam mu z i a * kMatrix l lam mu z j a = 0 := by
  by_cases h : a = i.rev
  · subst h
    rw [k_off h2 (fun h => h3 (Fin.rev_injective h)), mul_zero]
  · rw [k_off h1 h, zero_mul]

lemma b_G {i j a b : Fin (n + 1)} (h1 : i ≠ a) (h2 : i ≠ b) (h3 : j ≠ a) (h4 : j ≠ b) (h5 : a ≠ b)
    (h6 : ¬ (i < j ↔ a < b)) : kMatrix l lam mu z j a * kMatrix l lam mu z i b = 0 := by
  by_cases h : a = j.rev
  · by_cases h' : b = i.rev
    · exfalso
      apply h6
      rw [h, h', Fin.rev_lt_rev]
    · rw [k_off h2 h', mul_zero]
  · rw [k_off h3 h, zero_mul]

lemma backward {q : F} (hq0 : q ≠ 0) (h2 : 2 * l ≤ n + 1)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (i j a b : Fin (n + 1)) :
    EqE q (kMatrix l lam mu z) i j a b := by
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  unfold EqE
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      by_cases hia : i = a
      · subst hia
        simp only [if_true, lt_irrefl, if_false]; ring
      · simp only [if_true, lt_irrefl, if_false, hia, Ne.symm hia]; ring
    · by_cases hia : i = a
      · subst hia
        simp only [if_true, lt_irrefl, if_false, hab, Ne.symm hab, b_C h2 hab]
        split_ifs <;> ring
      · by_cases hib : i = b
        · subst hib
          simp only [if_true, lt_irrefl, if_false, hia, Ne.symm hia, b_C h2 hia]
          rcases lt_or_gt_of_ne hia with h | h
          · simp only [h, lt_asymm h, if_true, if_false]
            linear_combination (kMatrix l lam mu z i a * kMatrix l lam mu z i i) * hqq
          · simp only [h, lt_asymm h, if_true, if_false]
            linear_combination (kMatrix l lam mu z i a * kMatrix l lam mu z i i) * hqq
        · have e := b_row (l := l) (lam := lam) (mu := mu) (z := z) hia hib hab
          have e' := b_row (l := l) (lam := lam) (mu := mu) (z := z) hib hia (Ne.symm hab)
          simp only [lt_irrefl, if_false, hia, hib, Ne.symm hia, Ne.symm hib, hab, e, e']; simp
  · by_cases hab : a = b
    · subst hab
      by_cases hja : j = a
      · subst hja
        simp only [if_true, lt_irrefl, if_false, hij, Ne.symm hij, b_C' h2 hij]
        rcases lt_or_gt_of_ne hij with h | h
        · simp only [h, lt_asymm h, if_true, if_false]
          linear_combination (-(kMatrix l lam mu z i j * kMatrix l lam mu z j j)) * hqq
        · simp only [h, lt_asymm h, if_true, if_false]
          linear_combination (-(kMatrix l lam mu z i j * kMatrix l lam mu z j j)) * hqq
      · by_cases hia : i = a
        · subst hia
          simp only [if_true, lt_irrefl, if_false, hij, Ne.symm hij, b_C' h2 (Ne.symm hij)]
          split_ifs <;> ring
        · have e := b_col (l := l) (lam := lam) (mu := mu) (z := z) hia hja hij
          have e' := b_col (l := l) (lam := lam) (mu := mu) (z := z) hja hia (Ne.symm hij)
          simp only [lt_irrefl, if_false, hia, hja, hij, Ne.symm hia, Ne.symm hja, e, e']; simp
    · by_cases hia : i = a
      · subst hia
        by_cases hjb : j = b
        · subst hjb
          simp only [if_true, if_false, hij, Ne.symm hij]; ring
        · have e := b_0 (l := l) (lam := lam) (mu := mu) (z := z) (Ne.symm hij) hab hjb
          simp only [if_true, if_false, hij, Ne.symm hij, hab, Ne.symm hab, hjb, Ne.symm hjb]
          rw [e, mul_comm (kMatrix l lam mu z i b), e]
          simp
      · by_cases hib : i = b
        · subst hib
          by_cases hja : j = a
          · subst hja
            simp only [if_true, if_false, hij, Ne.symm hij]
            rcases lt_or_gt_of_ne hij with h | h
            · have e := b_B (lam := lam) (mu := mu) (z := z) h2 hz h
              simp only [h, lt_asymm h, if_true, if_false, e]
              ring
            · have e := b_B (lam := lam) (mu := mu) (z := z) h2 hz h
              simp only [h, lt_asymm h, if_true, if_false, e]
              ring
          · have e := b_0 (l := l) (lam := lam) (mu := mu) (z := z) (Ne.symm hij) hia hja
            have e2 := b_A (lam := lam) (mu := mu) (z := z) h2 (Ne.symm hij) hab hja
            simp only [if_true, if_false, hij, Ne.symm hij, hia, Ne.symm hia, hja, Ne.symm hja, e2]
            rw [mul_comm (kMatrix l lam mu z i a), e]
            rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne hia with h' | h' <;>
              simp only [h, h', lt_asymm h, lt_asymm h', if_true, if_false] <;> ring
        · by_cases hja : j = a
          · subst hja
            have e := b_0 (l := l) (lam := lam) (mu := mu) (z := z) hij hab hib
            have e2 := b_A (lam := lam) (mu := mu) (z := z) h2 hij (Ne.symm hab) hib
            simp only [if_true, if_false, hij, Ne.symm hij, hab, Ne.symm hab, hib, Ne.symm hib, e2, e]
            rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne hab with h' | h' <;>
              simp only [h, h', lt_asymm h, lt_asymm h', if_true, if_false] <;> ring
          · by_cases hjb : j = b
            · subst hjb
              have e := b_0 (l := l) (lam := lam) (mu := mu) (z := z) hij hja hia
              have e2 := b_A (lam := lam) (mu := mu) (z := z) h2 hij hab hia
              simp only [if_true, if_false, hij, hja, Ne.symm hja, hia, e2]
              rw [mul_comm (kMatrix l lam mu z j a), e]
              rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne hja with h' | h' <;>
                simp only [h, h', lt_asymm h, lt_asymm h', if_true, if_false] <;> ring
            · simp only [if_false, hij, hja, hjb, Ne.symm hja, Ne.symm hjb, hia, hib, hab]
              by_cases hc : i < j ↔ a < b
              · by_cases h : i < j
                · rw [if_pos h, if_pos (hc.mp h)]; ring
                · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]; ring
              · have e := b_G (l := l) (lam := lam) (mu := mu) (z := z) hia hib hja hjb hab hc
                rw [mul_comm (kMatrix l lam mu z i b), e]
                simp
end bwd

section sat

def XX (n l : ℕ) : Set (Fin n) := {i | l ≤ (i : ℕ) ∧ (i : ℕ) + l < n}

def wf (n l : ℕ) (x : Fin (n + 1)) : Fin (n + 1) := if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then x.rev else x

lemma wf_val (n l : ℕ) (x : Fin (n + 1)) :
    (wf n l x : ℕ) = if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then n - (x : ℕ) else (x : ℕ) := by
  unfold wf
  split_ifs
  · rw [Fin.val_rev]; omega
  · rfl

lemma wf_inv (n l : ℕ) : Function.Involutive (wf n l) := by
  intro x
  apply Fin.ext
  rw [wf_val, wf_val]
  have := x.2
  split_ifs <;> omega

def wl (n l : ℕ) : Equiv.Perm (Fin (n + 1)) := (wf_inv n l).toPerm

lemma wl_val (n l : ℕ) (x : Fin (n + 1)) :
    (wl n l x : ℕ) = if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then n - (x : ℕ) else (x : ℕ) := wf_val n l x

lemma wl_symm (n l : ℕ) (x : Fin (n + 1)) :
    ((wl n l).symm x : ℕ) = if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then n - (x : ℕ) else (x : ℕ) := wf_val n l x

lemma p_fix {n : ℕ} {X : Set (Fin n)} {w : Equiv.Perm (Fin (n + 1))} (hw : w ∈ parabolic X)
    (x : Fin (n + 1)) (hx : ∀ i ∈ X, i.castSucc ≠ x ∧ i.succ ≠ x) : w x = x := by
  unfold parabolic at hw
  induction hw using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    exact Equiv.swap_apply_of_ne_of_ne (hx i hi).1.symm (hx i hi).2.symm
  | one => rfl
  | mul a b _ _ ha hb => rw [Equiv.Perm.mul_apply, hb, ha]
  | inv a _ ha => rw [Equiv.Perm.inv_eq_iff_eq, ha]

lemma p_pres {n : ℕ} {X : Set (Fin n)} {w : Equiv.Perm (Fin (n + 1))} (hw : w ∈ parabolic X)
    (k : ℕ) (hk : ∀ i ∈ X, (i : ℕ) ≠ k) : ∀ x, ((w x : ℕ) ≤ k ↔ (x : ℕ) ≤ k) := by
  unfold parabolic at hw
  induction hw using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    intro x
    have := hk i hi
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, Fin.val_succ, Fin.val_castSucc]; omega
    · rw [h2, Fin.val_succ, Fin.val_castSucc]; omega
    · rfl
  | one => intro x; rfl
  | mul a b _ _ ha hb => intro x; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha =>
    intro x
    have := ha (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from Equiv.apply_symm_apply a x] at this
    exact this.symm

lemma sr {n : ℕ} (j : Fin n) (a : Fin (n + 1)) :
    simpleRoot j a = (if (a : ℕ) = j then 1 else 0) - (if (a : ℕ) = j + 1 then 1 else 0) := by
  simp only [simpleRoot, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

lemma rev_val {n : ℕ} (i : Fin n) : ((Fin.revPerm i : Fin n) : ℕ) = n - 1 - i := by
  rw [Fin.revPerm_apply, Fin.val_rev]; omega

lemma sat_w {n : ℕ} {X : Set (Fin n)} {w : Equiv.Perm (Fin (n + 1))}
    (h : IsGeneralizedSatake X Fin.revPerm w) {i : Fin n} (hi : i ∈ X) :
    (w i.castSucc : ℕ) = n - i := by
  have h1 := congrFun (h.1.2.2.2.2 i hi) (w i.castSucc)
  simp only [Pi.neg_apply, weylAct, Equiv.symm_apply_apply] at h1
  rw [sr, sr, rev_val, Fin.val_castSucc] at h1
  have := i.2
  split_ifs at h1 <;> omega

lemma sat_struct {n : ℕ} {X : Set (Fin n)} {w : Equiv.Perm (Fin (n + 1))}
    (h : IsGeneralizedSatake X Fin.revPerm w) : ∃ l, 2 * l ≤ n + 1 ∧ X = XX n l := by
  classical
  have hrev : ∀ i, Fin.revPerm i ∈ X ↔ i ∈ X := h.1.2.2.1
  have hconv : ∀ i ∈ X, ∀ j : Fin n, (i : ℕ) ≤ j → (i : ℕ) + j < n → j ∈ X := by
    intro i hi j h1 h2
    by_contra hj
    have h3 := (p_pres h.1.2.2.2.1.1 j (fun k hk hkj => hj (Fin.ext hkj ▸ hk)) i.castSucc).mpr
      (by rw [Fin.val_castSucc]; exact h1)
    rw [sat_w h hi] at h3
    omega
  have hex : ∃ l : ℕ, n ≤ 2 * l ∨ ∃ i ∈ X, (i : ℕ) = l := ⟨n, Or.inl (by omega)⟩
  have hs := Nat.find_spec hex
  have hm : ∀ m, m < Nat.find hex → ¬ (n ≤ 2 * m ∨ ∃ i ∈ X, (i : ℕ) = m) := fun m => Nat.find_min hex
  generalize Nat.find hex = l at hs hm
  have h2 : 2 * l ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · omega
    · have := hm (l - 1) (by omega)
      push Not at this
      omega
  have hge : ∀ i ∈ X, l ≤ (i : ℕ) := by
    intro i hi
    by_contra hc
    exact hm i (by omega) (Or.inr ⟨i, hi, rfl⟩)
  refine ⟨l, h2, Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have h3 := hge j hj
    have h4 := hge _ ((hrev j).mpr hj)
    rw [rev_val] at h4
    have := j.2
    refine ⟨h3, ?_⟩
    by_contra hc
    have h6 : l = 0 := by omega
    omega
  · obtain ⟨h3, h4⟩ := hj
    rcases hs with hs | ⟨i, hi, hil⟩
    · omega
    · exact hconv i hi j (by omega) (by omega)

lemma orb {n l : ℕ} : ∀ k : ℕ, ∀ x y : Fin (n + 1), l ≤ (x : ℕ) → (y : ℕ) + l < n + 1 → (y : ℕ) = x + k →
    ∃ g ∈ parabolic (XX n l), g x = y := by
  intro k
  induction k with
  | zero => intro x y _ _ h; exact ⟨1, one_mem _, Fin.ext (by simpa using h.symm)⟩
  | succ k ih =>
    intro x y h1 h2 h3
    obtain ⟨g, hg, hgx⟩ := ih x ⟨x + k, by omega⟩ h1 (by simp only; omega) rfl
    let i : Fin n := ⟨x + k, by omega⟩
    have hi : i ∈ XX n l := ⟨by simp only [i]; omega, by simp only [i]; omega⟩
    refine ⟨Equiv.swap i.castSucc i.succ * g, mul_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) hg, ?_⟩
    rw [Equiv.Perm.mul_apply, hgx]
    have : (⟨x + k, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
    rw [this, Equiv.swap_apply_left]
    apply Fin.ext
    rw [Fin.val_succ]
    simp only [i]; omega

lemma wl_mem (n l : ℕ) : wl n l ∈ parabolic (XX n l) := by
  unfold parabolic
  rw [mem_closure_isSwap]
  · refine ⟨Set.toFinite _, fun x => ?_⟩
    have key : ∃ g ∈ parabolic (XX n l), g x = wl n l x := by
      have hv := wl_val n l x
      by_cases hx : l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1
      · rw [if_pos hx] at hv
        rcases Nat.le_total (x : ℕ) (n - x) with h | h
        · exact orb (n - x - x) x _ hx.1 (by omega) (by omega)
        · obtain ⟨g, hg, hgx⟩ := orb (l := l) (x - (n - x)) (wl n l x) x (by omega) (by omega) (by omega)
          exact ⟨g⁻¹, inv_mem hg, by rw [Equiv.Perm.inv_eq_iff_eq, hgx]⟩
      · rw [if_neg hx] at hv
        exact ⟨1, one_mem _, Fin.ext hv.symm⟩
    obtain ⟨g, hg, hgx⟩ := key
    exact ⟨⟨g, hg⟩, hgx⟩
  · rintro f ⟨i, _, rfl⟩
    exact ⟨_, _, (Fin.castSucc_lt_succ).ne, rfl⟩

lemma co_val {n l : ℕ} (i : Fin n) : coroot i (theta Fin.revPerm (wl n l) i) =
    -((if (if l ≤ (i : ℕ) ∧ (i : ℕ) + l < n + 1 then n - (i : ℕ) else (i : ℕ)) = n - 1 - i then 1 else 0)
      - (if (if l ≤ (i : ℕ) ∧ (i : ℕ) + l < n + 1 then n - (i : ℕ) else (i : ℕ)) = n - 1 - i + 1 then 1 else 0))
    + ((if (if l ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 + l < n + 1 then n - ((i : ℕ) + 1) else (i : ℕ) + 1) = n - 1 - i
        then 1 else 0)
      - (if (if l ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 + l < n + 1 then n - ((i : ℕ) + 1) else (i : ℕ) + 1) = n - 1 - i + 1
        then 1 else 0)) := by
  simp only [coroot, theta, Pi.neg_apply, weylAct, sr, wl_symm, rev_val, Fin.val_castSucc, Fin.val_succ]
  ring

lemma sat_ex {n l : ℕ} (h2 : 2 * l ≤ n + 1) : IsGeneralizedSatake (XX n l) Fin.revPerm (wl n l) := by
  refine ⟨⟨?_, ?_, ?_, ⟨wl_mem n l, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    have := i.2
    have := j.2
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, rev_val]
    split_ifs <;> omega
  · intro i; simp
  · intro i
    have := i.2
    simp only [XX, Set.mem_ofPred_eq, rev_val]
    omega
  · rintro i ⟨h3, h4⟩
    rw [Fin.lt_def, wl_val, wl_val, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  · rintro i ⟨h3, h4⟩
    funext a
    have := a.2
    simp only [Pi.neg_apply, weylAct, sr, wl_symm, rev_val]
    split_ifs <;> omega
  · intro i
    have := i.2
    rw [co_val]
    split_ifs <;> omega

lemma white {n l : ℕ} (h2 : 2 * l ≤ n + 1) : whiteOrbits (XX n l) Fin.revPerm = l := by
  have hln : l ≤ n := by omega
  have : {i : Fin n | i ∉ XX n l ∧ i ≤ Fin.revPerm i} = Set.range (Fin.castLE hln) := by
    ext i
    have := i.2
    simp only [XX, Set.mem_ofPred_eq, Fin.le_def, rev_val, Set.mem_range]
    constructor
    · intro h
      exact ⟨⟨i, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      have := j.2
      simp only [Fin.val_castLE]
      omega
  unfold whiteOrbits
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (Fin.castLE_injective hln), Set.ncard_univ,
    Nat.card_fin]
end sat

section itw
variable {F : Type} [Field F] {n l : ℕ} {lam mu : F} {z : Fin (n + 1) → F}

def vf (n l : ℕ) (x : Fin (n + 1)) : Fin (n + 1) := if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then x else x.rev

def kp (l : ℕ) (lam : F) (z : Fin (n + 1) → F) (x : Fin (n + 1)) : F :=
  if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then lam else z x

def up (n l : ℕ) (d : F) (x : Fin (n + 1)) : F := if n + 1 ≤ (x : ℕ) + l then d else 0

lemma vf_val (x : Fin (n + 1)) :
    (vf n l x : ℕ) = if l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1 then (x : ℕ) else n - x := by
  unfold vf
  split_ifs
  · rfl
  · rw [Fin.val_rev]; omega

lemma vf_vf (x : Fin (n + 1)) : vf n l (vf n l x) = x := by
  apply Fin.ext
  rw [vf_val, vf_val]
  have := x.2
  split_ifs <;> omega

lemma k_form (h2 : 2 * l ≤ n + 1) (x y : Fin (n + 1)) : kMatrix l lam mu z x y =
    (if x = vf n l y then kp l lam z y else 0) + (if x = y then up n l (lam + mu) y else 0) := by
  have hy := y.2
  by_cases hm : l ≤ (y : ℕ) ∧ (y : ℕ) + l < n + 1
  · have h3 : ¬ (n + 1 ≤ (y : ℕ) + l) := by omega
    have h4 : ¬ ((y : ℕ) < l) := by omega
    unfold vf kp up kMatrix
    rw [if_pos hm, if_pos hm, if_neg h3]
    by_cases hxy : x = y
    · subst hxy
      simp [h4, hm.2]
    · simp [hxy, h3, h4]
  · have h3 : x = y → x ≠ y.rev := by
      rintro rfl h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
    unfold vf kp up kMatrix
    rw [if_neg hm, if_neg hm]
    by_cases hxy : x = y
    · have h4 := h3 hxy
      subst hxy
      rw [if_pos rfl, if_neg h4, if_pos rfl]
      split_ifs <;> first | (exfalso; omega) | simp
    · rw [if_neg hxy, if_neg hxy]
      have : ((y : ℕ) < l ∨ n + 1 ≤ (y : ℕ) + l) := by omega
      simp only [this, and_true, add_zero]

lemma mul_single' (K : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (a b x y : Fin (n + 1)) :
    (K * Matrix.single a b (1 : F)) x y = if y = b then K x a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases h : y = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro c _ hc
    simp [Matrix.single_apply, Ne.symm hc]
  · simp

lemma single_mul' (K : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (a b x y : Fin (n + 1)) :
    (Matrix.single a b (1 : F) * K) x y = if x = a then K b y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · by_cases h : x = a
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro c _ hc
    simp [Matrix.single_apply, Ne.symm hc]
  · simp

lemma s_entry (a b x y : Fin (n + 1)) :
    Matrix.single a b (1 : F) x y = if x = a ∧ y = b then 1 else 0 := by
  simp [Matrix.single_apply, eq_comm]

lemma Ks (h2 : 2 * l ≤ n + 1) (a b x y : Fin (n + 1)) :
    (kMatrix l lam mu z * Matrix.single a b (1 : F)) x y =
      kp l lam z a * Matrix.single (vf n l a) b (1 : F) x y
        + up n l (lam + mu) a * Matrix.single a b (1 : F) x y := by
  rw [mul_single', k_form h2, s_entry, s_entry]
  by_cases h : y = b <;> simp [h]

lemma sK (h2 : 2 * l ≤ n + 1) (a b x y : Fin (n + 1)) :
    (Matrix.single a b (1 : F) * kMatrix l lam mu z) x y =
      kp l lam z (vf n l b) * Matrix.single a (vf n l b) (1 : F) x y
        + up n l (lam + mu) b * Matrix.single a b (1 : F) x y := by
  rw [single_mul', k_form h2, s_entry, s_entry]
  have h3 : b = vf n l y ↔ y = vf n l b := by
    constructor
    · rintro rfl; rw [vf_vf]
    · rintro rfl; rw [vf_vf]
  by_cases h : x = a
  · simp only [h, h3, true_and, if_true]
    congr 1
    · by_cases h4 : y = vf n l b
      · simp [h4]
      · simp [h4]
    · by_cases h4 : b = y
      · simp [h4]
      · simp [h4, Ne.symm h4]
  · simp [h]

lemma diag_comm {K : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {d : Fin (n + 1) → F}
    (h : ∀ a b, K a b ≠ 0 → d a = d b) : K * Matrix.diagonal d = Matrix.diagonal d * K := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : K a b = 0
  · rw [hk]; ring
  · rw [h a b hk]; ring

lemma k_ne {a b : Fin (n + 1)} (h : kMatrix l lam mu z a b ≠ 0) :
    a = b ∨ ((a : ℕ) + b = n ∧ ¬ (l ≤ (b : ℕ) ∧ (b : ℕ) + l < n + 1)) := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    unfold kMatrix at h
    rw [if_neg hab] at h
    split_ifs at h with h1
    · have := congrArg Fin.val h1.1
      rw [Fin.val_rev] at this
      omega
    · exact absurd rfl h

def dK (q : F) (i : Fin n) (a : Fin (n + 1)) : F :=
  if (a : ℕ) = i then q else if (a : ℕ) = i + 1 then q⁻¹ else 1

lemma rhoK_eq (q : F) (i : Fin n) : rhoK q i = Matrix.diagonal (dK q i) := by
  unfold rhoK dK
  congr 1
  funext a
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

lemma kp_ne (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (x : Fin (n + 1)) :
    kp l lam z x ≠ 0 := by
  unfold kp
  have hp : -(lam * mu) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam hmu)
  split_ifs with h
  · exact hlam
  · rcases Nat.lt_or_ge (x : ℕ) l with h1 | h1
    · have := hz x h1
      intro h3
      rw [h3, zero_mul] at this
      exact hp this.symm
    · have := hz x.rev (by rw [Fin.val_rev]; omega)
      rw [Fin.rev_rev] at this
      intro h3
      rw [h3, mul_zero] at this
      exact hp this.symm

lemma kp_pp (h2 : 2 * l ≤ n + 1)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (x y : Fin (n + 1))
    (hx : (x : ℕ) < l ∨ n + 1 ≤ (x : ℕ) + l) (hxy : (x : ℕ) + y = n) :
    kp l lam z x * kp l lam z y = -(lam * mu) := by
  have hy : y = x.rev := Fin.ext (by rw [Fin.val_rev]; omega)
  unfold kp
  rw [if_neg (by omega), if_neg (by omega)]
  rcases hx with h | h
  · rw [hy]; exact hz x h
  · have := hz y (by omega)
    rw [hy, Fin.rev_rev] at this
    rw [hy, mul_comm]
    exact this

lemma kp_mid {x : Fin (n + 1)} (h : l ≤ (x : ℕ) ∧ (x : ℕ) + l < n + 1) : kp l lam z x = lam := if_pos h

lemma wl_rev (i : Fin n) : wl n l (Fin.revPerm i).castSucc = vf n l i.succ := by
  apply Fin.ext
  rw [wl_val, vf_val, Fin.val_castSucc, rev_val, Fin.val_succ]
  have := i.2
  split_ifs <;> omega

lemma wl_rev' (i : Fin n) : wl n l (Fin.revPerm i).succ = vf n l i.castSucc := by
  apply Fin.ext
  rw [wl_val, vf_val, Fin.val_castSucc, Fin.val_succ, rev_val]
  have := i.2
  split_ifs <;> omega

lemma B_eq (q : F) (γ σ : Fin n → F) (i : Fin n) (c : F)
    (hc : c = -(γ i * dK q⁻¹ i (vf n l i.castSucc))) :
    rhoB q Fin.revPerm (wl n l) γ σ i = Matrix.single i.succ i.castSucc (1 : F)
      + c • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F) + σ i • Matrix.diagonal (dK q⁻¹ i) := by
  unfold rhoB rhoF
  rw [wl_rev, wl_rev', rhoK_eq, hc]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, s_entry]
  by_cases h : x = vf n l i.succ ∧ y = vf n l i.castSucc
  · rw [if_pos h, h.2]; ring
  · rw [if_neg h]; ring

lemma B_comm (h2 : 2 * l ≤ n + 1) {c : F} (i : Fin n)
    (h1 : c * kp l lam z i.castSucc = kp l lam z i.succ)
    (h3 : up n l (lam + mu) i.succ = up n l (lam + mu) i.castSucc)
    (h4 : up n l (lam + mu) (vf n l i.succ) = up n l (lam + mu) (vf n l i.castSucc))
    (h5 : c * kp l lam z (vf n l i.succ) = kp l lam z (vf n l i.castSucc)) :
    kMatrix l lam mu z * (Matrix.single i.succ i.castSucc (1 : F)
      + c • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)) =
    (Matrix.single i.succ i.castSucc (1 : F)
      + c • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)) * kMatrix l lam mu z := by
  ext x y
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Ks h2, Ks h2, sK h2, sK h2, vf_vf, vf_vf, h3, h4]
  linear_combination (-Matrix.single (vf n l i.succ) i.castSucc (1 : F) x y) * h1 +
    (Matrix.single i.succ (vf n l i.castSucc) (1 : F) x y) * h5

def cc (l : ℕ) (lam : F) (z : Fin (n + 1) → F) (i : Fin n) : F := kp l lam z i.succ / kp l lam z i.castSucc

lemma B_comm_all (h2 : 2 * l ≤ n + 1) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (i : Fin n) (hi : i ∉ XX n l)
    (hnc : ¬ (2 * l = n + 1 ∧ (i : ℕ) + 1 = l)) :
    kMatrix l lam mu z * (Matrix.single i.succ i.castSucc (1 : F)
      + cc l lam z i • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)) =
    (Matrix.single i.succ i.castSucc (1 : F)
      + cc l lam z i • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)) * kMatrix l lam mu z := by
  have hi2 := i.2
  have hi' : ¬ (l ≤ (i : ℕ) ∧ (i : ℕ) + l < n) := hi
  have n1 := kp_ne (l := l) hlam hmu hz i.castSucc
  have n2 := kp_ne (l := l) hlam hmu hz i.succ
  have h1 : cc l lam z i * kp l lam z i.castSucc = kp l lam z i.succ := div_mul_cancel₀ _ n1
  have v1 := vf_val (l := l) i.castSucc
  have v2 := vf_val (l := l) i.succ
  rw [Fin.val_castSucc] at v1
  rw [Fin.val_succ] at v2
  by_cases ha : (i : ℕ) + 1 < l ∨ n + 1 ≤ (i : ℕ) + l
  · rw [if_neg (by omega)] at v1 v2
    apply B_comm h2 i h1
    · unfold up
      rw [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)
    · unfold up
      rw [v1, v2]
      split_ifs <;> first | rfl | (exfalso; omega)
    · have e1 := kp_pp (lam := lam) (mu := mu) h2 hz i.castSucc (vf n l i.castSucc)
        (by rw [Fin.val_castSucc]; omega) (by rw [v1, Fin.val_castSucc]; omega)
      have e2 := kp_pp (lam := lam) (mu := mu) h2 hz i.succ (vf n l i.succ)
        (by rw [Fin.val_succ]; omega) (by rw [v2, Fin.val_succ]; omega)
      unfold cc
      rw [div_mul_eq_mul_div, e2, div_eq_iff n1]
      linear_combination -e1
  · rcases Nat.lt_or_ge (i : ℕ) l with hl | hl
    · -- i + 1 = l
      rw [if_neg (by omega)] at v1
      rw [if_pos (by omega)] at v2
      have w2 : vf n l i.succ = i.succ := Fin.ext (by rw [v2, Fin.val_succ])
      have e1 := kp_pp (lam := lam) (mu := mu) h2 hz i.castSucc (vf n l i.castSucc)
        (by rw [Fin.val_castSucc]; omega) (by rw [v1, Fin.val_castSucc]; omega)
      have m2 : kp l lam z i.succ = lam := kp_mid (by rw [Fin.val_succ]; omega)
      have u1 : up n l (lam + mu) i.castSucc = 0 := if_neg (by rw [Fin.val_castSucc]; omega)
      have u2 : up n l (lam + mu) i.succ = 0 := if_neg (by rw [Fin.val_succ]; omega)
      have u3 : up n l (lam + mu) (vf n l i.castSucc) = lam + mu := if_pos (by rw [v1]; omega)
      have h5 : cc l lam z i * (-mu) = kp l lam z (vf n l i.castSucc) := by
        unfold cc
        rw [m2, div_mul_eq_mul_div, div_eq_iff n1, mul_comm (kp l lam z (vf n l i.castSucc)), e1]; ring
      rw [m2] at h1
      ext x y
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Ks h2, Ks h2, sK h2, sK h2, vf_vf, vf_vf, w2, u1, u2, u3, m2]
      linear_combination (-Matrix.single i.succ i.castSucc (1 : F) x y) * h1 +
        (Matrix.single i.succ (vf n l i.castSucc) (1 : F) x y) * h5
    · -- i + l = n
      rw [if_pos (by omega)] at v1
      rw [if_neg (by omega)] at v2
      have w1 : vf n l i.castSucc = i.castSucc := Fin.ext (by rw [v1, Fin.val_castSucc])
      have e2 := kp_pp (lam := lam) (mu := mu) h2 hz i.succ (vf n l i.succ)
        (by rw [Fin.val_succ]; omega) (by rw [v2, Fin.val_succ]; omega)
      have m1 : kp l lam z i.castSucc = lam := kp_mid (by rw [Fin.val_castSucc]; omega)
      have u1 : up n l (lam + mu) i.castSucc = 0 := if_neg (by rw [Fin.val_castSucc]; omega)
      have u2 : up n l (lam + mu) i.succ = lam + mu := if_pos (by rw [Fin.val_succ]; omega)
      have u3 : up n l (lam + mu) (vf n l i.succ) = 0 := if_neg (by rw [v2]; omega)
      have h5 : cc l lam z i * kp l lam z (vf n l i.succ) = -mu := by
        unfold cc
        rw [m1, div_mul_eq_mul_div, e2, div_eq_iff hlam]; ring
      rw [m1] at h1
      ext x y
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Ks h2, Ks h2, sK h2, sK h2, vf_vf, vf_vf, w1, u1, u2, u3, m1]
      linear_combination (-Matrix.single (vf n l i.succ) i.castSucc (1 : F) x y) * h1 +
        (Matrix.single i.succ i.castSucc (1 : F) x y) * h5

lemma B_comm_c {q : F} (hh : q - q⁻¹ ≠ 0) (h2 : 2 * l = n + 1) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (i : Fin n) (hi : (i : ℕ) + 1 = l) :
    kMatrix l lam mu z * (Matrix.single i.succ i.castSucc (1 : F)
      + cc l lam z i • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)
      + ((lam + mu) / (kp l lam z i.castSucc * (q - q⁻¹))) • Matrix.diagonal (dK q⁻¹ i)) =
    (Matrix.single i.succ i.castSucc (1 : F)
      + cc l lam z i • Matrix.single (vf n l i.succ) (vf n l i.castSucc) (1 : F)
      + ((lam + mu) / (kp l lam z i.castSucc * (q - q⁻¹))) • Matrix.diagonal (dK q⁻¹ i)) * kMatrix l lam mu z := by
  have n1 := kp_ne (l := l) hlam hmu hz i.castSucc
  have v1 := vf_val (l := l) i.castSucc
  have v2 := vf_val (l := l) i.succ
  rw [Fin.val_castSucc, if_neg (by omega)] at v1
  rw [Fin.val_succ, if_neg (by omega)] at v2
  have w1 : vf n l i.castSucc = i.succ := Fin.ext (by rw [v1, Fin.val_succ]; omega)
  have w2 : vf n l i.succ = i.castSucc := Fin.ext (by rw [v2, Fin.val_castSucc]; omega)
  have h1 : cc l lam z i * kp l lam z i.castSucc = kp l lam z i.succ := div_mul_cancel₀ _ n1
  have u1 : up n l (lam + mu) i.castSucc = 0 := if_neg (by rw [Fin.val_castSucc]; omega)
  have u2 : up n l (lam + mu) i.succ = lam + mu := if_pos (by rw [Fin.val_succ]; omega)
  set s := (lam + mu) / (kp l lam z i.castSucc * (q - q⁻¹)) with hs
  have h6 : s * (kp l lam z i.castSucc * (q - q⁻¹)) = lam + mu := div_mul_cancel₀ _ (mul_ne_zero n1 hh)
  have key : ∀ x y, kMatrix l lam mu z x y * (dK q⁻¹ i y - dK q⁻¹ i x) =
      -(kp l lam z i.castSucc * (q - q⁻¹)) * Matrix.single i.succ i.castSucc (1 : F) x y
      + (kp l lam z i.succ * (q - q⁻¹)) * Matrix.single i.castSucc i.succ (1 : F) x y := by
    intro x y
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    rw [s_entry, s_entry]
    have d1 : dK q⁻¹ i i.castSucc = q⁻¹ := by simp [dK]
    have d2 : dK q⁻¹ i i.succ = q := by simp [dK]
    by_cases hy : y = i.castSucc
    · subst hy
      by_cases hx : x = i.succ
      · subst hx
        rw [k_form (by omega), w1, if_pos rfl, if_neg hne.symm, d1, d2, if_pos ⟨rfl, rfl⟩,
          if_neg (fun h => hne h.2)]
        ring
      · rw [if_neg (fun h => hx h.1), if_neg (fun h => hne h.2), k_form (by omega), w1, if_neg hx]
        by_cases hx2 : x = i.castSucc
        · rw [hx2]; ring
        · rw [if_neg hx2]; ring
    · by_cases hy2 : y = i.succ
      · subst hy2
        by_cases hx : x = i.castSucc
        · subst hx
          rw [k_form (by omega), w2, if_pos rfl, if_neg hne, d1, d2,
            if_neg (c := i.castSucc = i.succ ∧ i.succ = i.castSucc) (fun h => hne h.1), if_pos ⟨rfl, rfl⟩]
          ring
        · rw [if_neg (fun h => hne h.2.symm), if_neg (fun h => hx h.1), k_form (by omega), w2, if_neg hx]
          by_cases hx2 : x = i.succ
          · rw [hx2]; ring
          · rw [if_neg hx2]; ring
      · rw [if_neg (fun h => hy h.2), if_neg (fun h => hy2 h.2)]
        by_cases hk : kMatrix l lam mu z x y = 0
        · rw [hk]; ring
        · have : dK q⁻¹ i y = dK q⁻¹ i x := by
            rcases k_ne hk with h | h
            · rw [h]
            · have a1 : (y : ℕ) ≠ i := fun h => hy (Fin.ext h)
              have a2 : (y : ℕ) ≠ i + 1 := fun h => hy2 (Fin.ext h)
              unfold dK
              rw [if_neg a1, if_neg a2, if_neg (by omega), if_neg (by omega)]
          rw [this]; ring
  ext x y
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Ks (by omega), Ks (by omega), sK (by omega), sK (by omega), vf_vf, vf_vf, w1, w2, u1, u2]
  have k := key x y
  linear_combination s * k + (-Matrix.single i.castSucc i.castSucc (1 : F) x y
      + Matrix.single i.succ i.succ (1 : F) x y) * h1
    - Matrix.single i.succ i.castSucc (1 : F) x y * h6
    + cc l lam z i * Matrix.single i.castSucc i.succ (1 : F) x y * h6
    - s * (q - q⁻¹) * Matrix.single i.castSucc i.succ (1 : F) x y * h1

lemma intertw {q : F} (hq0 : q ≠ 0) (hh : q - q⁻¹ ≠ 0) (h2 : 2 * l ≤ n + 1) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) :
    Intertwines q (XX n l) Fin.revPerm (kMatrix l lam mu z) := by
  have dne : ∀ i a, dK (n := n) q⁻¹ i a ≠ 0 := by
    intro i a
    unfold dK
    split_ifs
    · exact inv_ne_zero hq0
    · rw [inv_inv]; exact hq0
    · exact one_ne_zero
  have ccne : ∀ i, cc (n := n) l lam z i ≠ 0 := fun i =>
    div_ne_zero (kp_ne hlam hmu hz _) (kp_ne hlam hmu hz _)
  let γ : Fin n → F := fun i => -(cc l lam z i) / dK q⁻¹ i (vf n l i.castSucc)
  let σ : Fin n → F := fun i => if 2 * l = n + 1 ∧ (i : ℕ) + 1 = l then
    (lam + mu) / (kp l lam z i.castSucc * (q - q⁻¹)) else 0
  have hγ : ∀ i, cc l lam z i = -(γ i * dK q⁻¹ i (vf n l i.castSucc)) := by
    intro i
    simp only [γ]
    rw [div_mul_cancel₀ _ (dne _ _), neg_neg]
  refine ⟨wl n l, γ, σ, sat_ex h2, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _
    exact div_ne_zero (neg_ne_zero.mpr (ccne i)) (dne _ _)
  · have main : ∀ i j : Fin n, (i : ℕ) + 1 < l → (i : ℕ) + j = n - 1 → γ i = γ j := by
      intro i j hi hij
      have hi2 := i.2
      have hj2 := j.2
      have e1 : dK q⁻¹ i (vf n l i.castSucc) = 1 := by
        have vv : (vf n l i.castSucc : ℕ) = n - i := by rw [vf_val, Fin.val_castSucc, if_neg (by omega)]
        unfold dK
        rw [vv, if_neg (by omega), if_neg (by omega)]
      have e2 : dK q⁻¹ j (vf n l j.castSucc) = 1 := by
        have vv : (vf n l j.castSucc : ℕ) = n - j := by rw [vf_val, Fin.val_castSucc, if_neg (by omega)]
        unfold dK
        rw [vv, if_neg (by omega), if_neg (by omega)]
      simp only [γ]
      rw [e1, e2]
      have p1 := kp_pp (lam := lam) (mu := mu) h2 hz i.castSucc j.succ
        (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
      have p2 := kp_pp (lam := lam) (mu := mu) h2 hz i.succ j.castSucc
        (by rw [Fin.val_succ]; omega) (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
      have : cc l lam z i = cc l lam z j := by
        unfold cc
        rw [div_eq_div_iff (kp_ne hlam hmu hz _) (kp_ne hlam hmu hz _)]
        linear_combination p2 - p1
      rw [this]
    intro i hi hne h0
    have hi' : ¬ (l ≤ (i : ℕ) ∧ (i : ℕ) + l < n) := hi
    have hi2 := i.2
    have hne' : n - 1 - (i : ℕ) ≠ i := fun h => hne (Fin.ext (by rw [rev_val]; exact h))
    rw [co_val] at h0
    have hr := rev_val i
    rcases Nat.lt_or_ge ((i : ℕ) + 1) l with h | h
    · exact main i _ h (by rw [hr]; omega)
    · have h5 : n - 1 - (i : ℕ) + 1 < l := by
        by_contra hc
        split_ifs at h0 <;> omega
      exact (main _ i (by rw [hr]; exact h5) (by rw [hr]; omega)).symm
  · intro i hi hns
    simp only [σ]
    rw [if_neg]
    rintro ⟨h3, h4⟩
    have hi2 := i.2
    apply hns
    have cv : ∀ j : Fin n, coroot j (theta Fin.revPerm (wl n l) j) = -2 → j = i := by
      intro j hj
      have hj2 := j.2
      rw [co_val] at hj
      apply Fin.ext
      split_ifs at hj <;> omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [co_val]
      split_ifs <;> omega
    · rw [cv j hj]
      simp [CartanMatrix.A]
  · have hsub : coidealImage q (XX n l) Fin.revPerm (wl n l) γ σ ≤
        Subalgebra.centralizer F {kMatrix l lam mu z} := by
      unfold coidealImage
      apply Algebra.adjoin_le
      intro b hb
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      have mids : ∀ a b : Fin (n + 1), l ≤ (a : ℕ) → (a : ℕ) + l < n + 1 → l ≤ (b : ℕ) → (b : ℕ) + l < n + 1 →
          kMatrix l lam mu z * Matrix.single a b (1 : F) = Matrix.single a b (1 : F) * kMatrix l lam mu z := by
        intro a b a1 a2 b1 b2
        ext x y
        have va : vf n l a = a := if_pos ⟨a1, a2⟩
        have vb : vf n l b = b := if_pos ⟨b1, b2⟩
        have ua : up n l (lam + mu) a = 0 := if_neg (by omega)
        have ub : up n l (lam + mu) b = 0 := if_neg (by omega)
        rw [Ks h2, sK h2, vb, va, kp_mid ⟨a1, a2⟩, kp_mid ⟨b1, b2⟩, ua, ub]
      rcases hb with (⟨i, hi, hb⟩ | ⟨i, hi, hb⟩) | ⟨i, hi, hb⟩
      · obtain ⟨i1, i2⟩ := hi
        have dd : ∀ r : F, kMatrix l lam mu z * rhoK r i = rhoK r i * kMatrix l lam mu z := by
          intro r
          rw [rhoK_eq]
          apply diag_comm
          intro a b hab
          rcases k_ne hab with h | h
          · rw [h]
          · unfold dK
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rcases hb with rfl | rfl | rfl | rfl
        · exact mids _ _ (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)
            (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
        · exact mids _ _ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
            (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)
        · exact dd q
        · exact dd q⁻¹
      · rw [hb, rhoK_eq, rhoK_eq, Matrix.diagonal_mul_diagonal]
        apply diag_comm
        intro a b hab
        have := i.2
        rcases k_ne hab with h | h
        · rw [h]
        · unfold dK
          rw [rev_val]
          split_ifs <;> first | (exfalso; omega) | (field_simp)
      · rw [hb, B_eq q γ σ i _ (hγ i)]
        by_cases hc : 2 * l = n + 1 ∧ (i : ℕ) + 1 = l
        · have : σ i = (lam + mu) / (kp l lam z i.castSucc * (q - q⁻¹)) := if_pos hc
          rw [this]
          exact B_comm_c hh hc.1 hlam hmu hz i hc.2
        · have : σ i = 0 := if_neg hc
          rw [this, zero_smul, add_zero]
          exact B_comm_all h2 hlam hmu hz i hi hc
    intro b hb
    exact (Subalgebra.mem_centralizer_iff F).mp (hsub hb) _ rfl

lemma uniq {q : F} (h2 : 2 * l ≤ n + 1) (hl : 1 ≤ l) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) {X : Set (Fin n)}
    (hX : Intertwines q X Fin.revPerm (kMatrix l lam mu z)) : X = XX n l := by
  obtain ⟨w, γ, σ, hs, -, hc⟩ := hX
  obtain ⟨l', h2', rfl⟩ := sat_struct hs
  rcases lt_trichotomy l' l with h | h | h
  · exfalso
    let i : Fin n := ⟨l - 1, by omega⟩
    have hi : i ∈ XX n l' := ⟨by simp only [i]; omega, by simp only [i]; omega⟩
    have hm : rhoE F i ∈ coidealImage q (XX n l') Fin.revPerm w γ σ :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, hi, Or.inl rfl⟩))
    have e := congrFun (congrFun (hc _ hm) i.castSucc.rev) i.succ
    unfold rhoE at e
    have hr : i.castSucc.rev ≠ i.castSucc := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_rev, Fin.val_castSucc] at this
      simp only [i] at this
      omega
    have hil : (i.castSucc : ℕ) < l := by rw [Fin.val_castSucc]; simp only [i]; omega
    rw [mul_single', single_mul', if_pos rfl, if_neg hr, k_z (Or.inl hil) h2] at e
    have := hz _ hil
    rw [e, zero_mul] at this
    exact neg_ne_zero.mpr (mul_ne_zero hlam hmu) this.symm
  · rw [h]
  · exfalso
    let i : Fin n := ⟨l - 1, by omega⟩
    have hiv : (i : ℕ) = l - 1 := rfl
    have hi : i ∉ XX n l' := by
      rintro ⟨h3, _⟩
      omega
    have hm : rhoB q Fin.revPerm w γ σ i ∈ coidealImage q (XX n l') Fin.revPerm w γ σ :=
      Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)
    have e := congrFun (congrFun (hc _ hm) i.succ) i.castSucc
    have hwp := hs.1.2.2.2.1.1
    have f1 : w (Fin.revPerm i).castSucc = (Fin.revPerm i).castSucc := by
      apply p_fix hwp
      rintro j ⟨j1, j2⟩
      constructor
      · intro h
        have := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_castSucc, rev_val] at this
        omega
      · intro h
        have := congrArg Fin.val h
        rw [Fin.val_succ, Fin.val_castSucc, rev_val] at this
        omega
    have f2 : w (Fin.revPerm i).succ = (Fin.revPerm i).succ := by
      apply p_fix hwp
      rintro j ⟨j1, j2⟩
      constructor
      · intro h
        have := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_succ, rev_val] at this
        omega
      · intro h
        have := congrArg Fin.val h
        rw [Fin.val_succ, Fin.val_succ, rev_val] at this
        omega
    unfold rhoB rhoF at e
    rw [f1, f2, rhoK_eq, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.single _ _ _)] at e
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at e
    have g1 : i.castSucc ≠ (Fin.revPerm i).succ := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_castSucc, Fin.val_succ, rev_val] at this
      omega
    have g2 : i.succ ≠ (Fin.revPerm i).castSucc := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_succ, Fin.val_castSucc, rev_val] at this
      omega
    have g3 : kMatrix l lam mu z i.succ i.castSucc = 0 := by
      apply k_off (Fin.castSucc_lt_succ).ne'
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_castSucc, Fin.val_rev, Fin.val_succ] at this
      omega
    have g4 : kMatrix l lam mu z i.castSucc i.castSucc = 0 := k_low (by rw [Fin.val_castSucc]; omega)
    have g5 : kMatrix l lam mu z i.succ i.succ = lam :=
      k_mid (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
    rw [mul_single', mul_single', single_mul', single_mul', if_pos rfl, if_pos rfl, if_neg g1, if_neg g2,
      g3, g4, g5] at e
    apply hlam
    linear_combination e
end itw

lemma final : type_of% @OMA.S_arxiv_1807_02388_c2.main := by
  intro F _ _ hsq q hq0 hq n K hK
  have hd : K.det ≠ 0 := hK.ne_zero
  constructor
  · constructor
    · intro hR
      obtain ⟨l, lam, mu, z, h2, hlam, hmu, hz, rfl⟩ := forward hsq hq0 hq ((RE_iff q K).mp hR) hd
      refine ⟨XX n l, wl n l, sat_ex h2, lam, mu, z, hlam, hmu, ?_, ?_⟩
      · rw [white h2]; exact hz
      · rw [white h2]
    · rintro ⟨X, w, hX, lam, mu, z, hlam, hmu, hz, rfl⟩
      obtain ⟨l, h2, rfl⟩ := sat_struct hX
      rw [white h2] at hz ⊢
      exact (RE_iff q _).mpr (backward hq0 h2 hz)
  · intro hR hns
    obtain ⟨l, lam, mu, z, h2, hlam, hmu, hz, rfl⟩ := forward hsq hq0 hq ((RE_iff q K).mp hR) hd
    have hl : 1 ≤ l := by
      by_contra hl
      have h0 : l = 0 := by omega
      subst h0
      apply hns
      refine ⟨lam, ?_⟩
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [k_mid (Nat.zero_le _) (by have := a.2; omega)]
        simp
      · rw [k_midoff (Nat.zero_le _) (by have := a.2; omega) hab]
        simp [hab]
    refine ⟨XX n l, intertw hq0 (h_ne hq0 hq) h2 hlam hmu hz, ⟨lam, mu, z, hlam, hmu, ?_, ?_⟩, ?_⟩
    · rw [white h2]; exact hz
    · rw [white h2]
    · intro X' hX'
      exact uniq h2 hl hlam hmu hz hX'

end OMA.P_arxiv_1807_02388_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388_c2.main :=
  OMA.P_arxiv_1807_02388_c2.final
