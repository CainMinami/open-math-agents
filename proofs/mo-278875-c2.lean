import OMAStatements.S_mo_278875_c2

-- Upstream: lefttosolve statements/mo-278875-c2.lean (declaration OMA.S_mo_278875_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (the transvection-type representatives described in the review report #347553 by chalu72;
-- Lean written independently). For an axis {x, y} put N = (e_x + e_y)(e_x - e_y)^T and g = 1 + N.
-- Then N^2 = 0, det g = 1 + (e_x - e_y)·(e_x + e_y) = 1, and g^p = 1 + pN = 1 in characteristic p.
-- Off the diagonal g is nonzero exactly at (x, y) and (y, x), so g is not scalar and its class has
-- order p; two classes agree only up to a scalar factor, which separates distinct axes. Disjoint
-- axes give NN' = N'N = 0, so g, g' commute. For axes {x, y}, {y, z} the (x, z) entry of gg' is
-- nonzero and that of g'g is zero, so gg' is no scalar multiple of g'g.

namespace OMA.S_mo_278875_c2.Pf

open Matrix

variable {d : ℕ} {R : Type*} [Field R]

lemma ex2 (a : Axes d) : ∃ x y, x ≠ y ∧ a.val = {x, y} := Finset.card_eq_two.1 a.2

noncomputable def fst (a : Axes d) : Fin d := (ex2 a).choose
noncomputable def snd (a : Axes d) : Fin d := (ex2 a).choose_spec.choose

lemma fst_ne_snd (a : Axes d) : fst a ≠ snd a := (ex2 a).choose_spec.choose_spec.1
lemma val_eq (a : Axes d) : a.val = {fst a, snd a} := (ex2 a).choose_spec.choose_spec.2

lemma mem_iff (a : Axes d) (i : Fin d) : i ∈ a.val ↔ i = fst a ∨ i = snd a := by
  rw [val_eq a]; simp

/-- indicator of the support -/
noncomputable def v (R : Type*) [Field R] (a : Axes d) : Fin d → R :=
  fun i => if i ∈ a.val then 1 else 0

/-- `e_x - e_y` -/
noncomputable def w (R : Type*) [Field R] (a : Axes d) : Fin d → R :=
  fun i => (if i = fst a then 1 else 0) - (if i = snd a then 1 else 0)

lemma w_of_not_mem (a : Axes d) (i : Fin d) (h : i ∉ a.val) : w R a i = 0 := by
  rw [mem_iff] at h
  push_neg at h
  simp [w, h.1, h.2]

lemma w_ne_zero (a : Axes d) (i : Fin d) (h : i ∈ a.val) : w R a i ≠ 0 := by
  have hne := fst_ne_snd a
  rcases (mem_iff a i).1 h with rfl | rfl
  · simp [w, hne]
  · simp [w, hne.symm]

lemma v_of_mem (a : Axes d) (i : Fin d) (h : i ∈ a.val) : v R a i = 1 := by simp [v, h]
lemma v_of_not_mem (a : Axes d) (i : Fin d) (h : i ∉ a.val) : v R a i = 0 := by simp [v, h]

lemma dot_self (a : Axes d) : w R a ⬝ᵥ v R a = 0 := by
  have h1 : ∀ i, w R a i * v R a i = w R a i := by
    intro i
    by_cases h : i ∈ a.val
    · rw [v_of_mem a i h, mul_one]
    · rw [w_of_not_mem a i h, zero_mul]
  rw [dotProduct, Finset.sum_congr rfl (fun i _ => h1 i)]
  unfold w
  simp [Finset.sum_sub_distrib]

lemma dot_disj (a b : Axes d) (h : Disjoint a.val b.val) : w R a ⬝ᵥ v R b = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases ha : i ∈ a.val
  · rw [v_of_not_mem b i (Finset.disjoint_left.1 h ha), mul_zero]
  · rw [w_of_not_mem a i ha, zero_mul]

lemma vmv_mul (v₁ w₁ v₂ w₂ : Fin d → R) :
    vecMulVec v₁ w₁ * vecMulVec v₂ w₂ = (w₁ ⬝ᵥ v₂) • vecMulVec v₁ w₂ := by
  ext i j
  rw [mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by rw [vecMulVec_apply, vecMulVec_apply]; ring)

noncomputable def N (R : Type*) [Field R] (a : Axes d) : Matrix (Fin d) (Fin d) R :=
  vecMulVec (v R a) (w R a)

lemma N_sq (a : Axes d) : N R a * N R a = 0 := by
  rw [N, vmv_mul, dot_self, zero_smul]

lemma det_g (a : Axes d) : (1 + N R a).det = 1 := by
  rw [N, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dot_self, add_zero]

noncomputable def G (R : Type*) [Field R] (a : Axes d) : Matrix.SpecialLinearGroup (Fin d) R :=
  ⟨1 + N R a, det_g a⟩

lemma G_coe (a : Axes d) : ((G R a : Matrix.SpecialLinearGroup (Fin d) R) : Matrix (Fin d) (Fin d) R) =
    1 + N R a := rfl

lemma G_apply (a : Axes d) (i j : Fin d) (hij : i ≠ j) :
    (G R a : Matrix (Fin d) (Fin d) R) i j = v R a i * w R a j := by
  rw [G_coe, Matrix.add_apply, one_apply_ne hij, zero_add, N, vecMulVec_apply]

lemma pow_g (a : Axes d) (k : ℕ) : (1 + N R a) ^ k = 1 + (k : R) • N R a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, N_sq, smul_zero,
      add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- Two elements with the same class in PSL differ by a nonzero scalar. -/
lemma ratio {A B : Matrix.SpecialLinearGroup (Fin d) R} (hd : 1 ≤ d)
    (h : (QuotientGroup.mk A : ProjectiveSpecialLinearGroup (Fin d) R) = QuotientGroup.mk B) :
    ∃ r : R, r ≠ 0 ∧ ∀ i j, (B : Matrix (Fin d) (Fin d) R) i j = (A : Matrix _ _ R) i j * r := by
  rw [QuotientGroup.eq] at h
  obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
  refine ⟨r, ?_, fun i j => ?_⟩
  · rintro rfl
    rw [Fintype.card_fin, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  · have e : (B : Matrix (Fin d) (Fin d) R) = (A : Matrix _ _ R) * scalar (Fin d) r := by
      rw [hs, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_inv,
        mul_adjugate, A.2, one_smul, Matrix.one_mul]
    rw [e, scalar_apply, mul_diagonal]

theorem solution' (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p] (hd : 2 ≤ d) :
    ∃ f : Axes d → Matrix.ProjectiveSpecialLinearGroup (Fin d) K,
      Function.Injective f ∧ (∀ a, orderOf (f a) = p) ∧
      ∀ a b, a ≠ b → (Commute (f a) (f b) ↔ Disjoint a.val b.val) := by
  let f : Axes d → Matrix.ProjectiveSpecialLinearGroup (Fin d) K := fun a => QuotientGroup.mk (G K a)
  -- an element of `a` outside `b`, for distinct axes
  have hout : ∀ a b : Axes d, a ≠ b → ∃ x ∈ a.val, x ∉ b.val := by
    intro a b hab
    by_contra hc
    push_neg at hc
    exact hab (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [a.2, b.2])))
  -- the other element of `a`
  have hother : ∀ (a : Axes d) (x : Fin d), x ∈ a.val → ∃ y ∈ a.val, y ≠ x ∧
      ∀ i ∈ a.val, i ≠ y → i = x := by
    intro a x hx
    have hne := fst_ne_snd a
    rcases (mem_iff a x).1 hx with rfl | rfl
    · refine ⟨snd a, (mem_iff a _).2 (Or.inr rfl), hne.symm, fun i hi hiy => ?_⟩
      rcases (mem_iff a i).1 hi with h | h
      · exact h
      · exact absurd h hiy
    · refine ⟨fst a, (mem_iff a _).2 (Or.inl rfl), hne, fun i hi hiy => ?_⟩
      rcases (mem_iff a i).1 hi with h | h
      · exact absurd h hiy
      · exact h
  refine ⟨f, ?_, ?_, ?_⟩
  · -- injectivity
    intro a b hab
    by_contra hne
    obtain ⟨x, hxa, hxb⟩ := hout a b hne
    obtain ⟨y, hya, hyx, -⟩ := hother a x hxa
    obtain ⟨r, hr, hrel⟩ := ratio (by omega) hab
    have e := hrel x y
    rw [G_apply b x y hyx.symm, G_apply a x y hyx.symm, v_of_not_mem b x hxb, zero_mul,
      v_of_mem a x hxa, one_mul] at e
    exact mul_ne_zero (w_ne_zero a y hya) hr e.symm
  · -- order p
    intro a
    apply orderOf_eq_prime
    · change (QuotientGroup.mk (G K a) : ProjectiveSpecialLinearGroup (Fin d) K) ^ p = 1
      rw [← QuotientGroup.mk_pow]
      have hm : ((G K a ^ p : Matrix.SpecialLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
          ((1 : Matrix.SpecialLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
        rw [Matrix.SpecialLinearGroup.coe_pow, G_coe, pow_g, CharP.cast_eq_zero, zero_smul, add_zero,
          Matrix.SpecialLinearGroup.coe_one]
      have : G K a ^ p = 1 := Matrix.SpecialLinearGroup.ext _ _ (fun i j => by rw [hm])
      rw [this, QuotientGroup.mk_one]
    · intro h1
      have h1' : (QuotientGroup.mk 1 : ProjectiveSpecialLinearGroup (Fin d) K) =
          QuotientGroup.mk (G K a) := by rw [QuotientGroup.mk_one]; exact h1.symm
      obtain ⟨r, hr, hrel⟩ := ratio (by omega) h1'
      have hne := fst_ne_snd a
      have e := hrel (fst a) (snd a)
      rw [G_apply a _ _ hne, Matrix.SpecialLinearGroup.coe_one, one_apply_ne hne, zero_mul,
        v_of_mem a _ ((mem_iff a _).2 (Or.inl rfl)), one_mul] at e
      exact w_ne_zero a (snd a) ((mem_iff a _).2 (Or.inr rfl)) e
  · intro a b hab
    have hNab : ∀ a b : Axes d,
        ((G K a * G K b : Matrix.SpecialLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
          1 + N K a + N K b + (w K a ⬝ᵥ v K b) • vecMulVec (v K a) (w K b) := by
      intro a b
      rw [Matrix.SpecialLinearGroup.coe_mul, G_coe, G_coe, add_mul, one_mul, mul_add, mul_one,
        N, N, vmv_mul]
      abel
    constructor
    · intro hc
      by_contra hnd
      obtain ⟨y, hya, hyb⟩ := Finset.not_disjoint_iff.1 hnd
      obtain ⟨x, hxa, hxb⟩ := hout a b hab
      obtain ⟨z, hzb, hza⟩ := hout b a (Ne.symm hab)
      have hxz : x ≠ z := fun h => hza (h ▸ hxa)
      have hmk : (QuotientGroup.mk (G K a * G K b) : ProjectiveSpecialLinearGroup (Fin d) K) =
          QuotientGroup.mk (G K b * G K a) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact hc.eq
      obtain ⟨r, hr, hrel⟩ := ratio (by omega) hmk
      have e := hrel x z
      rw [hNab, hNab] at e
      simp only [Matrix.add_apply, one_apply_ne hxz, Matrix.smul_apply, N, vecMulVec_apply, smul_eq_mul,
        v_of_not_mem b x hxb, w_of_not_mem a z hza, v_of_mem a x hxa] at e
      have hdot : w K a ⬝ᵥ v K b = w K a y := by
        rw [dotProduct, Finset.sum_eq_single y]
        · rw [v_of_mem b y hyb, mul_one]
        · intro i _ hiy
          by_cases hia : i ∈ a.val
          · obtain ⟨y', hy'a, hy'x, hy'⟩ := hother a x hxa
            have hix : i = x := by
              -- a = {x, y'}; y ∈ a with y ≠ x? y ∈ b while x ∉ b
              have hyx : y ≠ x := fun h => hxb (h ▸ hyb)
              have hyy' : y = y' := by
                by_contra h; exact hyx (hy' y hya h)
              exact hy' i hia (hyy' ▸ hiy)
            rw [hix, v_of_not_mem b x hxb, mul_zero]
          · rw [w_of_not_mem a i hia, zero_mul]
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hdot] at e
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul] at e
      exact mul_ne_zero (mul_ne_zero (w_ne_zero a y hya) (w_ne_zero b z hzb)) hr e.symm
    · intro hdisj
      have hm : ((G K a * G K b : Matrix.SpecialLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
          ((G K b * G K a : Matrix.SpecialLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
        rw [hNab, hNab, dot_disj a b hdisj, dot_disj b a hdisj.symm, zero_smul, zero_smul]
        abel
      have hcomm : G K a * G K b = G K b * G K a :=
        Matrix.SpecialLinearGroup.ext _ _ (fun i j => by rw [hm])
      show (QuotientGroup.mk (G K a) : ProjectiveSpecialLinearGroup (Fin d) K) *
        QuotientGroup.mk (G K b) = QuotientGroup.mk (G K b) * QuotientGroup.mk (G K a)
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]

end OMA.S_mo_278875_c2.Pf

open OMA.S_mo_278875_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_278875_c2.main := by
  intro p _ l d _ hd _
  exact solution' p (GaloisField p l) hd
