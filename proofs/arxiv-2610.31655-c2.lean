import OMAStatements.S_arxiv_2610_31655_c2
import Mathlib

/-!
Proof of arxiv-2610.31655-c2. Source of the argument: J.-R. Li, M. Oren Perlstein, R. J. Tessler, arXiv 2610.31655
(Theorem on quantum rational promotions, part (a), and its appendix), with the quasi-homomorphism criterion of
Chang, Huang and Li recalled there. The Ore argument for the quantum torus is the usual dimension count.
-/

namespace OMA.S_arxiv_2610_31655_c2

section gen
variable {k : Type*} [CommRing k] {v : kˣ} {I J : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {F F' : Type*} [DivisionRing F] [Algebra k F]
  [DivisionRing F'] [Algebra k F']

lemma form_add_left (Λ : Matrix I I ℤ) (a b c : I → ℤ) :
    form Λ (a + b) c = form Λ a c + form Λ b c := by simp [form, add_dotProduct]
lemma form_add_right (Λ : Matrix I I ℤ) (a b c : I → ℤ) :
    form Λ a (b + c) = form Λ a b + form Λ a c := by
  simp [form, Matrix.mulVec_add, dotProduct_add]
lemma form_smul_left (Λ : Matrix I I ℤ) (n : ℤ) (a c : I → ℤ) :
    form Λ (n • a) c = n * form Λ a c := by
  simp only [form, smul_dotProduct, smul_eq_mul]
lemma form_smul_right (Λ : Matrix I I ℤ) (n : ℤ) (a c : I → ℤ) :
    form Λ a (n • c) = n * form Λ a c := by
  simp only [form, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma form_zero_left (Λ : Matrix I I ℤ) (c : I → ℤ) : form Λ 0 c = 0 := by simp [form]
lemma form_zero_right (Λ : Matrix I I ℤ) (c : I → ℤ) : form Λ c 0 = 0 := by simp [form]

lemma form_conj (Λ E : Matrix I I ℤ) (a b : I → ℤ) :
    form (E.transpose * Λ * E) a b = form Λ (E.mulVec a) (E.mulVec b) := by
  unfold form
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

lemma units_smul_zpow (u : kˣ) (x : F) (n : ℤ) : (u • x) ^ n = (u ^ n) • x ^ n := by
  have hinv : ∀ (w : kˣ) (y : F), (w • y)⁻¹ = w⁻¹ • y⁻¹ := by
    intro w y
    by_cases hy : y = 0
    · subst hy; simp
    · apply inv_eq_of_mul_eq_one_right
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hy, mul_inv_cancel, one_smul]
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, smul_pow]
  | negSucc n => simp only [zpow_negSucc, smul_pow, hinv]

lemma qcomm_zpow {A B : F} {c : kˣ} (h : A * B = c • (B * A)) (n : ℤ) :
    A * B ^ n = (c ^ n) • (B ^ n * A) := by
  have h1 : SemiconjBy A B (c • B) := by
    unfold SemiconjBy; rw [h, smul_mul_assoc]
  have h2 := h1.zpow_right₀ n
  unfold SemiconjBy at h2
  rw [h2, units_smul_zpow, smul_mul_assoc]

lemma qprod_zpow {A B : F} {t : ℤ} (h : A * B = (v ^ (2 * t)) • (B * A)) (hA : A ≠ 0) (n : ℤ) :
    ((v ^ (-t)) • (A * B)) ^ n = (v ^ (-(t * n ^ 2))) • (A ^ n * B ^ n) := by
  by_cases hB : B = 0
  · subst hB
    by_cases hn : n = 0
    · subst hn; simp
    · simp [zero_zpow n hn]
  have hP : (v ^ (-t)) • (A * B) ≠ 0 := by
    rw [smul_ne_zero_iff_ne]; exact mul_ne_zero hA hB
  have key : ∀ n : ℤ, (v ^ (-(t * (n+1) ^ 2))) • (A ^ (n+1) * B ^ (n+1)) =
      ((v ^ (-(t * n ^ 2))) • (A ^ n * B ^ n)) * ((v ^ (-t)) • (A * B)) := by
    intro n
    have h3 : B ^ n * A = (v ^ (-(2 * t * n))) • (A * B ^ n) := by
      rw [qcomm_zpow h n, smul_smul, ← zpow_mul, ← zpow_add]; simp
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add, mul_assoc (A ^ n), ← mul_assoc (B ^ n),
      h3, smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add, zpow_add_one₀ hA, zpow_add_one₀ hB]
    congr 1
    · congr 1; ring
    · simp only [mul_assoc]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [key, ← ih, zpow_add_one₀ hP]
  | pred n ih =>
    have := key (-(n:ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [zpow_sub_one₀ hP, ih, this, mul_assoc, mul_inv_cancel₀ hP, mul_one]

/-- action of the mutation matrix -/
lemma mutMat_mulVec (B : Matrix I I ℤ) (i : I) (a : I → ℤ) (j : I) :
    (mutMat B i).mulVec a j = if j = i then -a i else a j + a i * max (-B j i) 0 := by
  have : (mutMat B i).mulVec a j = ∑ l, mutMat B i j l * a l := rfl
  rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ l ∈ Finset.univ.erase i, mutMat B i j l * a l = if j = i then 0 else a j := by
    split_ifs with hj
    · apply Finset.sum_eq_zero
      intro l hl
      have : l ≠ i := (Finset.mem_erase.mp hl).1
      simp [mutMat, this, hj, this.symm]
    · rw [Finset.sum_eq_single j]
      · simp [mutMat, hj]
      · intro l hl hlj
        have : l ≠ i := (Finset.mem_erase.mp hl).1
        simp [mutMat, this, hlj.symm]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h
  rw [h2]
  by_cases hj : j = i
  · simp [mutMat, hj]
  · simp [mutMat, hj]; ring

lemma mutMat_self (B : Matrix I I ℤ) (i : I) (a : I → ℤ) :
    (mutMat B i).mulVec a i = -a i := by rw [mutMat_mulVec, if_pos rfl]

lemma mutMat_ne (B : Matrix I I ℤ) (i : I) (a : I → ℤ) {j : I} (hj : j ≠ i) :
    (mutMat B i).mulVec a j = a j + a i * max (-B j i) 0 := by rw [mutMat_mulVec, if_neg hj]

lemma mutMat_of_zero (B : Matrix I I ℤ) (i : I) (a : I → ℤ) (h : a i = 0) :
    (mutMat B i).mulVec a = a := by
  ext j; rw [mutMat_mulVec]; split_ifs with hj
  · subst hj; simp [h]
  · simp [h]

lemma mutMat_expNeg (B : Matrix I I ℤ) (i : I) (h0 : B i i = 0) :
    (mutMat B i).mulVec (expNeg B i) = Pi.single i 1 := by
  ext j; rw [mutMat_mulVec]; split_ifs with hj
  · subst hj; simp [expNeg, h0]
  · simp [expNeg, h0, hj]

lemma mutMat_single (B : Matrix I I ℤ) (i : I) (h0 : B i i = 0) :
    (mutMat B i).mulVec (Pi.single i 1) = expNeg B i := by
  ext j; rw [mutMat_mulVec]; split_ifs with hj
  · subst hj; simp [expNeg, h0]
  · simp [expNeg, hj]

lemma mutMat_invol (B : Matrix I I ℤ) (i : I) (a : I → ℤ) :
    (mutMat B i).mulVec ((mutMat B i).mulVec a) = a := by
  ext j
  by_cases hj : j = i
  · subst hj; rw [mutMat_self, mutMat_self, neg_neg]
  · rw [mutMat_ne _ _ _ hj, mutMat_ne _ _ _ hj, mutMat_self]; ring

lemma vec_split (i : I) (a : I → ℤ) :
    a = Function.update a i 0 + (a i) • (Pi.single i 1 : I → ℤ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma mutMat_split (B : Matrix I I ℤ) (i : I) (h0 : B i i = 0) (a : I → ℤ) :
    (mutMat B i).mulVec a = Function.update a i 0 + (a i) • expNeg B i := by
  conv_lhs => rw [vec_split i a]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, mutMat_single B i h0, mutMat_of_zero]
  simp

lemma mutMat_exch (B : Matrix I I ℤ) (i : I) (h0 : B i i = 0) (j : I) :
    (mutMat B i).mulVec (col (mutExch B i) j) =
      col B j + (if j = i then -2 else max (B i j) 0) • col B i := by
  ext p
  rw [mutMat_mulVec]
  by_cases hj : j = i
  · subst hj
    by_cases hp : p = j
    · subst hp; simp [col, mutExch, h0]
    · simp [col, mutExch, h0, hp]; ring
  · by_cases hp : p = i
    · subst hp; simp [col, mutExch, h0, hj]
    · simp only [col, mutExch, hp, hj, if_false, or_false, true_or, if_true, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rcases le_total 0 (B p i) with h1 | h1 <;> rcases le_total 0 (B i j) with h2 | h2 <;>
        simp [h1, h2] <;> ring

lemma mutate_frame (S : Seed I F) (i : I) (h0 : S.exch i i = 0) (a : I → ℤ) :
    (S.mutate v i).frame a =
      (v ^ (-(a i * form S.comm (Function.update a i 0) (expNeg S.exch i)))) •
      (S.frame (Function.update a i 0) *
        (S.frame (expPos S.exch i) + S.frame (expNeg S.exch i)) ^ (a i)) := by
  have h1 : (Pi.single i (a i) : I → ℤ) = (a i) • (Pi.single i 1 : I → ℤ) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [Seed.mutate]
  rw [form_conj, mutMat_of_zero _ _ (Function.update a i 0) (by simp), h1, Matrix.mulVec_smul,
    mutMat_single _ _ h0, form_smul_right]

/-- invariants -/
structure Inv (v : kˣ) (mutI : I → Prop) (mutJ : J → Prop) (σ : I → J) (S : Seed I F) (T : Seed J F)
    (R : (I → ℤ) →ₗ[ℤ] (J → ℤ)) : Prop where
  hY : ∀ a, S.frame a = T.frame (R a)
  h1 : ∀ a i, mutI i → R a (σ i) = a i
  h2 : ∀ i, mutI i → R (col S.exch i) = col T.exch (σ i)
  h3 : ∀ a b, form T.comm (R a) (R b) = form S.comm a b
  h4 : ∀ j, mutJ j → ∀ a, form T.comm (col T.exch j) a = 2 * a j
  skew : ∀ a b, form T.comm a b = - form T.comm b a
  z0 : T.frame 0 = 1
  zr : ∀ a f, (∀ j, mutJ j → f j = 0) →
    T.frame a * T.frame f = (v ^ form T.comm a f) • T.frame (a + f)
  zl : ∀ a f, (∀ j, mutJ j → f j = 0) →
    T.frame f * T.frame a = (v ^ form T.comm f a) • T.frame (a + f)

theorem Inv.step {mutI : I → Prop} {mutJ : J → Prop} {σ : I → J} {S : Seed I F} {T : Seed J F}
    {R : (I → ℤ) →ₗ[ℤ] (J → ℤ)} (H : Inv v mutI mutJ σ S T R)
    (hσ : ∀ i, mutI i → mutJ (σ i)) (hsurj : ∀ j, mutJ j → ∃ i, mutI i ∧ σ i = j)
    (hinj : ∀ i i', mutI i → mutI i' → σ i = σ i' → i = i') (i : I) (hi : mutI i) :
    Inv v mutI mutJ σ (S.mutate v i) (T.mutate v (σ i))
      ((mutMat T.exch (σ i)).mulVecLin ∘ₗ R ∘ₗ (mutMat S.exch i).mulVecLin) := by
  obtain ⟨hY, h1, h2, h3, h4, skew, z0, zr, zl⟩ := H
  -- principal parts agree
  have hpr : ∀ p j, mutI p → mutI j → T.exch (σ p) (σ j) = S.exch p j := by
    intro p j hp hj
    have := congrFun (h2 j hj) (σ p)
    rw [h1 _ _ hp] at this
    exact this.symm
  have hself : ∀ a, form T.comm a a = 0 := fun a => by have := skew a a; omega
  have ht0 : T.exch (σ i) (σ i) = 0 := by
    have := h4 (σ i) (hσ i hi) (col T.exch (σ i))
    rw [hself] at this
    simp only [col] at this; omega
  have hs0 : S.exch i i = 0 := by rw [← hpr i i hi hi, ht0]
  have hskewB : ∀ p j, mutJ p → mutJ j → T.exch p j = - T.exch j p := by
    intro p j hp hj
    have e1 := h4 p hp (col T.exch j)
    have e2 := h4 j hj (col T.exch p)
    have e3 := skew (col T.exch p) (col T.exch j)
    simp only [col] at e1 e2 e3; omega
  set κ := σ i with hκ
  set β := col T.exch κ with hβ
  set ωm := expNeg T.exch κ with hωm
  set ωp := expPos T.exch κ with hωp
  have hωκ : ωm κ = -1 := by simp [hωm, expNeg, ht0]
  have hωd : ωp = ωm + β := by
    ext j
    simp only [hωp, hωm, hβ, expPos, expNeg, col, Pi.add_apply]
    rcases le_total 0 (T.exch j κ) with h | h <;> simp [h]
  have hwd : expPos S.exch i = expNeg S.exch i + col S.exch i := by
    ext j
    simp only [expPos, expNeg, col, Pi.add_apply]
    rcases le_total 0 (S.exch j i) with h | h <;> simp [h]
  obtain ⟨h, hh⟩ : ∃ h, h = R (expNeg S.exch i) - ωm := ⟨_, rfl⟩
  have hRm : R (expNeg S.exch i) = ωm + h := by rw [hh]; abel
  have hRp : R (expPos S.exch i) = ωp + h := by
    rw [hwd, map_add, h2 i hi, hRm, hωd]; abel
  have hfro : ∀ j, mutJ j → h j = 0 := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := hsurj j hj
    rw [hh, Pi.sub_apply, h1 _ _ hp]
    simp only [hωm, expNeg, hκ, hpr p i hp hi]
    by_cases hpi : p = i
    · subst hpi; simp
    · have : σ p ≠ σ i := fun e => hpi (hinj _ _ hp hi e)
      simp [hpi, this]
  have hmut : mutJ κ := hσ i hi
  set t := form T.comm h ωm with ht
  have hhβ : ∀ f : J → ℤ, (∀ j, mutJ j → f j = 0) → form T.comm f ωp = form T.comm f ωm := by
    intro f hf
    rw [hωd, form_add_right, skew f β, h4 κ hmut, hf κ hmut]; simp
  set Y := T.frame ωp + T.frame ωm with hYdef
  have hfY : ∀ f : J → ℤ, (∀ j, mutJ j → f j = 0) →
      T.frame f * Y = (v ^ (2 * form T.comm f ωm)) • (Y * T.frame f) := by
    intro f hf
    rw [hYdef, mul_add, add_mul, zl _ _ hf, zl _ _ hf, zr _ _ hf, zr _ _ hf, hhβ f hf,
      skew ωp f, skew ωm f, hhβ f hf, smul_add, smul_smul, smul_smul, ← zpow_add]
    congr 3 <;> ring_nf
  have hfne : ∀ f : J → ℤ, (∀ j, mutJ j → f j = 0) → T.frame f ≠ 0 := by
    intro f hf h0
    have := zr f (-f) (by intro j hj; simp [hf j hj])
    rw [h0, zero_mul, add_neg_cancel, z0] at this
    have h5 := (smul_ne_zero_iff_ne (v ^ form T.comm f (-f)) (x := (1 : F))).mpr one_ne_zero
    exact h5 this.symm
  have hfpow : ∀ f : J → ℤ, (∀ j, mutJ j → f j = 0) → ∀ n : ℤ, T.frame f ^ n = T.frame (n • f) := by
    intro f hf n
    have hmul : ∀ n : ℤ, T.frame ((n + 1) • f) = T.frame (n • f) * T.frame f := by
      intro n
      rw [zr _ _ hf, form_smul_left, hself, mul_zero, zpow_zero, one_smul, add_smul, one_smul]
    induction n using Int.induction_on with
    | zero => simp [z0]
    | succ n ih => rw [hmul, ← ih, zpow_add_one₀ (hfne f hf)]
    | pred n ih =>
      have := hmul (-(n:ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [zpow_sub_one₀ (hfne f hf), ih, this, mul_assoc, mul_inv_cancel₀ (hfne f hf), mul_one]
  have hRY : S.frame (expPos S.exch i) + S.frame (expNeg S.exch i) =
      (v ^ (-t)) • (T.frame h * Y) := by
    rw [hY, hY, hRp, hRm, hYdef, mul_add, zl _ _ hfro, zl _ _ hfro, hhβ h hfro, ← ht, smul_add,
      smul_smul, smul_smul, ← zpow_add]
    simp
  have hR' : ∀ a : I → ℤ, (mutMat T.exch κ).mulVec (R ((mutMat S.exch i).mulVec a)) =
      (R (Function.update a i 0) + (a i) • h) + (a i) • Pi.single κ 1 := by
    intro a
    rw [mutMat_split _ _ hs0, map_add, map_smul, hRm, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_add, mutMat_expNeg _ _ ht0, mutMat_of_zero _ _ h (hfro κ hmut),
      mutMat_of_zero _ _ (R _) (by rw [hκ, h1 _ _ hi]; simp), smul_add]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have e0 : (R (Function.update a i 0) + (a i) • h) κ = 0 := by
      simp [hκ, h1 _ _ hi, hfro _ (hσ i hi)]
    have e1 : ((R (Function.update a i 0) + (a i) • h) + (a i) • (Pi.single κ 1 : J → ℤ)) κ = a i := by
      rw [Pi.add_apply, e0]; simp
    have e2 : Function.update ((R (Function.update a i 0) + (a i) • h) +
        (a i) • (Pi.single κ 1 : J → ℤ)) κ 0 = R (Function.update a i 0) + (a i) • h := by
      ext j
      by_cases hj : j = κ
      · subst hj; rw [e0]; simp
      · simp [hj]
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [hR', mutate_frame _ _ hs0, mutate_frame _ _ ht0, e1, e2, hRY, qprod_zpow (hfY h hfro)
      (hfne h hfro), hfpow h hfro, hY, mul_smul_comm, smul_smul, ← mul_assoc,
      zr _ _ (by intro j hj; simp [hfro j hj]), smul_mul_assoc, smul_smul, ← zpow_add, ← zpow_add]
    congr 2
    rw [← h3, hRm, form_add_right, form_add_left, form_smul_left, form_smul_right, ← ht]
    ring
  · intro a p hp
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    by_cases hpi : p = i
    · subst hpi
      rw [hκ, mutMat_self, h1 _ _ hi, mutMat_self, neg_neg]
    · have : σ p ≠ σ i := fun e => hpi (hinj _ _ hp hi e)
      rw [hκ, mutMat_ne _ _ _ this, h1 _ _ hp, h1 _ _ hi, mutMat_ne _ _ _ hpi, mutMat_self,
        hpr _ _ hp hi]
      ring
  · intro j hj
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    have e1 : (S.mutate v i).exch = mutExch S.exch i := rfl
    have e2 : (T.mutate v κ).exch = mutExch T.exch κ := rfl
    rw [e1, e2, mutMat_exch _ _ hs0, map_add, map_smul, h2 j hj, h2 i hi]
    have e3 : (if j = i then (-2 : ℤ) else max (S.exch i j) 0) =
        (if σ j = κ then (-2 : ℤ) else max (T.exch κ (σ j)) 0) := by
      by_cases hji : j = i
      · subst hji; simp [hκ]
      · have : σ j ≠ κ := fun e => hji (hinj _ _ hj hi e)
        rw [if_neg hji, if_neg this, hκ, hpr _ _ hi hj]
    rw [e3, ← mutMat_exch _ _ ht0, mutMat_invol]
  · intro a b
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    have e1 : (S.mutate v i).comm = (mutMat S.exch i).transpose * S.comm * mutMat S.exch i := rfl
    have e2 : (T.mutate v κ).comm = (mutMat T.exch κ).transpose * T.comm * mutMat T.exch κ := rfl
    rw [e1, e2, form_conj, form_conj, mutMat_invol, mutMat_invol, h3]
  · intro j hj a
    have e1 : (T.mutate v κ).exch = mutExch T.exch κ := rfl
    have e2 : (T.mutate v κ).comm = (mutMat T.exch κ).transpose * T.comm * mutMat T.exch κ := rfl
    rw [e1, e2, form_conj, mutMat_exch _ _ ht0, form_add_left, form_smul_left, h4 j hj, h4 κ hmut,
      mutMat_self]
    by_cases hjκ : j = κ
    · rw [hjκ, mutMat_self, if_pos rfl]; ring
    · rw [mutMat_ne _ _ _ hjκ, if_neg hjκ, hskewB κ j hmut hj]; ring
  · intro a b
    have e2 : (T.mutate v κ).comm = (mutMat T.exch κ).transpose * T.comm * mutMat T.exch κ := rfl
    rw [e2, form_conj, form_conj, skew]
  · rw [mutate_frame _ _ ht0]; simp [z0]
  all_goals
    intro a f hf
    have e2 : (T.mutate v κ).comm = (mutMat T.exch κ).transpose * T.comm * mutMat T.exch κ := rfl
    have hfκ := hf κ hmut
    have hup : Function.update f κ 0 = f := by rw [← hfκ]; simp
    have e3 : (T.mutate v κ).frame f = T.frame f := by
      rw [mutate_frame _ _ ht0, hfκ, hup]; simp
    have e4 : Function.update (a + f) κ 0 = Function.update a κ 0 + f := by
      ext j
      by_cases hj : j = κ
      · subst hj; simp [hfκ]
      · simp [hj]
    rw [e3, mutate_frame _ _ ht0, mutate_frame _ _ ht0, e2, form_conj, mutMat_of_zero _ _ f hfκ,
      mutMat_split _ _ ht0, e4, Pi.add_apply, hfκ, add_zero, ← hYdef]
  · have e5 : Y ^ (a κ) * T.frame f =
        (v ^ (-(2 * form T.comm f ωm * a κ))) • (T.frame f * Y ^ (a κ)) := by
      rw [qcomm_zpow (hfY f hf), smul_smul, ← zpow_mul, ← zpow_add]; simp
    rw [smul_mul_assoc, mul_assoc, e5, mul_smul_comm, ← mul_assoc, zr _ _ hf, smul_mul_assoc,
      smul_smul, smul_smul, smul_smul, ← zpow_add, ← zpow_add, ← zpow_add]
    congr 2
    rw [form_add_left, form_add_left, form_smul_left, skew (expNeg T.exch κ) f]
    ring
  · rw [mul_smul_comm, ← mul_assoc, zl _ _ hf, smul_mul_assoc,
      smul_smul, smul_smul, ← zpow_add, ← zpow_add]
    congr 2
    rw [form_add_right, form_add_left, form_smul_right]
    ring

end gen

section ore
variable {k : Type*} [CommRing k] {v : kˣ} {I J : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {F F' : Type*} [DivisionRing F] [Algebra k F]
  [DivisionRing F'] [Algebra k F']

/-- box of exponents -/
noncomputable def box (I : Type*) [Fintype I] [DecidableEq I] (N : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(N:ℤ)) N)

lemma mem_box {N : ℕ} {u : I → ℤ} : u ∈ box I N ↔ ∀ i, -(N:ℤ) ≤ u i ∧ u i ≤ N := by
  simp [box, Fintype.mem_piFinset]

lemma card_box (N : ℕ) : (box I N).card = (2 * N + 1) ^ Fintype.card I := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
  congr 1; omega

lemma growth (s d : ℕ) : ∃ N : ℕ, (2 * (N + d) + 1) ^ s < 2 * (2 * N + 1) ^ s := by
  refine ⟨s * (2 * d) + 1, ?_⟩
  set N := s * (2 * d) + 1 with hN
  have hx : (0:ℚ) < 2 * (N + d) + 1 := by positivity
  have hb := one_add_mul_le_pow (a := -(2 * d : ℚ) / (2 * (N + d) + 1)) (by
    rw [le_div_iff₀ hx]; have : (0:ℚ) ≤ N := by positivity
    have : (0:ℚ) ≤ d := by positivity
    linarith) s
  have e1 : (1 : ℚ) + -(2 * d : ℚ) / (2 * (N + d) + 1) = (2 * N + 1) / (2 * (N + d) + 1) := by
    field_simp; ring
  rw [e1, div_pow] at hb
  have e2 : (1:ℚ)/2 < 1 + (s:ℚ) * (-(2 * d : ℚ) / (2 * (N + d) + 1)) := by
    have hNq : (N:ℚ) = s * (2 * d) + 1 := by rw [hN]; push_cast; ring
    have : (s:ℚ) * (-(2 * d : ℚ) / (2 * (N + d) + 1)) = -(s * (2 * d)) / (2 * (N + d) + 1) := by ring
    rw [this]
    have h3 : -(1:ℚ)/2 < -(s * (2 * d)) / (2 * (N + d) + 1) := by
      rw [lt_div_iff₀ hx]
      have : (0:ℚ) ≤ d := by positivity
      linarith
    linarith
  have h4 := lt_of_lt_of_le e2 hb
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : ((2 * (N + d) + 1 : ℕ) : ℚ) ^ s < 2 * ((2 * N + 1 : ℕ):ℚ) ^ s := by
    push_cast; linarith
  exact_mod_cast h5

/-- Ore condition for a domain with a q-commuting basis of monomials -/
lemma ore_of_frame {T : Type*} [Ring T] [Algebra k T] [NoZeroDivisors T] [Nontrivial T]
    (Λ : Matrix I I ℤ) (W : (I → ℤ) → T)
    (hmul : ∀ a b, W a * W b = (v ^ form Λ a b) • W (a + b)) (hind : LinearIndependent k W)
    (hspan : ∀ t : T, ∃ l : (I → ℤ) →₀ k, Finsupp.linearCombination k W l = t)
    (a b : T) (hb : b ≠ 0) : ∃ x y : T, x ≠ 0 ∧ x * a = y * b := by
  classical
  by_cases ha : a = 0
  · exact ⟨1, 0, one_ne_zero, by simp [ha]⟩
  have : Nontrivial k := by
    by_contra hk
    rw [not_nontrivial_iff_subsingleton] at hk
    have h1 : (1 : T) = 0 := by
      rw [← one_smul k (1:T), Subsingleton.elim (1:k) 0, zero_smul]
    exact one_ne_zero h1
  obtain ⟨la, rfl⟩ := hspan a
  obtain ⟨lb, rfl⟩ := hspan b
  -- common bound
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ u ∈ la.support ∪ lb.support, u ∈ box I d := by
    refine ⟨(la.support ∪ lb.support).sup (fun u => Finset.univ.sup (fun i => (u i).natAbs)), ?_⟩
    intro u hu
    rw [mem_box]
    intro i
    have h1 : (u i).natAbs ≤ (la.support ∪ lb.support).sup
        (fun u => Finset.univ.sup (fun i => (u i).natAbs)) :=
      le_trans (Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun u : I → ℤ => Finset.univ.sup (fun i => (u i).natAbs)) hu)
    omega
  obtain ⟨N, hN⟩ := growth (Fintype.card I) d
  have hmem : ∀ l : (I → ℤ) →₀ k, (∀ u ∈ l.support, u ∈ box I d) → ∀ u ∈ box I N,
      W u * Finsupp.linearCombination k W l ∈
        Submodule.span k (((box I (N + d)).image W : Finset T) : Set T) := by
    intro l hl u hu
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    refine Submodule.sum_mem _ (fun w hw => ?_)
    rw [mul_smul_comm, hmul]
    refine Submodule.smul_mem _ _ ?_
    rw [Units.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe]
    refine Finset.mem_image_of_mem _ ?_
    rw [mem_box] at *
    intro i
    have h1 := hu i
    have h2 := mem_box.mp (hl w hw) i
    simp only [Pi.add_apply]; push_cast; omega
  let g : (box I N) ⊕ (box I N) → T :=
    Sum.elim (fun u => W u * Finsupp.linearCombination k W la)
      (fun u => W u * Finsupp.linearCombination k W lb)
  have hnot : ¬ LinearIndependent k g := by
    intro hg
    have h1 := linearIndependent_le_span_aux' g hg (((box I (N + d)).image W : Finset T) : Set T) (by
      rintro _ ⟨u | u, rfl⟩
      · exact hmem la (fun w hw => hd w (Finset.mem_union_left _ hw)) u u.2
      · exact hmem lb (fun w hw => hd w (Finset.mem_union_right _ hw)) u u.2)
    have h2 : Fintype.card (((box I (N + d)).image W : Finset T) : Set T) ≤ (box I (N+d)).card := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
      exact Finset.card_image_le
    rw [Fintype.card_sum, Fintype.card_coe, card_box] at h1
    rw [card_box] at h2
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨c, hc, j, hj⟩ := hnot
  rw [Fintype.sum_sum_type] at hc
  simp only [g, Sum.elim_inl, Sum.elim_inr, ← smul_mul_assoc, ← Finset.sum_mul] at hc
  have hsub : ∀ e : box I N → k, (∑ u, e u • W u) = 0 → ∀ u, e u = 0 := by
    have h1 : LinearIndependent k (fun u : box I N => W u) := hind.comp _ Subtype.val_injective
    exact fun e he => Fintype.linearIndependent_iff.mp h1 e he
  refine ⟨∑ u, c (Sum.inl u) • W u, -∑ u, c (Sum.inr u) • W u, ?_, ?_⟩
  · intro h0
    rw [h0, zero_mul, zero_add] at hc
    have h1 := (mul_eq_zero.mp hc).resolve_right hb
    rcases j with u | u
    · exact hj (hsub (fun u => c (Sum.inl u)) h0 u)
    · exact hj (hsub (fun u => c (Sum.inr u)) h1 u)
  · rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hc

open nonZeroDivisors OreLocalization in
/-- extension of a monomial map to skew fields -/
theorem extend_frame {Λi : Matrix I I ℤ} {Λo : Matrix J J ℤ} {X : (I → ℤ) → F} {Z : (J → ℤ) → F'}
    (hX : IsToricFrame v Λi X) (hZ : IsToricFrame v Λo Z) (R : (I → ℤ) →ₗ[ℤ] (J → ℤ))
    (hR : Function.Injective R) (h3 : ∀ a b, form Λo (R a) (R b) = form Λi a b) :
    ∃ Ψ : F →ₐ[k] F', ∀ a, Ψ (X a) = Z (R a) := by
  let W : (I → ℤ) → F × F' := fun a => (X a, Z (R a))
  have hWmul : ∀ a b, W a * W b = (v ^ form Λi a b) • W (a + b) := by
    intro a b
    ext
    · simp [W, hX.map_mul]
    · simp [W, hZ.map_mul, h3]
  let T : Subalgebra k (F × F') := (Submodule.span k (Set.range W)).toSubalgebra
    (Submodule.subset_span ⟨0, by simp [W, hX.map_zero, hZ.map_zero]⟩) (by
      intro x y hx hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          rw [hWmul, Units.smul_def]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        | zero => simp
        | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
        | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
      | zero => simp
      | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
      | smul c x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1)
  have hTmem : ∀ x, x ∈ T ↔ x ∈ Submodule.span k (Set.range W) := fun x => Iff.rfl
  let W' : (I → ℤ) → T := fun a => ⟨W a, (hTmem _).mpr (Submodule.subset_span ⟨a, rfl⟩)⟩
  have hspan : ∀ t : T, ∃ l : (I → ℤ) →₀ k, Finsupp.linearCombination k W' l = t := by
    intro t
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp ((hTmem _).mp t.2)
    refine ⟨l, Subtype.ext ?_⟩
    rw [← hl, Finsupp.linearCombination_apply]
    simp [Finsupp.sum, W']
  let p1 : T →+* F := (RingHom.fst F F').comp T.val.toRingHom
  let p2 : T →+* F' := (RingHom.snd F F').comp T.val.toRingHom
  have hp1 : ∀ l : (I → ℤ) →₀ k, p1 (Finsupp.linearCombination k W' l) =
      Finsupp.linearCombination k X l := by
    intro l
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum, W', W, p1, Prod.fst_sum]
  have hp2 : ∀ l : (I → ℤ) →₀ k, p2 (Finsupp.linearCombination k W' l) =
      Finsupp.linearCombination k (Z ∘ R) l := by
    intro l
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum, W', W, p2, Prod.snd_sum]
  have hp1i : Function.Injective p1 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨l, rfl⟩ := hspan t
    rw [hp1] at ht
    rw [(linearIndependent_iff.mp hX.indep) l ht]; simp
  have hp2i : Function.Injective p2 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨l, rfl⟩ := hspan t
    rw [hp2] at ht
    rw [(linearIndependent_iff.mp (hZ.indep.comp _ hR)) l ht]; simp
  have : NoZeroDivisors T := hp1i.noZeroDivisors p1 (map_zero _) (map_mul _)
  have : Nontrivial T := ⟨⟨0, 1, fun h => by
    have := congrArg p1 h; simp at this⟩⟩
  have hind : LinearIndependent k W' := by
    rw [linearIndependent_iff]
    intro l hl
    have := congrArg p1 hl
    rw [hp1, map_zero] at this
    exact (linearIndependent_iff.mp hX.indep) l this
  have hore : ∀ (a : T) (b : T⁰), ∃ (x : T⁰) (y : T), (x : T) * a = y * b := by
    intro a b
    obtain ⟨x, y, hx, hxy⟩ := ore_of_frame (v := v) Λi W' (by
      intro a b; apply Subtype.ext; exact hWmul a b) hind hspan a b (nonZeroDivisors.ne_zero b.2)
    exact ⟨⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩, y, hxy⟩
  choose den num hdn using hore
  let _ : OreLocalization.OreSet T⁰ := OreLocalization.oreSetOfNoZeroDivisors num den hdn
  let u1 : T⁰ →* Fˣ := Units.liftRight ((p1 : T →* F).comp T⁰.subtype)
    (fun s => Units.mk0 (p1 s) (by
      intro h; exact nonZeroDivisors.ne_zero s.2 (hp1i (by rw [h, map_zero])))) (fun s => rfl)
  let u2 : T⁰ →* F'ˣ := Units.liftRight ((p2 : T →* F').comp T⁰.subtype)
    (fun s => Units.mk0 (p2 s) (by
      intro h; exact nonZeroDivisors.ne_zero s.2 (hp2i (by rw [h, map_zero])))) (fun s => rfl)
  let φ1 : OreLocalization T⁰ T →+* F := OreLocalization.universalHom p1 u1 (fun s => rfl)
  let φ2 : OreLocalization T⁰ T →+* F' := OreLocalization.universalHom p2 u2 (fun s => rfl)
  have hφ1 : ∀ t : T, φ1 (OreLocalization.numeratorHom t) = p1 t := fun t =>
    OreLocalization.universalHom_commutes p1 u1 (fun s => rfl)
  have hφ2 : ∀ t : T, φ2 (OreLocalization.numeratorHom t) = p2 t := fun t =>
    OreLocalization.universalHom_commutes p2 u2 (fun s => rfl)
  have hsurj : Function.Surjective φ1 := by
    have h1 : (⊤ : Subfield F) ≤ RingHom.fieldRange (K := OreLocalization T⁰ T) φ1 := by
      rw [← hX.generates, Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨OreLocalization.numeratorHom (algebraMap k T c), by rw [hφ1]; rfl⟩
      · exact ⟨OreLocalization.numeratorHom (W' a), by rw [hφ1]; rfl⟩
    intro x
    exact h1 (Subfield.mem_top x)
  have hinj : Function.Injective φ1 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using OreLocalization.ind with
    | _ r s =>
      have h1 : φ1 (r /ₒ s) = ((u1 s)⁻¹ : Fˣ) * p1 r := OreLocalization.universalHom_apply p1 u1 (fun s => rfl)
      rw [h1] at hx
      have h2 : p1 r = 0 := (mul_eq_zero.mp hx).resolve_left (Units.ne_zero _)
      have h3 : r = 0 := hp1i (by rw [h2, map_zero])
      rw [h3, OreLocalization.zero_oreDiv]
  let e : OreLocalization T⁰ T ≃+* F := RingEquiv.ofBijective φ1 ⟨hinj, hsurj⟩
  have he : ∀ t : T, e.symm (p1 t) = OreLocalization.numeratorHom t := by
    intro t
    rw [RingEquiv.symm_apply_eq]
    exact (hφ1 t).symm
  refine ⟨{ (φ2.comp e.symm.toRingHom) with
    commutes' := fun c => ?_ }, fun a => ?_⟩
  · show φ2 (e.symm (algebraMap k F c)) = algebraMap k F' c
    have h1 : algebraMap k F c = p1 (algebraMap k T c) := rfl
    rw [h1, he, hφ2]; rfl
  · show φ2 (e.symm (X a)) = Z (R a)
    have h1 : X a = p1 (W' a) := rfl
    rw [h1, he, hφ2]; rfl

end ore

lemma weakSep_image (d : ℕ → ℕ) (hd : StrictMono d) (I J : Finset ℕ) :
    weakSep (I.image d) (J.image d) = weakSep I J := by
  have h1 : ∀ A B : Finset ℕ, A.image d \ B.image d = (A \ B).image d := fun A B =>
    (Finset.image_sdiff A B hd.injective).symm
  unfold weakSep
  rw [h1, h1]
  simp only [Finset.forall_mem_image, hd.lt_iff_lt, Finset.filter_image,
    Finset.card_image_of_injective _ hd.injective]

/-- evaluation when `J \ I` surrounds `I \ J` -/
lemma weakSep_eq_left {I J P Q : Finset ℕ} (h : J \ I = P ∪ Q)
    (hP : ∀ j ∈ P, ∀ i ∈ I \ J, j < i) (hQ : ∀ j ∈ Q, ∀ i ∈ I \ J, i < j)
    (hne : (I \ J).Nonempty) : weakSep I J = Q.card - P.card := by
  obtain ⟨x, hx⟩ := hne
  unfold weakSep
  rw [if_pos]
  · congr 2
    · congr 1; ext j; rw [h]; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h2 x hx) (by have := hP j h1 x hx; omega)
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hQ j h1⟩
    · congr 1; ext j; rw [h]; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (h2 x hx) (by have := hQ j h1 x hx; omega)
      · intro h1; exact ⟨Or.inl h1, hP j h1⟩
  · intro j hj
    rw [h, Finset.mem_union] at hj
    rcases hj with hj | hj
    · right; exact hP j hj
    · left; exact hQ j hj

/-- evaluation when `I \ J` surrounds `J \ I` -/
lemma weakSep_eq_right {I J P Q : Finset ℕ} (h : I \ J = P ∪ Q)
    (hP : ∀ i ∈ P, ∀ j ∈ J \ I, i < j) (hQ : ∀ i ∈ Q, ∀ j ∈ J \ I, j < i)
    (hPn : P.Nonempty) (hQn : Q.Nonempty)
    (hne : (J \ I).Nonempty) : weakSep I J = P.card - Q.card := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp⟩ := hPn
  obtain ⟨q, hq⟩ := hQn
  unfold weakSep
  rw [if_neg]
  · congr 2
    · congr 1; ext j; rw [h]; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (h2 x hx) (by have := hQ j h1 x hx; omega)
      · intro h1; exact ⟨Or.inl h1, hP j h1⟩
    · congr 1; ext j; rw [h]; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h2 x hx) (by have := hP j h1 x hx; omega)
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hQ j h1⟩
  · intro hall
    have hpI : p ∈ I \ J := by rw [h]; exact Finset.mem_union_left _ hp
    have hqI : q ∈ I \ J := by rw [h]; exact Finset.mem_union_right _ hq
    have e1 := hP p hp x hx
    have e2 := hQ q hq x hx
    rcases hall x hx with h3 | h3
    · have := h3 q hqI; omega
    · have := h3 p hpI; omega

lemma weakSep_self (I : Finset ℕ) : weakSep I I = 0 := by simp [weakSep]

/-- closed formula pieces -/
def kap (r h s k : ℕ) : ℕ := min r (min h (max (r - s) (h - k)))

lemma kap_zero {r h s k : ℕ} (h1 : r ≤ s) (h2 : h ≤ k) : kap r h s k = 0 := by
  unfold kap; omega
lemma kap_row {r h s k : ℕ} (h1 : h - k ≤ r - s) : kap r h s k = min h (r - s) := by
  unfold kap; omega
lemma kap_col {r h s k : ℕ} (h1 : r - s ≤ h - k) : kap r h s k = min r (h - k) := by
  unfold kap; omega
lemma kap_corner {x y s k : ℕ} (h : x = 0 ∨ y = 0) : kap s k x y = min s k := by
  unfold kap; omega
lemma kap_corner' {x y s k : ℕ} (h : x = 0 ∨ y = 0) : kap x y s k = 0 := by
  unfold kap; omega
/-- the exponent between two rectangle minors -/
def lamv (r h s k : ℕ) : ℤ := (kap s k r h : ℤ) - kap r h s k

lemma lamv_a1 {r h s k : ℕ} (h1 : r ≤ s) (h2 : h ≤ k) (h3 : k - h ≤ s - r) :
    lamv r h s k = min (k:ℤ) (s - r) := by
  unfold lamv; rw [kap_row h3, kap_zero h1 h2]; omega
lemma lamv_a2 {r h s k : ℕ} (h1 : r ≤ s) (h2 : h ≤ k) (h3 : s - r ≤ k - h) :
    lamv r h s k = min (s:ℤ) (k - h) := by
  unfold lamv; rw [kap_col h3, kap_zero h1 h2]; omega
lemma lamv_b1 {r h s k : ℕ} (h1 : s ≤ r) (h2 : k ≤ h) (h3 : h - k ≤ r - s) :
    lamv r h s k = -min (h:ℤ) (r - s) := by
  unfold lamv; rw [kap_row h3, kap_zero h1 h2]; omega
lemma lamv_b2 {r h s k : ℕ} (h1 : s ≤ r) (h2 : k ≤ h) (h3 : r - s ≤ h - k) :
    lamv r h s k = -min (r:ℤ) (h - k) := by
  unfold lamv; rw [kap_col h3, kap_zero h1 h2]; omega
lemma lamv_c {r h s k : ℕ} (h1 : r ≤ s) (h2 : k ≤ h) :
    lamv r h s k = min (k:ℤ) (s - r) - min (r:ℤ) (h - k) := by
  unfold lamv; rw [kap_row (r := s) (by omega), kap_col (r := r) (by omega)]; omega
lemma lamv_d {r h s k : ℕ} (h1 : s ≤ r) (h2 : h ≤ k) :
    lamv r h s k = min (s:ℤ) (k - h) - min (h:ℤ) (r - s) := by
  unfold lamv; rw [kap_col (r := s) (by omega), kap_row (r := r) (by omega)]; omega


set_option maxHeartbeats 4000000 in
lemma second_diff' (r c s k : ℕ) (hsk : (s = 0 ∧ k = 0) ∨ (1 ≤ s ∧ 1 ≤ k)) :
    lamv (r+2) (c+2) s k + lamv (r+1) c s k + lamv r (c+1) s k - lamv (r+1) (c+2) s k -
      lamv (r+2) (c+1) s k - lamv r c s k = if s = r + 1 ∧ k = c + 1 then 2 else 0 := by
  have hs : s < r ∨ s = r ∨ s = r + 1 ∨ s = r + 2 ∨ r + 2 < s := by omega
  have hk : k < c ∨ k = c ∨ k = c + 1 ∨ k = c + 2 ∨ c + 2 < k := by omega
  have hd : r + k + 1 < c + s ∨ r + k + 1 = c + s ∨ r + k = c + s ∨ r + k = c + s + 1 ∨
    c + s + 1 < r + k := by omega
  rcases hs with hs | hs | hs | hs | hs <;> rcases hk with hk | hk | hk | hk | hk <;>
    rcases hd with hd | hd | hd | hd | hd <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [lamv_a1, lamv_a2, lamv_b1, lamv_b2, lamv_c, lamv_d, if_pos, if_neg]
       omega)


set_option maxHeartbeats 4000000 in
lemma unary_num (M r c s k : ℕ) (hr : r ≤ M) (hs : s ≤ M) (hM : 1 ≤ M)
    (h1 : (r = 0 ∧ c = 0) ∨ (1 ≤ r ∧ 1 ≤ c)) (h2 : (s = 0 ∧ k = 0) ∨ (1 ≤ s ∧ 1 ≤ k)) :
    lamv r (c+1) s (k+1) + lamv M 1 s (k+1) - lamv r 1 s (k+1) + lamv r (c+1) M 1 +
      lamv M 1 M 1 - lamv r 1 M 1 - lamv r (c+1) s 1 - lamv M 1 s 1 + lamv r 1 s 1 =
      lamv r c s k := by
  have hc : c = 0 ∨ 1 ≤ c := by omega
  have hk : k = 0 ∨ 1 ≤ k := by omega
  rcases lt_trichotomy r s with hrs | hrs | hrs <;> rcases lt_trichotomy c k with hck | hck | hck <;>
    rcases le_total (r + k) (c + s) with hd | hd <;>
    first
    | (exfalso; omega)
    | (rcases Nat.lt_or_ge k (s - r + 1) with h5 | h5 <;> rcases Nat.lt_or_ge c (r - s + 1) with h6 | h6 <;>
       first
       | (exfalso; omega)
       | (simp (disch := omega) only [lamv_a1, lamv_a2, lamv_b1, lamv_b2, lamv_c, lamv_d]
          omega))

lemma unary_num1 (M r c k : ℕ) (hr : r ≤ M) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (h1 : (r = 0 ∧ c = 0) ∨ (1 ≤ r ∧ 1 ≤ c)) :
    lamv r (c+1) (M+1) (k+1) + lamv M 1 (M+1) (k+1) - lamv r 1 (M+1) (k+1) =
      lamv r c (M+1) k := by
  rcases le_total c k with hck | hck <;> rcases le_total (r + k) (c + (M+1)) with hd | hd <;>
    rcases Nat.lt_or_ge k (M + 1 - r + 1) with h5 | h5 <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [lamv_a1, lamv_a2, lamv_b1, lamv_b2, lamv_c, lamv_d]
       omega)

lemma lamv_anti (r h s k : ℕ) : lamv r h s k = - lamv s k r h := by unfold lamv; ring


lemma card_rect {m r c : ℕ} (hr : r ≤ m) :
    (Finset.Icc 1 (m - r) ∪ Finset.Icc (m - r + c + 1) (m + c)).card = m := by
  rw [Finset.card_union_of_disjoint]
  · simp only [Nat.card_Icc]; omega
  · rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_Icc] at hx hy; omega

lemma weakSep_left' {I J P Q : Finset ℕ} (h : J \ I = P ∪ Q)
    (hP : ∀ j ∈ P, ∀ i ∈ I \ J, j < i) (hQ : ∀ j ∈ Q, ∀ i ∈ I \ J, i < j)
    (hc : I.card = J.card) : weakSep I J = Q.card - P.card := by
  by_cases hne : (I \ J).Nonempty
  · exact weakSep_eq_left h hP hQ hne
  · have h0 : I \ J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 : J \ I = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_sdiff_comm hc.symm, h0]; rfl
    rw [h1] at h
    have h2 := (Finset.union_eq_empty.mp h.symm)
    simp [weakSep, h0, h1, h2.1, h2.2]

lemma weakSep_right' {I J P Q : Finset ℕ} (h : I \ J = P ∪ Q)
    (hP : ∀ i ∈ P, ∀ j ∈ J \ I, i < j) (hQ : ∀ i ∈ Q, ∀ j ∈ J \ I, j < i)
    (hc : I.card = J.card) : weakSep I J = P.card - Q.card := by
  have hcc : (I \ J).card = (J \ I).card := Finset.card_sdiff_comm hc
  by_cases hne : (J \ I).Nonempty
  · by_cases hPn : P.Nonempty
    · by_cases hQn : Q.Nonempty
      · exact weakSep_eq_right h hP hQ hPn hQn hne
      · have h0 : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQn
        subst h0
        rw [Finset.union_empty] at h
        rw [weakSep_left' (P := ∅) (Q := J \ I) (by simp) (by simp)
          (by intro j hj i hi; exact hP i (h ▸ hi) j hj) hc, ← hcc, h]
    · have h0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPn
      subst h0
      rw [Finset.empty_union] at h
      rw [weakSep_left' (P := J \ I) (Q := ∅) (by simp)
        (by intro j hj i hi; exact hQ i (h ▸ hi) j hj) (by simp) hc, ← hcc, h]
  · have h0 : J \ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 : I \ J = ∅ := by
      rw [← Finset.card_eq_zero, hcc, h0]; rfl
    rw [h1] at h
    have h2 := (Finset.union_eq_empty.mp h.symm)
    simp [weakSep, h0, h1, h2.1, h2.2]

lemma mem_rect {m r h x : ℕ} : x ∈ (Finset.Icc 1 (m - r) ∪ Finset.Icc (m - r + h + 1) (m + h)) ↔
    (1 ≤ x ∧ x ≤ m - r) ∨ (m - r + h + 1 ≤ x ∧ x ≤ m + h) := by simp

lemma weakSep_rect {m r h s k : ℕ} (hr : r ≤ m) (hs : s ≤ m) :
    weakSep (Finset.Icc 1 (m - r) ∪ Finset.Icc (m - r + h + 1) (m + h))
      (Finset.Icc 1 (m - s) ∪ Finset.Icc (m - s + k + 1) (m + k)) = lamv r h s k := by
  have hc := (card_rect (m := m) (r := r) (c := h) hr).trans (card_rect (c := k) hs).symm
  have hcc := Finset.card_sdiff_comm hc
  obtain ⟨a, rfl⟩ : ∃ a, m = a + r := ⟨m - r, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, a + r = b + s := ⟨a + r - s, by omega⟩
  have ha1 : a + r - r = a := by omega
  have hb1 : a + r - s = b := by omega
  have mI : ∀ x, x ∈ (Finset.Icc 1 (a + r - r) ∪ Finset.Icc (a + r - r + h + 1) (a + r + h)) ↔
    (1 ≤ x ∧ x ≤ a) ∨ (a + h + 1 ≤ x ∧ x ≤ a + r + h) := by intro x; rw [mem_rect, ha1]
  have mJ : ∀ x, x ∈ (Finset.Icc 1 (a + r - s) ∪ Finset.Icc (a + r - s + k + 1) (a + r + k)) ↔
    (1 ≤ x ∧ x ≤ b) ∨ (b + k + 1 ≤ x ∧ x ≤ a + r + k) := by intro x; rw [mem_rect, hb1]
  generalize (Finset.Icc 1 (a + r - r) ∪ Finset.Icc (a + r - r + h + 1) (a + r + h)) = I at *
  generalize (Finset.Icc 1 (a + r - s) ∪ Finset.Icc (a + r - s + k + 1) (a + r + k)) = J at *
  clear hr hs ha1 hb1
  rcases le_total r s with h1 | h1 <;> rcases le_total h k with h2 | h2
  · rw [weakSep_left' (P := ∅) (Q := J \ I) (by simp) (by simp) (by
      intro j hj i hi
      rw [Finset.mem_sdiff, mI, mJ] at hi hj
      clear hc hcc mI mJ; omega) hc]
    by_cases h3 : k - h ≤ s - r
    · have e : I \ J = Finset.Icc (b + 1) (min a (b + k)) := by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_Icc]; clear hc hcc mI mJ; omega
      rw [← hcc, e, Nat.card_Icc, Finset.card_empty, lamv_a1 h1 h2 h3]; clear hc hcc mI mJ e; omega
    · have e : J \ I = Finset.Icc (max (a + r + h + 1) (b + k + 1)) (a + r + k) := by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_Icc]; clear hc hcc mI mJ; omega
      rw [e, Nat.card_Icc, Finset.card_empty, lamv_a2 h1 h2 (by omega)]; clear hc hcc mI mJ e; omega
  · rw [weakSep_right' (P := Finset.Icc (b + 1) (min a (b + k)))
      (Q := Finset.Icc (max (a + r + k + 1) (a + h + 1)) (a + r + h)) (by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        clear hc hcc mI mJ; omega) (by
      intro i hi j hj
      rw [Finset.mem_sdiff, mI, mJ] at hj
      rw [Finset.mem_Icc] at hi
      clear hc hcc mI mJ; omega) (by
      intro i hi j hj
      rw [Finset.mem_sdiff, mI, mJ] at hj
      rw [Finset.mem_Icc] at hi
      clear hc hcc mI mJ; omega) hc]
    rw [Nat.card_Icc, Nat.card_Icc, lamv_c h1 h2]; clear hc hcc mI mJ; omega
  · rw [weakSep_left' (P := Finset.Icc (a + 1) (min b (a + h)))
      (Q := Finset.Icc (max (a + r + h + 1) (b + k + 1)) (a + r + k)) (by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        clear hc hcc mI mJ; omega) (by
      intro i hi j hj
      rw [Finset.mem_sdiff, mI, mJ] at hj
      rw [Finset.mem_Icc] at hi
      clear hc hcc mI mJ; omega) (by
      intro i hi j hj
      rw [Finset.mem_sdiff, mI, mJ] at hj
      rw [Finset.mem_Icc] at hi
      clear hc hcc mI mJ; omega) hc]
    rw [Nat.card_Icc, Nat.card_Icc, lamv_d h1 h2]; clear hc hcc mI mJ; omega
  · rw [weakSep_left' (P := J \ I) (Q := ∅) (by simp) (by
      intro j hj i hi
      rw [Finset.mem_sdiff, mI, mJ] at hi hj
      clear hc hcc mI mJ; omega) (by simp) hc]
    by_cases h3 : h - k ≤ r - s
    · have e : J \ I = Finset.Icc (a + 1) (min b (a + h)) := by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_Icc]; clear hc hcc mI mJ; omega
      rw [e, Nat.card_Icc, Finset.card_empty, lamv_b1 h1 h2 h3]; clear hc hcc mI mJ e; omega
    · have e : I \ J = Finset.Icc (max (a + r + k + 1) (a + h + 1)) (a + r + h) := by
        ext x; rw [Finset.mem_sdiff, mI, mJ, Finset.mem_Icc]; clear hc hcc mI mJ; omega
      rw [← hcc, e, Nat.card_Icc, Finset.card_empty, lamv_b2 h1 h2 (by omega)]
      clear hc hcc mI mJ e; omega

lemma Pos.row_le {m L : ℕ} (p : Pos m L) : p.row ≤ m := by
  rcases p with _ | ⟨r, c⟩
  · simp [Pos.row]
  · simp only [Pos.row]; omega

lemma rectComm_eq {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (p q : Pos m L) :
    rectComm d m L p q = lamv p.row p.column q.row q.column := by
  unfold rectComm rectLabel
  rw [weakSep_image d hd, weakSep_rect p.row_le q.row_le]

lemma srcLabel_mono : StrictMono srcLabel := by
  intro a b h; unfold srcLabel; split_ifs <;> omega

/-- the unit vector at a grid point, the corner being at every `(0, y)` and `(x, 0)` -/
def pt {m L : ℕ} (x y : ℕ) : Pos m L → ℤ := fun p =>
  if (p.row = x ∧ p.column = y) ∨ (p.row = 0 ∧ (x = 0 ∨ y = 0)) then 1 else 0

lemma Pos.ext' {m L : ℕ} {p q : Pos m L} (h1 : p.row = q.row) (h2 : p.column = q.column) : p = q := by
  rcases p with _ | ⟨r, c⟩ <;> rcases q with _ | ⟨r', c'⟩ <;>
    simp_all [Pos.row, Pos.column, Fin.ext_iff]

lemma Pos.col_zero {m L : ℕ} (p : Pos m L) : (p.row = 0 ∧ p.column = 0) ∨
    (1 ≤ p.row ∧ 1 ≤ p.column ∧ p.column ≤ L) := by
  rcases p with _ | ⟨r, c⟩
  · left; exact ⟨rfl, rfl⟩
  · right; simp only [Pos.row, Pos.column]; omega

lemma single_eq_pt {m L : ℕ} (q : Pos m L) : (Pi.single q 1 : Pos m L → ℤ) = pt q.row q.column := by
  ext p
  unfold pt
  have h1 := p.col_zero
  have h2 := q.col_zero
  by_cases h : p = q
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, if_neg]
    intro h3
    apply h
    apply Pos.ext' <;> omega

set_option maxHeartbeats 2000000 in
lemma col_exch {m L : ℕ} (p : Pos m L) (h1 : 1 ≤ p.row) (h2 : p.row + 1 ≤ m)
    (h3 : p.column + 1 ≤ L) :
    col (rectExch m L) p = pt (p.row + 1) (p.column + 1) + pt p.row (p.column - 1) +
      pt (p.row - 1) p.column - pt p.row (p.column + 1) - pt (p.row + 1) p.column -
      pt (p.row - 1) (p.column - 1) := by
  ext q
  have e1 := p.col_zero
  have e2 := q.col_zero
  simp only [col, rectExch, rectArrow, pt, Pi.add_apply, Pi.sub_apply]
  obtain ⟨a, ha⟩ : ∃ a, p.row = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, p.column = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, q.row = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, q.column = d := ⟨_, rfl⟩
  rw [ha] at h1 h2 e1
  rw [hb] at h3 e1
  rw [hc, hd] at e2
  simp only [ha, hb, hc, hd]
  clear ha hb hc hd
  have e1' : 1 ≤ a ∧ 1 ≤ b := by omega
  clear e1
  have hc : (c = 0 ∧ d = 0) ∨ (1 ≤ c ∧ 1 ≤ d ∧ (c + 1 < a ∨ c + 1 = a ∨ c = a ∨ c = a + 1 ∨ a + 1 < c)) := by
    omega
  have hd : d + 1 < b ∨ d + 1 = b ∨ d = b ∨ d = b + 1 ∨ b + 1 < d := by omega
  have ha : a = 1 ∨ 1 < a := by omega
  have hb : b = 1 ∨ 1 < b := by omega
  clear e2
  rcases hc with ⟨hc, hd'⟩ | ⟨hc1, hd1, hc⟩
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp (disch := omega) only [if_pos, if_neg] <;> norm_num
  · clear ha hb
    rcases hc with hc | hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd | hd <;>
      simp (disch := omega) only [if_pos, if_neg] <;> norm_num

lemma exists_pos {m L : ℕ} (x y : ℕ) (hx : x ≤ m) (hy : y ≤ L) :
    ∃ p : Pos m L, pt x y = (Pi.single p 1 : Pos m L → ℤ) ∧
      ((1 ≤ x ∧ 1 ≤ y ∧ p.row = x ∧ p.column = y) ∨ ((x = 0 ∨ y = 0) ∧ p = none)) := by
  by_cases h : 1 ≤ x ∧ 1 ≤ y
  · refine ⟨some (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩), ?_, ?_⟩
    · rw [single_eq_pt]
      congr 1 <;> simp only [Pos.row, Pos.column] <;> omega
    · left; refine ⟨h.1, h.2, ?_, ?_⟩ <;> simp only [Pos.row, Pos.column] <;> omega
  · refine ⟨none, ?_, Or.inr ⟨by omega, rfl⟩⟩
    rw [single_eq_pt]
    ext p
    have e1 := p.col_zero
    have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    simp only [pt, e2, e3]
    congr 1
    apply propext
    omega

lemma form_single {I : Type*} [Fintype I] [DecidableEq I] (Λ : Matrix I I ℤ) (p q : I) :
    form Λ (Pi.single p 1) (Pi.single q 1) = Λ p q := by
  simp [form]

lemma form_pt {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (x y : ℕ) (hx : x ≤ m) (hy : y ≤ L)
    (q : Pos m L) : form (rectComm d m L) (pt x y) (Pi.single q 1) =
      lamv x y q.row q.column := by
  obtain ⟨p, hp, h⟩ := exists_pos (m := m) (L := L) x y hx hy
  rw [hp, form_single, rectComm_eq hd]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h3, h4]
  · subst h2
    have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    rw [e2, e3]
    unfold lamv
    rw [kap_corner' h1, kap_corner h1, kap_corner' (Or.inl rfl), kap_corner (Or.inl rfl)]


lemma vec_eq_sum {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℤ) :
    a = ∑ q, a q • (Pi.single q 1 : I → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma form_sum_right {I ι : Type*} [Fintype I] (s : Finset ι) (Λ : Matrix I I ℤ)
    (x : I → ℤ) (c : ι → ℤ) (y : ι → I → ℤ) :
    form Λ x (∑ q ∈ s, c q • y q) = ∑ q ∈ s, c q * form Λ x (y q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_right, form_smul_right, ih]

lemma form_sum_left {I ι : Type*} [Fintype I] (s : Finset ι) (Λ : Matrix I I ℤ)
    (x : I → ℤ) (c : ι → ℤ) (y : ι → I → ℤ) :
    form Λ (∑ q ∈ s, c q • y q) x = ∑ q ∈ s, c q * form Λ (y q) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_left, form_smul_left, ih]

lemma form_neg_left {I : Type*} [Fintype I] [DecidableEq I] (Λ : Matrix I I ℤ) (a c : I → ℤ) :
    form Λ (-a) c = -form Λ a c := by
  have := form_smul_left Λ (-1) a c
  simpa using this

lemma form_sub_left {I : Type*} [Fintype I] [DecidableEq I] (Λ : Matrix I I ℤ) (a b c : I → ℤ) :
    form Λ (a - b) c = form Λ a c - form Λ b c := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, sub_eq_add_neg]

/-- compatibility of the rectangles seed -/
lemma rect_compat {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (p : Pos m L) (h1 : 1 ≤ p.row)
    (h2 : p.row + 1 ≤ m) (h3 : p.column + 1 ≤ L) (a : Pos m L → ℤ) :
    form (rectComm d m L) (col (rectExch m L) p) a = 2 * a p := by
  have key : ∀ q, form (rectComm d m L) (col (rectExch m L) p) (Pi.single q 1) =
      if q = p then 2 else 0 := by
    intro q
    have e1 := p.col_zero
    have e2 := q.col_zero
    rw [col_exch p h1 h2 h3]
    simp only [form_sub_left, form_add_left]
    rw [form_pt hd _ _ (by omega) (by omega), form_pt hd _ _ (by omega) (by omega),
      form_pt hd _ _ (by omega) (by omega), form_pt hd _ _ (by omega) (by omega),
      form_pt hd _ _ (by omega) (by omega), form_pt hd _ _ (by omega) (by omega)]
    have h0 := second_diff' (p.row - 1) (p.column - 1) q.row q.column (by omega)
    have g1 : p.row - 1 + 2 = p.row + 1 := by omega
    have g2 : p.column - 1 + 2 = p.column + 1 := by omega
    have g3 : p.row - 1 + 1 = p.row := by omega
    have g4 : p.column - 1 + 1 = p.column := by omega
    rw [g1, g2, g3, g4] at h0
    rw [h0]
    by_cases h : q = p
    · subst h; simp
    · rw [if_neg h, if_neg]; rintro ⟨h4, h5⟩; exact h (Pos.ext' h4 h5)
  conv_lhs => rw [vec_eq_sum a]
  rw [form_sum_right]
  simp only [key]
  simp [mul_comm]

lemma rect_skew {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (a b : Pos m L → ℤ) :
    form (rectComm d m L) a b = - form (rectComm d m L) b a := by
  rw [vec_eq_sum a, vec_eq_sum b]
  simp only [form_sum_right, form_sum_left, form_single, rectComm_eq hd]
  rw [← Finset.sum_neg_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lamv_anti x.row x.column y.row y.column]
  ring

/-- the linear map -/
def unaryLin (m L : ℕ) (hm : 3 ≤ m) : (Pos m L → ℤ) →ₗ[ℤ] (Pos m (L + 1) → ℤ) where
  toFun := unaryExp m L hm
  map_add' a b := by simp [unaryExp, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [unaryExp, mul_smul, Finset.smul_sum]

lemma unaryLin_single (m L : ℕ) (hm : 3 ≤ m) (p : Pos m L) :
    unaryLin m L hm (Pi.single p 1) = unaryCol m L hm p := by
  show unaryExp m L hm _ = _
  unfold unaryExp
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · simp

lemma unaryCol_pt (m L : ℕ) (hm : 3 ≤ m) (p : Pos m L) :
    unaryCol m L hm p = pt p.row (p.column + 1) +
      if p.row + 1 ≤ m then pt (m - 1) 1 - pt p.row 1 else 0 := by
  have hA : (Pi.single (posA m L hm) 1 : Pos m (L+1) → ℤ) = pt (m - 1) 1 := by
    rw [single_eq_pt]
    congr 1
    simp only [posA, Pos.row]; omega
  rcases p with _ | ⟨r, c⟩
  · have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    have e4 : (pt 0 (0 + 1) : Pos m (L+1) → ℤ) = pt 0 1 := rfl
    rw [e2, e3, if_pos (by omega)]
    simp only [unaryCol]
    rw [hA, e4]; abel
  · have e2 : Pos.row (some (r, c) : Pos m L) = r.val + 1 := rfl
    have e3 : Pos.column (some (r, c) : Pos m L) = c.val + 1 := rfl
    have e4 : (Pi.single (some (r, c.succ)) 1 : Pos m (L+1) → ℤ) = pt (r.val + 1) (c.val + 1 + 1) := by
      rw [single_eq_pt]; rfl
    have e5 : (Pi.single (some (r, 0)) 1 : Pos m (L+1) → ℤ) = pt (r.val + 1) 1 := by
      rw [single_eq_pt]; rfl
    simp only [unaryCol]
    rw [hA, e2, e3, e4, e5]
    congr 1
    by_cases h1 : r.val + 1 ≤ m - 2
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : r.val + 1 + 1 ≤ m
      · have h3 : r.val + 1 = m - 1 := by omega
        rw [if_pos h2, h3, sub_self]
      · rw [if_neg h2]

lemma unaryLin_pt (m L : ℕ) (hm : 3 ≤ m) (x y : ℕ) (hx : x ≤ m) (hy : y ≤ L)
    (hxy : x + 1 ≤ m ∨ 1 ≤ y) :
    unaryLin m L hm (pt x y) = pt x (y + 1) +
      if x + 1 ≤ m then pt (m - 1) 1 - pt x 1 else 0 := by
  obtain ⟨p, hp, h⟩ := exists_pos (m := m) (L := L) x y hx hy
  rw [hp, unaryLin_single, unaryCol_pt]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h3, h4]
  · subst h2
    have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    have e4 : (pt 0 (0 + 1) : Pos m (L+1) → ℤ) = pt 0 1 := rfl
    rw [e2, e3, if_pos (by omega), if_pos (by omega), e4]
    rcases h1 with h1 | h1
    · subst h1
      have : (pt 0 (y+1) : Pos m (L+1) → ℤ) = pt 0 1 := by
        ext p
        by_cases h0 : p.row = 0
        · simp [pt, h0]
        · simp [pt, h0]
      rw [this]
    · subst h1; rw [zero_add]; abel

lemma shift_row {m L : ℕ} (p : Pos m L) : (shift p).row = p.row := by
  rcases p with _ | ⟨r, c⟩ <;> rfl

lemma shift_column {m L : ℕ} (p : Pos m L) (h : 1 ≤ p.row) : (shift p).column = p.column + 1 := by
  rcases p with _ | ⟨r, c⟩
  · simp [Pos.row] at h
  · rfl

/-- exchange monomials are preserved -/
lemma unary_exch (m L : ℕ) (hm : 3 ≤ m) (p : Pos m L) (hp : srcMut p) :
    unaryLin m L hm (col (rectExch m L) p) = col (rectExch m (L + 1)) (shift p) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have e1 := p.col_zero
  have hc : 1 ≤ p.column := by omega
  rw [col_exch p h1 h2 h3, col_exch (shift p) (by rw [shift_row]; exact h1)
    (by rw [shift_row]; exact h2) (by rw [shift_column p h1]; omega), shift_row, shift_column p h1]
  simp only [map_add, map_sub]
  rw [unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega),
    unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega),
    unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega),
    unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega),
    unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega),
    unaryLin_pt m L hm _ _ (by omega) (by omega) (by omega)]
  have e5 : p.column - 1 + 1 = p.column := by omega
  have e6 : p.column + 1 - 1 = p.column := by omega
  rw [e5, e6]
  abel

lemma unary_apply_shift (m L : ℕ) (hm : 3 ≤ m) (a : Pos m L → ℤ) (p : Pos m L) (hp : 1 ≤ p.row) :
    unaryLin m L hm a (shift p) = a p := by
  rcases p with _ | ⟨r, c⟩
  · simp [Pos.row] at hp
  show unaryExp m L hm a _ = _
  unfold unaryExp
  rw [Finset.sum_apply, Finset.sum_eq_single (some (r, c))]
  · have h1 : (c.succ = 0) = False := by simp
    simp only [shift, unaryCol, Pi.smul_apply, Pi.add_apply]
    split_ifs <;> simp [Pi.single_apply, posA, h1]
  · rintro (_ | ⟨r', c'⟩) _ hq
    · simp [shift, unaryCol, Pi.single_apply, posA]
    · have h2 : ¬ ((r, c) = (r', c')) := fun h => hq (by rw [h])
      have h3 : ¬ (r = r' ∧ c = c') := fun h => h2 (by rw [h.1, h.2])
      simp only [shift, unaryCol, Pi.smul_apply, Pi.add_apply]
      split_ifs <;> simp [Pi.single_apply, posA, h3]
  · simp

lemma unary_injective (m L : ℕ) (hm : 3 ≤ m) : Function.Injective (unaryLin m L hm) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : ∀ p : Pos m L, 1 ≤ p.row → a p = 0 := by
    intro p hp
    rw [← unary_apply_shift m L hm a p hp, ha]; rfl
  have h2 : a = a none • Pi.single none 1 := by
    ext p
    rcases p with _ | ⟨r, c⟩
    · simp
    · rw [h1 _ (by simp [Pos.row])]; simp
  have h3 : a none = 0 := by
    have h4 : unaryLin m L hm a (posA m L hm) = 0 := by rw [ha]; rfl
    rw [h2, map_smul, unaryLin_single] at h4
    simpa [unaryCol] using h4
  rw [h2, h3]; simp



lemma form_pt_pt {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (x y x' y' : ℕ) (hx : x ≤ m) (hy : y ≤ L)
    (hx' : x' ≤ m) (hy' : y' ≤ L) : form (rectComm d m L) (pt x y) (pt x' y') =
      lamv x y x' y' := by
  obtain ⟨q, hq, h⟩ := exists_pos (m := m) (L := L) x' y' hx' hy'
  rw [hq, form_pt hd x y hx hy]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h3, h4]
  · subst h2
    have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    rw [e2, e3]
    unfold lamv
    rw [kap_corner' (x := x') (y := y') h1, kap_corner (x := x') (y := y') h1,
      kap_corner' (x := 0) (y := 0) (Or.inl rfl), kap_corner (x := 0) (y := 0) (Or.inl rfl)]

lemma form_sub_right {I : Type*} [Fintype I] [DecidableEq I] (Λ : Matrix I I ℤ) (a b c : I → ℤ) :
    form Λ c (a - b) = form Λ c a - form Λ c b := by
  have h1 := form_smul_right Λ (-1) c b
  rw [sub_eq_add_neg, form_add_right]
  have h2 : (-1 : ℤ) • b = -b := by simp
  rw [h2] at h1; rw [h1]; ring

lemma unary_comm_col (m L : ℕ) (hm : 3 ≤ m) (p q : Pos m L) :
    form (rectComm id m (L + 1)) (unaryCol m L hm p) (unaryCol m L hm q) =
      rectComm srcLabel m L p q := by
  have e1 := p.col_zero
  have e2 := q.col_zero
  have e3 := p.row_le
  have e4 := q.row_le
  have hd : StrictMono (id : ℕ → ℕ) := strictMono_id
  have hp1 : p.column ≤ L := by omega
  have hq1 : q.column ≤ L := by omega
  rw [unaryCol_pt, unaryCol_pt, rectComm_eq srcLabel_mono]
  have f := fun (x y x' y' : ℕ) (hx : x ≤ m) (hy : y ≤ L + 1) (hx' : x' ≤ m) (hy' : y' ≤ L + 1) =>
    form_pt_pt hd (L := L + 1) x y x' y' hx hy hx' hy'
  have hM : m - 1 + 1 = m := by omega
  by_cases hr : p.row + 1 ≤ m <;> by_cases hs : q.row + 1 ≤ m
  · rw [if_pos hr, if_pos hs]
    simp only [form_add_left, form_add_right, form_sub_left, form_sub_right]
    rw [f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    have := unary_num (m - 1) p.row p.column q.row q.column (by omega) (by omega) (by omega)
      (by omega) (by omega)
    linarith
  · have hq : q.row = m := by omega
    rw [if_pos hr, if_neg hs]
    simp only [form_add_left, form_add_right, form_sub_left, form_sub_right, form_zero_right]
    rw [f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    have := unary_num1 (m - 1) p.row p.column q.column (by omega) (by omega) (by omega) (by omega)
    rw [hM] at this
    rw [hq]
    linarith
  · have hp : p.row = m := by omega
    rw [if_neg hr, if_pos hs]
    simp only [form_add_left, form_add_right, form_sub_left, form_sub_right, form_zero_left]
    rw [f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      f _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    have := unary_num1 (m - 1) q.row q.column p.column (by omega) (by omega) (by omega) (by omega)
    rw [hM] at this
    rw [hp, lamv_anti m (p.column + 1) q.row, lamv_anti m (p.column + 1) (m - 1),
      lamv_anti m (p.column + 1) q.row, lamv_anti m p.column]
    linarith
  · have hp : p.row = m := by omega
    have hq : q.row = m := by omega
    rw [if_neg hr, if_neg hs]
    simp only [add_zero]
    rw [f _ _ _ _ (by omega) (by omega) (by omega) (by omega), hp, hq]
    rcases le_total p.column q.column with h | h
    · rw [lamv_a2 le_rfl (by omega) (by omega), lamv_a2 le_rfl (by omega) (by omega)]
      push_cast; congr 1; ring
    · rw [lamv_b2 le_rfl (by omega) (by omega), lamv_b2 le_rfl (by omega) (by omega)]
      push_cast; congr 2; ring

/-- the commutation exponents are preserved -/
lemma unary_comm (m L : ℕ) (hm : 3 ≤ m) (a b : Pos m L → ℤ) :
    form (rectComm id m (L + 1)) (unaryLin m L hm a) (unaryLin m L hm b) =
      form (rectComm srcLabel m L) a b := by
  have h : ∀ a, unaryLin m L hm a = ∑ p, a p • unaryCol m L hm p := fun a => rfl
  rw [h, h]
  conv_rhs => rw [vec_eq_sum a, vec_eq_sum b]
  simp only [form_sum_right, form_sum_left, form_single, unary_comm_col]


section asm
variable {k : Type*} [CommRing k] {v : kˣ} {I J : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {F F' : Type*} [DivisionRing F] [Algebra k F]
  [DivisionRing F'] [Algebra k F']

/-- image of a seed under a homomorphism -/
def Seed.push (Ψ : F →ₐ[k] F') (S : Seed I F) : Seed I F' :=
  ⟨fun a => Ψ (S.frame a), S.exch, S.comm⟩

lemma push_mutate (Ψ : F →ₐ[k] F') (S : Seed I F) (i : I) :
    (S.mutate v i).push Ψ = (S.push Ψ).mutate v i := by
  simp only [Seed.push, Seed.mutate, Units.smul_def, map_smul, map_mul, map_zpow₀, map_add]

lemma push_mutates (Ψ : F →ₐ[k] F') (w : List I) : ∀ (S : Seed I F),
    (S.mutates v w).push Ψ = (S.push Ψ).mutates v w := by
  induction w with
  | nil => intro S; rfl
  | cons i w ih =>
    intro S
    have h1 : S.mutates v (i :: w) = (S.mutate v i).mutates v w := rfl
    have h2 : (S.push Ψ).mutates v (i :: w) = ((S.push Ψ).mutate v i).mutates v w := rfl
    rw [h1, h2, ih, push_mutate]

lemma Inv.exch_self {mutI : I → Prop} {mutJ : J → Prop} {σ : I → J} {S : Seed I F} {T : Seed J F}
    {R : (I → ℤ) →ₗ[ℤ] (J → ℤ)} (H : Inv v mutI mutJ σ S T R) (j : J) (hj : mutJ j) :
    T.exch j j = 0 := by
  have h1 := H.h4 j hj (col T.exch j)
  have h2 := H.skew (col T.exch j) (col T.exch j)
  simp only [col] at h1 h2; omega

lemma Inv.iterate {mutI : I → Prop} {mutJ : J → Prop} {σ : I → J}
    (hσ : ∀ i, mutI i → mutJ (σ i)) (hsurj : ∀ j, mutJ j → ∃ i, mutI i ∧ σ i = j)
    (hinj : ∀ i i', mutI i → mutI i' → σ i = σ i' → i = i') (w : List I) :
    ∀ (S : Seed I F) (T : Seed J F) (R : (I → ℤ) →ₗ[ℤ] (J → ℤ)), Inv v mutI mutJ σ S T R →
    (∀ i ∈ w, mutI i) → ∃ R' : (I → ℤ) →ₗ[ℤ] (J → ℤ),
      Inv v mutI mutJ σ (S.mutates v w) (T.mutates v (w.map σ)) R' ∧
      ∀ f : J → ℤ, (∀ j, mutJ j → f j = 0) → (T.mutates v (w.map σ)).frame f = T.frame f := by
  induction w with
  | nil => intro S T R H _; exact ⟨R, H, fun f _ => rfl⟩
  | cons i w ih =>
    intro S T R H hw
    have hi := hw i (by simp)
    obtain ⟨R', h1, h2⟩ := ih _ _ _ (H.step hσ hsurj hinj i hi) (fun j hj => hw j (by simp [hj]))
    refine ⟨R', h1, fun f hf => ?_⟩
    have h3 : (T.mutates v ((i :: w).map σ)) = (T.mutate v (σ i)).mutates v (w.map σ) := rfl
    have hfκ := hf _ (hσ i hi)
    rw [h3, h2 f hf, mutate_frame _ _ (H.exch_self _ (hσ i hi)), hfκ]
    have hup : Function.update f (σ i) 0 = f := by rw [← hfκ]; simp
    rw [hup]; simp

lemma frozen_mem {mutJ : J → Prop} {Λ B : Matrix J J ℤ} {Z : (J → ℤ) → F'}
    (hZ : IsToricFrame v Λ Z) (f : J → ℤ) (hf : ∀ j, mutJ j → f j = 0) :
    Z f ∈ clusterAlgebra v mutJ (⟨Z, B, Λ⟩ : Seed J F') := by
  set A := clusterAlgebra v mutJ (⟨Z, B, Λ⟩ : Seed J F') with hA
  have hadd : ∀ a b, Z a ∈ A → Z b ∈ A → Z (a + b) ∈ A := by
    intro a b ha hb
    have h1 : Z (a + b) = (v ^ (-form Λ a b)) • (Z a * Z b) := by
      rw [hZ.map_mul, smul_smul, ← zpow_add]; simp
    rw [h1, Units.smul_def]
    exact A.smul_mem (A.mul_mem ha hb) _
  have hpos : ∀ j, Z (Pi.single j 1) ∈ A := fun j =>
    Algebra.subset_adjoin (Or.inl ⟨[], by simp, j, rfl⟩)
  have hneg : ∀ j, ¬ mutJ j → Z (-Pi.single j 1) ∈ A := fun j hj =>
    Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩)
  have h0 : Z 0 ∈ A := by rw [hZ.map_zero]; exact A.one_mem
  have hn : ∀ j, ¬ mutJ j → ∀ n : ℤ, Z (n • Pi.single j 1) ∈ A := by
    intro j hj n
    induction n using Int.induction_on with
    | zero => rw [zero_smul]; exact h0
    | succ n ih => rw [add_smul, one_smul]; exact hadd _ _ ih (hpos j)
    | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact hadd _ _ ih (hneg j hj)
  have hs : ∀ s : Finset J, Z (∑ j ∈ s, f j • (Pi.single j 1 : J → ℤ)) ∈ A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine hadd _ _ ?_ ih
      by_cases hm : mutJ a
      · rw [hf a hm, zero_smul]; exact h0
      · exact hn a hm _
  have := hs Finset.univ
  rwa [← vec_eq_sum f] at this

/-- From the invariants to the quasi-homomorphism property. -/
theorem quasi_of_inv {mutI : I → Prop} {mutJ : J → Prop} {σ : I → J}
    (hσ : ∀ i, mutI i → mutJ (σ i)) (hsurj : ∀ j, mutJ j → ∃ i, mutI i ∧ σ i = j)
    (hinj : ∀ i i', mutI i → mutI i' → σ i = σ i' → i = i')
    {Λi Bi : Matrix I I ℤ} {Λo Bo : Matrix J J ℤ} {X : (I → ℤ) → F} {Z : (J → ℤ) → F'}
    (hZ : IsToricFrame v Λo Z) (R : (I → ℤ) →ₗ[ℤ] (J → ℤ)) (Ψ : F →ₐ[k] F')
    (hΨ : ∀ a, Ψ (X a) = Z (R a))
    (h1 : ∀ a i, mutI i → R a (σ i) = a i) (h2 : ∀ i, mutI i → R (col Bi i) = col Bo (σ i))
    (h3 : ∀ a b, form Λo (R a) (R b) = form Λi a b)
    (h4 : ∀ j, mutJ j → ∀ a, form Λo (col Bo j) a = 2 * a j)
    (skew : ∀ a b, form Λo a b = - form Λo b a) :
    (clusterAlgebra v mutI (⟨X, Bi, Λi⟩ : Seed I F) ≤
      (clusterAlgebra v mutJ (⟨Z, Bo, Λo⟩ : Seed J F')).comap Ψ) ∧
    ∀ w : List I, (∀ i ∈ w, mutI i) →
      IsQuasiAt mutI mutJ σ ((⟨X, Bi, Λi⟩ : Seed I F).mutates v w)
        ((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)) Ψ := by
  have H0 : Inv v mutI mutJ σ ((⟨X, Bi, Λi⟩ : Seed I F).push Ψ) (⟨Z, Bo, Λo⟩ : Seed J F') R :=
    { hY := hΨ, h1 := h1, h2 := h2, h3 := h3, h4 := h4, skew := skew, z0 := hZ.map_zero,
      zr := fun a f _ => hZ.map_mul a f
      zl := fun a f _ => by rw [add_comm]; exact hZ.map_mul f a }
  have Hw := fun w hw => Inv.iterate hσ hsurj hinj w _ _ _ H0 hw
  have hfr : ∀ (w : List I) (R' : (I → ℤ) →ₗ[ℤ] (J → ℤ)),
      Inv v mutI mutJ σ (((⟨X, Bi, Λi⟩ : Seed I F).push Ψ).mutates v w)
        ((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)) R' →
      (∀ i, mutI i → ∀ j, mutJ j → (R' (Pi.single i 1) - Pi.single (σ i) 1 : J → ℤ) j = 0) ∧
      (∀ i, ¬ mutI i → ∀ j, mutJ j → (R' (Pi.single i 1)) j = 0) := by
    intro w R' H
    constructor
    · intro i hi j hj
      obtain ⟨p, hp, rfl⟩ := hsurj j hj
      rw [Pi.sub_apply, H.h1 _ _ hp]
      by_cases hpi : p = i
      · subst hpi; simp
      · have : σ p ≠ σ i := fun e => hpi (hinj _ _ hp hi e)
        simp [hpi, this]
    · intro i hi j hj
      obtain ⟨p, hp, rfl⟩ := hsurj j hj
      rw [H.h1 _ _ hp]
      have : p ≠ i := fun e => hi (e ▸ hp)
      simp [this]
  have hpush : ∀ (w : List I) (a : I → ℤ), Ψ (((⟨X, Bi, Λi⟩ : Seed I F).mutates v w).frame a) =
      (((⟨X, Bi, Λi⟩ : Seed I F).push Ψ).mutates v w).frame a := by
    intro w a; rw [← push_mutates]; rfl
  have hpushB : ∀ (w : List I), ((⟨X, Bi, Λi⟩ : Seed I F).mutates v w).exch =
      (((⟨X, Bi, Λi⟩ : Seed I F).push Ψ).mutates v w).exch := by
    intro w; rw [← push_mutates]; rfl
  constructor
  · refine Algebra.adjoin_le ?_
    rintro x (⟨w, hw, i, rfl⟩ | ⟨i, hi, rfl⟩)
    · show Ψ _ ∈ clusterAlgebra v mutJ _
      obtain ⟨R', H, hf⟩ := Hw w hw
      obtain ⟨g1, g2⟩ := hfr w R' H
      rw [hpush, H.hY]
      by_cases hi : mutI i
      · have h5 := H.zr (Pi.single (σ i) 1) _ (g1 i hi)
        rw [add_sub_cancel] at h5
        have h6 : ((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)).frame (R' (Pi.single i 1)) =
            (v ^ (-form ((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)).comm (Pi.single (σ i) 1)
              (R' (Pi.single i 1) - Pi.single (σ i) 1))) •
            (((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)).frame (Pi.single (σ i) 1) *
              ((⟨Z, Bo, Λo⟩ : Seed J F').mutates v (w.map σ)).frame
                (R' (Pi.single i 1) - Pi.single (σ i) 1)) := by
          rw [h5, smul_smul, ← zpow_add]; simp
        rw [h6, Units.smul_def]
        refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
        · refine Algebra.subset_adjoin (Or.inl ⟨w.map σ, ?_, σ i, rfl⟩)
          intro j hj
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
          exact hσ p (hw p hp)
        · rw [hf _ (g1 i hi)]
          exact frozen_mem hZ _ (g1 i hi)
      · rw [hf _ (g2 i hi)]
        exact frozen_mem hZ _ (g2 i hi)
    · show Ψ (X (-Pi.single i 1)) ∈ clusterAlgebra v mutJ _
      rw [hΨ]
      refine frozen_mem hZ _ ?_
      intro j hj
      have := (hfr [] R H0).2 i hi j hj
      rw [map_neg, Pi.neg_apply, this, neg_zero]
  · intro w hw
    obtain ⟨R', H, hf⟩ := Hw w hw
    obtain ⟨g1, g2⟩ := hfr w R' H
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      have := congrFun (H.h2 j hj) (σ i)
      rw [H.h1 _ _ hi] at this
      rw [hpushB]
      exact this.symm
    · intro i hi
      exact ⟨_, g1 i hi, by rw [hpush, H.hY, add_sub_cancel]⟩
    · intro i hi
      exact ⟨_, g2 i hi, by rw [hpush, H.hY]⟩
    · intro i hi
      rw [hpush, H.hY, hpushB, H.h2 i hi]

end asm

lemma compat_of_form {d : ℕ → ℕ} (hd : StrictMono d) {m L : ℕ} (p q : Pos m L) (h1 : 1 ≤ p.row)
    (h2 : p.row + 1 ≤ m) (h3 : p.column + 1 ≤ L) :
    ((rectExch m L).transpose * rectComm d m L) p q = if p = q then 2 else 0 := by
  have h := rect_compat hd p h1 h2 h3 (Pi.single q 1)
  have e : form (rectComm d m L) (col (rectExch m L) p) (Pi.single q 1) =
      ((rectExch m L).transpose * rectComm d m L) p q := by
    simp [form, Matrix.mul_apply, dotProduct, col]
  rw [← e, h]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

lemma shift_bij (m L : ℕ) : Set.BijOn (shift (m := m) (L := L)) {p | srcMut p} {p | tgtMut p} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have := p.col_zero
    have e1 := shift_row p
    have e2 := shift_column p h1
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro p hp q hq h
    apply Pos.ext'
    · rw [← shift_row p, h, shift_row]
    · have h1 := shift_column p hp.1
      have h2 := shift_column q hq.1
      rw [h] at h1; omega
  · rintro (_ | ⟨r, c⟩) hq
    · obtain ⟨h1, _⟩ := hq; simp [Pos.row] at h1
    · obtain ⟨h1, h2, h3, h4⟩ := hq
      simp only [Pos.row, Pos.column] at h1 h2 h3 h4
      refine ⟨some (r, ⟨c.val - 1, by omega⟩), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [Pos.row]; omega
      · simp only [Pos.row]; omega
      · simp only [Pos.column]; omega
      · simp only [shift, Option.some.injEq, Prod.mk.injEq, true_and]
        ext; simp; omega


section classical
variable {K : Type*} [Field K] {m : ℕ}

/-- increasing enumeration of the rectangle label -/
def rectSeq (d : ℕ → ℕ) (m r c : ℕ) (t : ℕ) : ℕ := d (if t < m - r then t + 1 else t + 1 + c)

lemma minor_rect (z : ℕ → Fin m → K) {d : ℕ → ℕ} (hd : StrictMono d) {r c : ℕ} (hr : r ≤ m) :
    minor z (rectLabel d m r c) =
      Matrix.det (fun a b : Fin m => z (rectSeq d m r c b) a) := by
  have hcard : (rectLabel d m r c).card = m := by
    unfold rectLabel; rw [Finset.card_image_of_injective _ hd.injective, card_rect hr]
  have hemb : (fun b : Fin m => rectSeq d m r c b) = (rectLabel d m r c).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique
    · intro b
      unfold rectLabel rectSeq
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_union, Finset.mem_Icc]
      split_ifs <;> omega
    · intro a b hab
      apply hd
      have : a.val < b.val := hab
      have ha := a.isLt
      have hb := b.isLt
      by_cases h1 : a.val < m - r <;> by_cases h2 : b.val < m - r <;> simp only [h1, h2, if_true, if_false] <;> omega
  unfold minor
  rw [dif_pos hcard]
  congr 1
  ext a b
  rw [← hemb]

/-- the complementary minors of the first `m+1` columns -/
noncomputable def cof (z : ℕ → Fin m → K) (j : Fin (m + 1)) : K :=
  Matrix.det (fun a b : Fin m => z ((j.succAbove b).val + 1) a)

lemma minor_erase (z : ℕ → Fin m → K) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ m + 1) :
    minor z ((Finset.Icc 1 (m + 1)).erase j) = cof z ⟨j - 1, by omega⟩ := by
  have hcard : ((Finset.Icc 1 (m + 1)).erase j).card = m := by
    rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]; omega
  have hemb : (fun b : Fin m => ((⟨j - 1, by omega⟩ : Fin (m+1)).succAbove b).val + 1) =
      ((Finset.Icc 1 (m + 1)).erase j).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique
    · intro b
      have h3 := ((⟨j - 1, by omega⟩ : Fin (m+1)).succAbove b).isLt
      have h4 : ((⟨j - 1, by omega⟩ : Fin (m+1)).succAbove b).val ≠ j - 1 := by
        intro h
        exact Fin.succAbove_ne (⟨j - 1, by omega⟩ : Fin (m+1)) b (Fin.ext h)
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    · intro a b hab
      have := (Fin.strictMono_succAbove (⟨j - 1, by omega⟩ : Fin (m+1))) hab
      have h5 : ((⟨j - 1, by omega⟩ : Fin (m+1)).succAbove a).val <
        ((⟨j - 1, by omega⟩ : Fin (m+1)).succAbove b).val := this
      simpa using h5
  unfold minor cof
  rw [dif_pos hcard]
  congr 1
  ext a b
  rw [← hemb]

/-- Cramer relation -/
lemma cramer (z : ℕ → Fin m → K) :
    ∑ i : Fin (m + 1), ((-1) ^ i.val * cof z i) • z (i.val + 1) = 0 := by
  ext a
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of (Fin.cons (fun j => z (j.val + 1) a) (fun b j => z (j.val + 1) b))
  have h0 : M.det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm
    ext j; simp [M]
  rw [Matrix.det_succ_row_zero] at h0
  rw [Finset.sum_apply, Pi.zero_apply, ← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : M 0 i = z (i.val + 1) a := by simp [M]
  have h2 : (M.submatrix Fin.succ i.succAbove) = fun a b : Fin m => z ((i.succAbove b).val + 1) a := by
    ext x y; simp [M]
  rw [h1, h2]
  unfold cof; ring

/-- the coefficients in the promoted vectors -/
noncomputable def pc (z : ℕ → Fin m → K) (j i : ℕ) : K :=
  (-1) ^ (i + j) * (minor z ((Finset.Icc 1 (m + 1)).erase i) /
        minor z ((Finset.Icc 1 (m + 1)).erase j))

lemma promote_high (z : ℕ → Fin m → K) (j : ℕ) (h : 3 ≤ j ∧ j ≤ m) :
    starPromote z j = ∑ i ∈ Finset.Icc j (m + 1), pc z j i • z i := by
  unfold starPromote
  rw [if_pos h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : j ≤ i := (Finset.mem_Icc.mp hi).1
  have h2 : (-1 : K) ^ (i + j) = (-1) ^ (i - j) := by
    have : i + j = (i - j) + 2 * j := by omega
    rw [this, pow_add, pow_mul]; simp
  unfold pc; rw [h2]

lemma promote_low (z : ℕ → Fin m → K) (j : ℕ) (h : 3 ≤ j ∧ j ≤ m) :
    starPromote z j = ∑ i ∈ Finset.Ico 1 j, (-pc z j i) • z i := by
  rw [promote_high z j h]
  have h1 := cramer z
  have h2 : ∑ i : Fin (m + 1), ((-1) ^ i.val * cof z i) • z (i.val + 1) =
      ∑ i ∈ Finset.Icc 1 (m + 1), ((-1) ^ (i + 1) * minor z ((Finset.Icc 1 (m + 1)).erase i)) • z i := by
    rw [Finset.sum_fin_eq_sum_range, Finset.range_eq_Ico, ← Finset.sum_Ico_add_right_sub_eq 0 (m+1) 1]
    have : Finset.Ico (0 + 1) (m + 1 + 1) = Finset.Icc 1 (m + 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [this]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [dif_pos (by omega), minor_erase z i hi.1 hi.2]
    have h3 : i - 1 + 1 = i := by omega
    have h4 : (-1 : K) ^ (i + 1) = (-1) ^ (i - 1) := by
      have : i + 1 = (i - 1) + 2 := by omega
      rw [this, pow_add]; simp
    simp only [h3, h4]
  rw [h2] at h1
  have h5 : ∑ i ∈ Finset.Icc 1 (m + 1), pc z j i • z i = 0 := by
    have h6 : ∀ i, pc z j i • z i = ((-1) ^ (j + 1) / minor z ((Finset.Icc 1 (m + 1)).erase j)) •
        (((-1) ^ (i + 1) * minor z ((Finset.Icc 1 (m + 1)).erase i)) • z i) := by
      intro i
      rw [smul_smul]; congr 1
      unfold pc
      have : (-1 : K) ^ (i + j) = (-1) ^ (j + 1) * (-1) ^ (i + 1) := by
        rw [← pow_add]
        have : j + 1 + (i + 1) = i + j + 2 := by omega
        rw [this, pow_add _ (i + j) 2]; simp
      rw [this]; ring
    simp only [h6, ← Finset.smul_sum, h1, smul_zero]
  have h7 : Finset.Icc 1 (m + 1) = Finset.Ico 1 j ∪ Finset.Icc j (m + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  rw [h7, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hx hy; omega)] at h5
  simp only [neg_smul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right h5

end classical


section classical2
variable {K : Type*} [Field K] {m : ℕ}

lemma tele (f : ℕ → K) (N : ℕ) (hN : 2 ≤ N) (hf : ∀ j, 3 ≤ j → j ≤ N → f j ≠ 0) :
    ∏ b ∈ Finset.Ico 1 N, f (b + 1) / f (b + 2) = f 2 / f (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih (fun j h1 h2 => hf j h1 (by omega))]
    have := hf (n + 1) (by omega) le_rfl
    field_simp

/-- The promoted minor on a rectangle label. -/
lemma promoted_minor (z : ℕ → Fin m → K) (r c : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hrc : 1 ≤ c ∨ r + 1 = m)
    (hz : ∀ j, 3 ≤ j → j ≤ m → minor z ((Finset.Icc 1 (m + 1)).erase j) ≠ 0) :
    Matrix.det (fun a b : Fin m => starPromote z (rectSeq srcLabel m r c b) a) =
      Matrix.det (fun a b : Fin m => z (rectSeq id m r (c + 1) b) a) *
        ∏ b ∈ Finset.Ico 1 (m - r),
          (minor z ((Finset.Icc 1 (m + 1)).erase (b + 1)) /
            minor z ((Finset.Icc 1 (m + 1)).erase (b + 2))) := by
  have hs1 : ∀ b : ℕ, b < m - r → rectSeq srcLabel m r c b = if b = 0 then 1 else b + 2 := by
    intro b hb
    unfold rectSeq srcLabel
    rw [if_pos hb]
    split_ifs <;> omega
  have hs2 : ∀ b : ℕ, ¬ b < m - r → rectSeq srcLabel m r c b = b + c + 2 := by
    intro b hb
    unfold rectSeq srcLabel
    rw [if_neg hb]
    split_ifs <;> omega
  have hu1 : ∀ b : ℕ, b < m - r → rectSeq id m r (c + 1) b = b + 1 := by
    intro b hb; unfold rectSeq; rw [if_pos hb]; rfl
  have hu2 : ∀ b : ℕ, ¬ b < m - r → rectSeq id m r (c + 1) b = b + c + 2 := by
    intro b hb; unfold rectSeq; rw [if_neg hb]; simp only [id]; omega
  -- intermediate matrix
  let P' : Matrix (Fin m) (Fin m) K := fun a b =>
    if b.val < m - r then starPromote z (rectSeq srcLabel m r c b) a else z (b.val + c + 2) a
  let Lo : Matrix (Fin m) (Fin m) K := fun i b =>
    if b.val < m - r then (if i = b then 1 else 0)
    else if b.val + c + 2 ≤ m then
      (if b ≤ i ∧ i.val + c + 2 ≤ m + 1 then pc z (b.val + c + 2) (i.val + c + 2) else 0)
    else (if i = b then 1 else 0)
  let Up : Matrix (Fin m) (Fin m) K := fun i b =>
    if b.val < m - r ∧ b.val ≠ 0 then (if i ≤ b then -pc z (b.val + 2) (i.val + 1) else 0)
    else (if i = b then 1 else 0)
  have e1 : (fun a b : Fin m => starPromote z (rectSeq srcLabel m r c b) a : Matrix (Fin m) (Fin m) K)
      = P' * Lo := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hb : b.val < m - r
    · have : ∀ i, P' a i * Lo i b = if i = b then P' a b else 0 := by
        intro i; simp only [Lo, if_pos hb]
        by_cases hi : i = b
        · subst hi; simp
        · simp [hi]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [P', if_pos hb]
    · rw [hs2 b hb]
      by_cases hb2 : b.val + c + 2 ≤ m
      · have h3 : 3 ≤ b.val + c + 2 := by omega
        rw [promote_high z _ ⟨h3, hb2⟩, Finset.sum_apply]
        have h4 : ∀ i, P' a i * Lo i b = if b ≤ i ∧ i.val + c + 2 ≤ m + 1 then
            pc z (b.val + c + 2) (i.val + c + 2) * z (i.val + c + 2) a else 0 := by
          intro i
          simp only [Lo, if_neg hb, if_pos hb2]
          by_cases hi : b ≤ i ∧ i.val + c + 2 ≤ m + 1
          · have : ¬ i.val < m - r := by have := Fin.le_def.mp hi.1; omega
            simp only [if_pos hi, P', if_neg this]; ring
          · simp only [if_neg hi, mul_zero]
        simp only [h4]
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun i _ => i.val + c + 2) ?_ ?_ ?_ ?_
        · intro i hi
          have h5 := (Finset.mem_filter.mp hi).2
          have := Fin.le_def.mp h5.1
          rw [Finset.mem_Icc]; omega
        · intro i _ j _ h; apply Fin.ext; omega
        · intro x hx
          rw [Finset.mem_Icc] at hx
          refine ⟨⟨x - c - 2, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [Fin.le_def]; show b.val ≤ x - c - 2; omega
            · show x - c - 2 + c + 2 ≤ m + 1; omega
          · show x - c - 2 + c + 2 = x; omega
        · intro i _; simp
      · have : ∀ i, P' a i * Lo i b = if i = b then P' a b else 0 := by
          intro i; simp only [Lo, if_neg hb, if_neg hb2]
          by_cases hi : i = b
          · subst hi; simp
          · simp [hi]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [P', if_neg hb]
        unfold starPromote
        rw [if_neg (by omega)]
  let P : Matrix (Fin m) (Fin m) K := fun a b => z (rectSeq id m r (c + 1) b) a
  have e2 : P' = P * Up := by
    ext a b
    rw [Matrix.mul_apply]
    show P' a b = ∑ i : Fin m, z (rectSeq id m r (c + 1) i) a * Up i b
    by_cases hb : b.val < m - r ∧ b.val ≠ 0
    · have h1 : P' a b = starPromote z (b.val + 2) a := by
        simp only [P', if_pos hb.1]; rw [hs1 b hb.1, if_neg hb.2]
      rw [h1, promote_low z _ ⟨by omega, by omega⟩, Finset.sum_apply]
      have h4 : ∀ i : Fin m, z (rectSeq id m r (c + 1) i) a * Up i b = if i ≤ b then
          -pc z (b.val + 2) (i.val + 1) * z (i.val + 1) a else 0 := by
        intro i
        simp only [Up, if_pos hb]
        by_cases hi : i ≤ b
        · have := Fin.le_def.mp hi
          rw [if_pos hi, if_pos hi, hu1 i (by omega)]; ring
        · rw [if_neg hi, if_neg hi, mul_zero]
      simp only [h4]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have h5 := Fin.le_def.mp (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]; omega
      · intro i _ j _ h; apply Fin.ext; omega
      · intro x hx
        rw [Finset.mem_Ico] at hx
        refine ⟨⟨x - 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.le_def]; show x - 1 ≤ b.val; omega
        · show x - 1 + 1 = x; omega
      · intro i _; simp
    · have : ∀ i : Fin m, z (rectSeq id m r (c + 1) i) a * Up i b =
          if i = b then z (rectSeq id m r (c + 1) b) a else 0 := by
        intro i; simp only [Up, if_neg hb]
        by_cases hi : i = b
        · subst hi; simp
        · simp [hi]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hb1 : b.val < m - r
      · have hb0 : b.val = 0 := by
          by_contra h; exact hb ⟨hb1, h⟩
        simp only [P', if_pos hb1]
        rw [hs1 b hb1, if_pos hb0, hu1 b hb1, hb0]
        unfold starPromote
        rw [if_neg (by omega)]
      · simp only [P', if_neg hb1]
        rw [hu2 b hb1]
  have d1 : Lo.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro b _
      simp only [Lo, if_true, le_refl, true_and]
      split_ifs with h1 h2 h3
      · rfl
      · unfold pc
        rw [div_self (hz _ (by omega) h2), mul_one, ← two_mul, pow_mul]; simp
      · omega
      · rfl
    · intro i b hib
      have h1 : i < b := hib
      have h2 : ¬ i = b := ne_of_lt h1
      have h3 : ¬ (b ≤ i ∧ i.val + c + 2 ≤ m + 1) := fun h => absurd h.1 (not_le.mpr h1)
      simp only [Lo, if_neg h2, if_neg h3, ite_self]
  have d2 : Up.det = ∏ b ∈ Finset.Ico 1 (m - r),
          (minor z ((Finset.Icc 1 (m + 1)).erase (b + 1)) /
            minor z ((Finset.Icc 1 (m + 1)).erase (b + 2))) := by
    rw [Matrix.det_of_isUpperTriangular]
    · have h1 : ∀ b : Fin m, Up b b = (fun b : ℕ => if b ∈ Finset.Ico 1 (m - r) then
          (minor z ((Finset.Icc 1 (m + 1)).erase (b + 1)) /
            minor z ((Finset.Icc 1 (m + 1)).erase (b + 2))) else 1) b.val := by
        intro b
        simp only [Up, if_true, le_refl, Finset.mem_Ico]
        by_cases hb : b.val < m - r ∧ b.val ≠ 0
        · rw [if_pos hb, if_pos (by omega)]
          unfold pc
          have : b.val + 1 + (b.val + 2) = 2 * (b.val + 1) + 1 := by ring
          rw [this, pow_succ, pow_mul]; simp
        · rw [if_neg hb, if_neg (by omega)]
      simp only [h1]
      rw [Fin.prod_univ_eq_prod_range (fun b : ℕ => if b ∈ Finset.Ico 1 (m - r) then
          (minor z ((Finset.Icc 1 (m + 1)).erase (b + 1)) /
            minor z ((Finset.Icc 1 (m + 1)).erase (b + 2))) else 1) m, Finset.prod_ite_mem]
      congr 1
      ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]; omega
    · intro i b hib
      have h1 : b < i := hib
      have h2 : ¬ i = b := ne_of_gt h1
      have h3 : ¬ i ≤ b := not_le.mpr h1
      simp only [Up, if_neg h2, if_neg h3, ite_self]
  rw [e1, Matrix.det_mul, d1, mul_one, e2, Matrix.det_mul, d2]

lemma rectLabel_one (r : ℕ) (hr : r ≤ m) :
    rectLabel id m r 1 = (Finset.Icc 1 (m + 1)).erase (m - r + 1) := by
  unfold rectLabel
  ext x
  simp only [Finset.image_id, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase]
  omega

/-- the exponent matrix is that of unary star promotion -/
theorem classical_link (L : ℕ) (hm : 3 ≤ m) (z : ℕ → Fin m → K)
    (hz : ∀ j, 3 ≤ j → j ≤ m → minor z ((Finset.Icc 1 (m + 1)).erase j) ≠ 0) (p : Pos m L) :
    minor (starPromote z) (rectLabel srcLabel m p.row p.column) =
      ∏ q, minor z (rectLabel id m q.row q.column) ^ (unaryCol m L hm p q) := by
  have hid : StrictMono (id : ℕ → ℕ) := strictMono_id
  rcases p with _ | ⟨r, c⟩
  · -- the corner
    have e2 : Pos.row (none : Pos m L) = 0 := rfl
    have e3 : Pos.column (none : Pos m L) = 0 := rfl
    rw [e2, e3, minor_rect _ srcLabel_mono (by omega)]
    have h1 : ∀ b : Fin m, rectSeq srcLabel m 0 0 b = rectSeq srcLabel m (m - 1) 0 b := by
      intro b; unfold rectSeq; congr 1; split_ifs <;> omega
    simp only [h1]
    rw [promoted_minor z (m - 1) 0 (by omega) (by omega) (by omega) hz]
    have h2 : m - (m - 1) = 1 := by omega
    rw [h2, Finset.Ico_self, Finset.prod_empty, mul_one, ← minor_rect _ hid (by omega)]
    rw [Finset.prod_eq_single (posA m L hm)]
    · have h3 : (posA m L hm).row = m - 1 := by simp only [posA, Pos.row]; omega
      have h4 : (posA m L hm).column = 1 := rfl
      rw [h3, h4]; simp [unaryCol]
    · intro q _ hq; simp [unaryCol, hq]
    · simp
  · have e2 : Pos.row (some (r, c) : Pos m L) = r.val + 1 := rfl
    have e3 : Pos.column (some (r, c) : Pos m L) = c.val + 1 := rfl
    have hr := r.isLt
    rw [e2, e3, minor_rect _ srcLabel_mono (by omega),
      promoted_minor z (r.val + 1) (c.val + 1) (by omega) (by omega) (by omega) hz,
      ← minor_rect _ hid (by omega)]
    by_cases h1 : r.val + 1 ≤ m - 2
    · have t := tele (fun j => minor z ((Finset.Icc 1 (m + 1)).erase j)) (m - (r.val + 1)) (by omega)
        (fun j h2 h3 => hz j h2 (by omega))
      rw [t]
      let qa : Pos m (L + 1) := some (r, c.succ)
      let qd : Pos m (L + 1) := some (r, 0)
      have hA : posA m L hm ≠ qa := by
        intro h
        simp only [posA, qa, Option.some.injEq, Prod.mk.injEq] at h
        exact (Fin.succ_ne_zero c) h.2.symm
      have hD : qd ≠ qa := by
        intro h
        simp only [qd, qa, Option.some.injEq, Prod.mk.injEq] at h
        exact (Fin.succ_ne_zero c) h.2.symm
      have hAD : posA m L hm ≠ qd := by
        intro h
        simp only [posA, qd, Option.some.injEq, Prod.mk.injEq] at h
        have := congrArg Fin.val h.1
        simp only at this; omega
      have hu : ∀ q, unaryCol m L hm (some (r, c)) q =
          (if q = qa then 1 else 0) + ((if q = posA m L hm then 1 else 0) - (if q = qd then 1 else 0)) := by
        intro q
        simp only [unaryCol, if_pos h1, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        rfl
      have hsub : ({qa, posA m L hm, qd} : Finset (Pos m (L + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_insert (by simp [hA.symm, hD.symm]), Finset.prod_insert (by simp [hAD]),
          Finset.prod_singleton, hu, hu, hu]
        have g1 : Pos.row qa = r.val + 1 := rfl
        have g2 : Pos.column qa = c.val + 1 + 1 := rfl
        have g3 : Pos.row qd = r.val + 1 := rfl
        have g4 : Pos.column qd = 1 := rfl
        have g5 : (posA m L hm).row = m - 1 := by simp only [posA, Pos.row]; omega
        have g6 : (posA m L hm).column = 1 := rfl
        rw [g1, g2, g3, g4, g5, g6, rectLabel_one (m - 1) (by omega), rectLabel_one (r.val + 1) (by omega)]
        have g7 : m - (m - 1) + 1 = 2 := by omega
        rw [g7]
        simp only [hA, hA.symm, hD, hD.symm, hAD, hAD.symm, if_true, if_false]
        norm_num
        left
        exact div_eq_mul_inv _ _
      · intro q _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [hu, if_neg hq.1, if_neg hq.2.1, if_neg hq.2.2]; simp
    · have h2 : Finset.Ico 1 (m - (r.val + 1)) = ∅ := by
        rw [Finset.Ico_eq_empty_iff]; omega
      rw [h2, Finset.prod_empty, mul_one, Finset.prod_eq_single (some (r, c.succ) : Pos m (L + 1))]
      · simp only [unaryCol, if_neg h1, add_zero, Pi.single_eq_same, zpow_one]
        rfl
      · intro q _ hq
        simp only [unaryCol, if_neg h1, add_zero, Pi.single_eq_of_ne hq, zpow_zero]
      · simp

end classical2


end OMA.S_arxiv_2610_31655_c2

open OMA.S_arxiv_2610_31655_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655_c2.main := by
  intro k _ v m L hm F F' _ _ _ _ X hX Z hZ
  have hid : StrictMono (id : ℕ → ℕ) := strictMono_id
  have hb := shift_bij m L
  refine ⟨fun p hp q => compat_of_form srcLabel_mono p q hp.1 hp.2.1 hp.2.2,
    fun p hp q => compat_of_form hid p q hp.1 hp.2.1 hp.2.2.1, hb, fun z hz p => classical_link L hm z hz p, ?_⟩
  obtain ⟨Ψ, hΨ⟩ := extend_frame hX hZ (unaryLin m L hm) (unary_injective m L hm) (unary_comm m L hm)
  have h := quasi_of_inv (v := v) (mutI := srcMut) (mutJ := tgtMut) (σ := shift)
    (fun i hi => hb.mapsTo hi) (fun j hj => by
      obtain ⟨i, hi, h⟩ := hb.surjOn hj; exact ⟨i, hi, h⟩) (fun i i' hi hi' h => hb.injOn hi hi' h)
    (X := X) hZ (unaryLin m L hm) Ψ hΨ
    (fun a i hi => unary_apply_shift m L hm a i hi.1) (fun i hi => unary_exch m L hm i hi)
    (unary_comm m L hm) (fun j hj a => rect_compat hid j hj.1 hj.2.1 hj.2.2.1 a) (rect_skew hid)
  exact ⟨Ψ, hΨ, h.1, h.2⟩
