import OMAStatements.S_arxiv_1910_11723_c2

namespace OMA.S_arxiv_1910_11723_c2
open MvPolynomial Finset

/-- Commutator shorthand on `Op m`. -/
private noncomputable def opComm {m : ℕ} (P Q : Op m) : Op m := P * Q - Q * P

private lemma op_ext {m : ℕ} {P Q : Op m} (h : ∀ f : Poly m, P f = Q f) : P = Q :=
  LinearMap.ext h

private lemma op_mul_neg {m : ℕ} (P Q : Op m) : P * (-Q) = -(P * Q) :=
  op_ext fun f => by change P (-Q f) = -(P (Q f)); exact map_neg P _

private lemma op_neg_mul {m : ℕ} (P Q : Op m) : (-P) * Q = -(P * Q) :=
  op_ext fun _ => rfl

private lemma mulOp_apply {m : ℕ} (p f : Poly m) : mulOp p f = p * f := rfl

private lemma mulOp_zero {m : ℕ} : mulOp (0 : Poly m) = (0 : Op m) :=
  op_ext fun f => by change 0 * f = 0; ring

private lemma mulOp_one {m : ℕ} : mulOp (1 : Poly m) = (1 : Op m) :=
  op_ext fun f => by change 1 * f = f; ring

private lemma mulOp_sub {m : ℕ} (p q : Poly m) :
    mulOp (p - q) = mulOp p - mulOp q :=
  op_ext fun f => by change (p - q) * f = p * f - q * f; ring

private lemma mulOp_comm {m : ℕ} (p q : Poly m) :
    opComm (mulOp p) (mulOp q) = 0 :=
  op_ext fun f => by change p * (q * f) - q * (p * f) = 0; ring

private lemma pdOp_mulOp_comm {m : ℕ} (a : Fin m) (p : Poly m) :
    opComm (pdOp a) (mulOp p) = mulOp (pderiv a p) :=
  op_ext fun f => by
    change pderiv a (p * f) - p * pderiv a f = pderiv a p * f
    rw [Derivation.leibniz]; ring

private lemma pdOp_comm {m : ℕ} (a b : Fin m) :
    opComm (pdOp a) (pdOp b) = 0 :=
  op_ext fun f => by
    change pderiv a (pderiv b f) - pderiv b (pderiv a f) = 0
    have h : pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        have h1 : pderiv b (p * X i) = p * (if i = b then 1 else 0) + X i * pderiv b p := by
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]; ring
        have h2 : pderiv a (p * X i) = p * (if i = a then 1 else 0) + X i * pderiv a p := by
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]; ring
        rw [h1, h2, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
          Derivation.leibniz, Derivation.leibniz, pderiv_X, pderiv_X,
          Pi.single_apply, Pi.single_apply, hp]
        by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hab : a = b <;> simp [ha, hb, hab, eq_comm] <;> try ring
    rw [h, sub_self]

private lemma pderiv_uSum {m : ℕ} (a : Fin m) (B : Finset (Fin m)) :
    pderiv a (uSum B) = if a ∈ B then 1 else 0 := by
  unfold uSum; rw [map_sum]
  simp [pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

private lemma opComm_neg_left {m : ℕ} (P Q : Op m) :
    opComm (-P) Q = -opComm P Q := by
  simp only [opComm, op_neg_mul, op_mul_neg]; abel

private lemma opComm_neg_right {m : ℕ} (P Q : Op m) :
    opComm P (-Q) = -opComm P Q := by
  simp only [opComm, op_neg_mul, op_mul_neg]; abel

private lemma opComm_swap {m : ℕ} (P Q : Op m) : opComm P Q = -opComm Q P := by
  simp only [opComm]; abel

private lemma opComm_sub_left {m : ℕ} (P₁ P₂ Q : Op m) :
    opComm (P₁ - P₂) Q = opComm P₁ Q - opComm P₂ Q := by
  simp only [opComm, sub_mul, mul_sub]; abel

private lemma opComm_sub_right {m : ℕ} (P Q₁ Q₂ : Op m) :
    opComm P (Q₁ - Q₂) = opComm P Q₁ - opComm P Q₂ := by
  simp only [opComm, sub_mul, mul_sub]; abel

private lemma opComm_Eop_pdOp {m : ℕ} (k : ℝ) (a : Fin m) :
    opComm (Eop k) (pdOp a) = -pdOp a := by
  refine op_ext fun f => ?_
  have hE : ∀ g : Poly m, Eop k g = (∑ i : Fin m, X i * pderiv i g) - k • g := fun g => by
    simp [Eop, LinearMap.sub_apply, LinearMap.sum_apply, mulOp, pdOp]
  change Eop k (pderiv a f) - pderiv a (Eop k f) = -pderiv a f
  rw [hE, hE, map_sub, map_sum, show pderiv a (k • f) = k • pderiv a f from
    (pderiv (R := ℝ) a).map_smul k f]
  have hterm : ∀ i : Fin m, pderiv a (X i * pderiv i f) =
      (if i = a then 1 else 0) * pderiv i f + X i * pderiv i (pderiv a f) := fun i => by
    have hpd : pderiv a (pderiv i f) = pderiv i (pderiv a f) :=
      sub_eq_zero.mp (congrArg (fun P : Op m => P f) (pdOp_comm a i))
    rw [Derivation.leibniz, pderiv_X, Pi.single_apply, hpd]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, if_true]
  abel

private lemma opComm_Eop_mulOp_X {m : ℕ} (k : ℝ) (b : Fin m) :
    opComm (Eop k) (mulOp (X b)) = mulOp (X b) := by
  refine op_ext fun f => ?_
  have hE : ∀ g : Poly m, Eop k g = (∑ i : Fin m, X i * pderiv i g) - k • g := fun g => by
    simp [Eop, LinearMap.sub_apply, LinearMap.sum_apply, mulOp, pdOp]
  change Eop k (X b * f) - X b * Eop k f = X b * f
  rw [hE, hE]
  have hterm : ∀ i : Fin m, X i * pderiv i (X b * f) =
      (if i = b then X b * f else 0) + X b * (X i * pderiv i f) := fun i => by
    rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
    by_cases h : b = i
    · subst h; simp; ring
    · have h' : i ≠ b := Ne.symm h
      simp [h, h']; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true,
    mul_sub, Finset.mul_sum, smul_eq_C_mul]
  ring

private lemma opComm_Eop_uE {m : ℕ} (k : ℝ) (b : Fin m) :
    opComm (Eop k) (mulOp (X b) * Eop k) = mulOp (X b) * Eop k := by
  have h1 := opComm_Eop_mulOp_X k b
  have hexp : opComm (Eop k) (mulOp (X b) * Eop k) = opComm (Eop k) (mulOp (X b)) * Eop k := by
    simp only [opComm, sub_mul, mul_assoc]
  rw [hexp, h1]

private lemma opComm_Eop_uD {m : ℕ} (k : ℝ) (a b : Fin m) :
    opComm (Eop k) (mulOp (X b) * pdOp a) = 0 := by
  have h1 := opComm_Eop_mulOp_X k b
  have h2 := opComm_Eop_pdOp k a
  have hexp : opComm (Eop k) (mulOp (X b) * pdOp a) =
      opComm (Eop k) (mulOp (X b)) * pdOp a + mulOp (X b) * opComm (Eop k) (pdOp a) := by
    simp only [opComm, sub_mul, mul_sub, mul_assoc]; abel
  rw [hexp, h1, h2, op_mul_neg, add_neg_cancel]

private lemma opComm_uE_pdOp {m : ℕ} (k : ℝ) (b a : Fin m) :
    opComm (mulOp (X b) * Eop k) (pdOp a) =
      -(mulOp (X b) * pdOp a) - if a = b then Eop k else 0 := by
  have h1 := opComm_Eop_pdOp k a
  have h2 := pdOp_mulOp_comm a (X b)
  rw [pderiv_X, Pi.single_apply] at h2
  have hexp : opComm (mulOp (X b) * Eop k) (pdOp a) =
      mulOp (X b) * opComm (Eop k) (pdOp a) - opComm (pdOp a) (mulOp (X b)) * Eop k := by
    simp only [opComm, sub_mul, mul_sub, mul_assoc]; abel
  rw [hexp, h1, h2, op_mul_neg]
  by_cases hab : a = b
  · subst hab; simp [mulOp_one]
  · simp [hab, Ne.symm hab, mulOp_zero]

private lemma opComm_uE_uE {m : ℕ} (k : ℝ) (a b : Fin m) :
    opComm (mulOp (X a) * Eop k) (mulOp (X b) * Eop k) = 0 := by
  have hEa : Eop k * mulOp (X a) = mulOp (X a) * Eop k + mulOp (X a) :=
    eq_add_of_sub_eq' (opComm_Eop_mulOp_X k a)
  have hEb : Eop k * mulOp (X b) = mulOp (X b) * Eop k + mulOp (X b) :=
    eq_add_of_sub_eq' (opComm_Eop_mulOp_X k b)
  have hab : mulOp (X a) * mulOp (X b) = mulOp (X b) * mulOp (X a) :=
    sub_eq_zero.mp (mulOp_comm (X a) (X b))
  have hl : (mulOp (X a) * Eop k) * (mulOp (X b) * Eop k) =
      mulOp (X a) * mulOp (X b) * (Eop k * Eop k + Eop k) := by
    calc (mulOp (X a) * Eop k) * (mulOp (X b) * Eop k)
        = mulOp (X a) * (Eop k * mulOp (X b)) * Eop k := by simp only [mul_assoc]
      _ = mulOp (X a) * (mulOp (X b) * Eop k + mulOp (X b)) * Eop k := by rw [hEb]
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]
  have hr : (mulOp (X b) * Eop k) * (mulOp (X a) * Eop k) =
      mulOp (X b) * mulOp (X a) * (Eop k * Eop k + Eop k) := by
    calc (mulOp (X b) * Eop k) * (mulOp (X a) * Eop k)
        = mulOp (X b) * (Eop k * mulOp (X a)) * Eop k := by simp only [mul_assoc]
      _ = mulOp (X b) * (mulOp (X a) * Eop k + mulOp (X a)) * Eop k := by rw [hEa]
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]
  change _ - _ = 0
  rw [hl, hr, hab, sub_self]

private lemma opComm_uD_uD {m : ℕ} (a b c d : Fin m) :
    opComm (mulOp (X b) * pdOp a) (mulOp (X d) * pdOp c) =
      (if a = d then mulOp (X b) * pdOp c else 0) -
      (if c = b then mulOp (X d) * pdOp a else 0) := by
  have h1 := pdOp_mulOp_comm a (X d)
  have h2 := pdOp_mulOp_comm c (X b)
  have h3 := pdOp_comm a c
  have h4 := mulOp_comm (X b) (X d)
  rw [pderiv_X, Pi.single_apply] at h1 h2
  have hexp : opComm (mulOp (X b) * pdOp a) (mulOp (X d) * pdOp c) =
      mulOp (X b) * opComm (pdOp a) (mulOp (X d)) * pdOp c -
      mulOp (X d) * opComm (pdOp c) (mulOp (X b)) * pdOp a +
      opComm (mulOp (X b)) (mulOp (X d)) * (pdOp a * pdOp c) +
      mulOp (X d) * mulOp (X b) * opComm (pdOp a) (pdOp c) := by
    simp only [opComm, sub_mul, mul_sub, mul_assoc]; abel
  rw [hexp, h1, h2, h3, h4]
  simp only [mul_zero, zero_mul, add_zero]
  by_cases had : a = d <;> by_cases hcb : c = b <;>
    simp [had, hcb, Ne.symm, mulOp_one, mulOp_zero]

private lemma opComm_uD_pdOp {m : ℕ} (a b c : Fin m) :
    opComm (mulOp (X b) * pdOp a) (pdOp c) = -(if c = b then pdOp a else 0) := by
  have h1 := pdOp_mulOp_comm c (X b)
  have h2 := pdOp_comm a c
  rw [pderiv_X, Pi.single_apply] at h1
  have hexp : opComm (mulOp (X b) * pdOp a) (pdOp c) =
      mulOp (X b) * opComm (pdOp a) (pdOp c) - opComm (pdOp c) (mulOp (X b)) * pdOp a := by
    simp only [opComm, sub_mul, mul_sub, mul_assoc]; abel
  rw [hexp, h1, h2, mul_zero, zero_sub]
  by_cases hcb : c = b <;> simp [hcb, Ne.symm, mulOp_one, mulOp_zero]

private lemma opComm_uD_uE {m : ℕ} (k : ℝ) (a b c : Fin m) :
    opComm (mulOp (X b) * pdOp a) (mulOp (X c) * Eop k) =
      if a = c then mulOp (X b) * Eop k else 0 := by
  have h1 := pdOp_mulOp_comm a (X c)
  rw [pderiv_X, Pi.single_apply] at h1
  have hpc : pdOp a * mulOp (X c) = mulOp (X c) * pdOp a + mulOp (if c = a then 1 else 0) :=
    eq_add_of_sub_eq' h1
  have hpaE : pdOp a * Eop k = Eop k * pdOp a + pdOp a := by
    have h : Eop k * pdOp a - pdOp a * Eop k = -pdOp a := opComm_Eop_pdOp k a
    rw [sub_eq_iff_eq_add] at h
    calc pdOp a * Eop k = (-pdOp a + pdOp a * Eop k) + pdOp a := by abel
      _ = Eop k * pdOp a + pdOp a := by rw [← h]
  have hEb : Eop k * mulOp (X b) = mulOp (X b) * Eop k + mulOp (X b) :=
    eq_add_of_sub_eq' (opComm_Eop_mulOp_X k b)
  have hbc : mulOp (X b) * mulOp (X c) = mulOp (X c) * mulOp (X b) :=
    sub_eq_zero.mp (mulOp_comm (X b) (X c))
  have hl : (mulOp (X b) * pdOp a) * (mulOp (X c) * Eop k) =
      mulOp (X c) * mulOp (X b) * Eop k * pdOp a +
      mulOp (X c) * mulOp (X b) * pdOp a +
      mulOp (X b) * mulOp (if c = a then 1 else 0) * Eop k := by
    calc (mulOp (X b) * pdOp a) * (mulOp (X c) * Eop k)
        = mulOp (X b) * (pdOp a * mulOp (X c)) * Eop k := by simp only [mul_assoc]
      _ = mulOp (X b) * (mulOp (X c) * pdOp a + mulOp (if c = a then 1 else 0)) * Eop k := by
            rw [hpc]
      _ = (mulOp (X b) * mulOp (X c)) * (pdOp a * Eop k) +
          mulOp (X b) * mulOp (if c = a then 1 else 0) * Eop k := by
            simp only [mul_add, add_mul, mul_assoc]
      _ = (mulOp (X c) * mulOp (X b)) * (Eop k * pdOp a + pdOp a) +
          mulOp (X b) * mulOp (if c = a then 1 else 0) * Eop k := by rw [hbc, hpaE]
      _ = _ := by simp only [mul_add, mul_assoc]
  have hr : (mulOp (X c) * Eop k) * (mulOp (X b) * pdOp a) =
      mulOp (X c) * mulOp (X b) * Eop k * pdOp a +
      mulOp (X c) * mulOp (X b) * pdOp a := by
    calc (mulOp (X c) * Eop k) * (mulOp (X b) * pdOp a)
        = mulOp (X c) * (Eop k * mulOp (X b)) * pdOp a := by simp only [mul_assoc]
      _ = mulOp (X c) * (mulOp (X b) * Eop k + mulOp (X b)) * pdOp a := by rw [hEb]
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]
  change _ - _ = _
  rw [hl, hr, add_sub_cancel_left]
  by_cases hac : a = c <;> simp [hac, Ne.symm, mulOp_one, mulOp_zero]

/-- Unshifted generator `T0` with `sigmaMap m k M = ∑ a, ∑ b, M a b • T0 k a b` for `M.trace = 0`. -/
private noncomputable def T0 {m : ℕ} (k : ℝ) (a b : Fin (m + 1)) : Op m :=
  if ha : a.val < m then
    if hb : b.val < m then -(mulOp (X ⟨b.val, hb⟩) * pdOp ⟨a.val, ha⟩)
    else -pdOp ⟨a.val, ha⟩
  else
    if hb : b.val < m then mulOp (X ⟨b.val, hb⟩) * Eop k
    else Eop k

private lemma opComm_T0 {m : ℕ} (k : ℝ) (a b c d : Fin (m + 1)) :
    opComm (T0 k a b) (T0 k c d) =
      (if b = c then T0 k a d else 0) - (if d = a then T0 k c b else 0) := by
  have heq : ∀ x y : Fin (m + 1), ¬x.val < m → ¬y.val < m → x = y := fun _ _ hx hy =>
    Fin.ext (by omega)
  unfold T0
  by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
    by_cases hc : c.val < m <;> by_cases hd : d.val < m
  · have hbc_iff : b = c ↔ (⟨c.val, hc⟩ : Fin m) = ⟨b.val, hb⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    have hda_iff : d = a ↔ (⟨a.val, ha⟩ : Fin m) = ⟨d.val, hd⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    simp only [ha, hb, hc, hd, ↓reduceDIte, opComm_neg_left, opComm_neg_right, neg_neg,
      opComm_uD_uD]
    by_cases hbc : b = c <;> by_cases hda : d = a
    · simp only [hbc, hda, hbc_iff.mp hbc, hda_iff.mp hda, ↓reduceIte]; abel
    · simp only [hbc, hda, hbc_iff.mp hbc, mt hda_iff.mpr hda, ↓reduceIte]; abel
    · simp only [hbc, hda, mt hbc_iff.mpr hbc, hda_iff.mp hda, ↓reduceIte]; abel
    · simp [hbc, hda, mt hbc_iff.mpr hbc, mt hda_iff.mpr hda]
  · have hbc_iff : b = c ↔ (⟨c.val, hc⟩ : Fin m) = ⟨b.val, hb⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    have hda : d ≠ a := fun h => hd (h ▸ ha)
    simp only [ha, hb, hc, hd, ↓reduceDIte, hda, ↓reduceIte, sub_zero,
      opComm_neg_left, opComm_neg_right, neg_neg, opComm_uD_pdOp]
    by_cases hbc : b = c
    · simp [hbc, hbc_iff.mp hbc]
    · simp [hbc, mt hbc_iff.mpr hbc]
  · have hda_iff : d = a ↔ (⟨a.val, ha⟩ : Fin m) = ⟨d.val, hd⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    have hbc : b ≠ c := fun h => hc (h ▸ hb)
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, ↓reduceIte, zero_sub,
      opComm_neg_left, opComm_uD_uE]
    by_cases hda : d = a
    · simp [hda, hda_iff.mp hda]
    · simp [hda, mt hda_iff.mpr hda]
  · have hbc : b ≠ c := fun h => hc (h ▸ hb)
    have hda : d ≠ a := fun h => hd (h ▸ ha)
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, hda, ↓reduceIte, sub_self, opComm_neg_left]
    rw [opComm_swap, opComm_Eop_uD, neg_zero, neg_zero]
  · have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
    have hda_iff : d = a ↔ (⟨a.val, ha⟩ : Fin m) = ⟨d.val, hd⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, ↓reduceIte, zero_sub,
      opComm_neg_left, opComm_neg_right, neg_neg]
    rw [opComm_swap, opComm_uD_pdOp, neg_neg]
    by_cases hda : d = a
    · simp [hda, hda_iff.mp hda]
    · simp [hda, mt hda_iff.mpr hda]
  · have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
    have hda : d ≠ a := fun h => hd (h ▸ ha)
    simp [ha, hb, hc, hd, hbc, hda, opComm_neg_left, opComm_neg_right, pdOp_comm]
  · have hbc : b = c := heq b c hb hc
    have hda_iff : d = a ↔ (⟨a.val, ha⟩ : Fin m) = ⟨d.val, hd⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, ↓reduceIte, opComm_neg_left]
    rw [opComm_swap, opComm_uE_pdOp, neg_neg]
    by_cases hda : d = a
    · simp [hda, hda_iff.mp hda]
    · simp [hda, mt hda_iff.mpr hda]
  · have hbc : b = c := heq b c hb hc
    have hda : d ≠ a := fun h => hd (h ▸ ha)
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, hda, ↓reduceIte, sub_zero, opComm_neg_left]
    rw [opComm_swap, opComm_Eop_pdOp, neg_neg]
  · have hda : d ≠ a := fun h => ha (h.symm ▸ hd)
    have hbc_iff : b = c ↔ (⟨c.val, hc⟩ : Fin m) = ⟨b.val, hb⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    simp only [ha, hb, hc, hd, ↓reduceDIte, hda, ↓reduceIte, sub_zero, opComm_neg_right]
    rw [opComm_swap, opComm_uD_uE, neg_neg]
    by_cases hbc : b = c
    · simp [hbc, hbc_iff.mp hbc]
    · simp [hbc, mt hbc_iff.mpr hbc]
  · have hda : d = a := heq d a hd ha
    have hbc_iff : b = c ↔ (⟨c.val, hc⟩ : Fin m) = ⟨b.val, hb⟩ :=
      ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
    simp only [ha, hb, hc, hd, ↓reduceDIte, hda, ↓reduceIte, opComm_neg_right, opComm_uE_pdOp]
    by_cases hbc : b = c
    · simp [hbc, hbc_iff.mp hbc]
    · simp [hbc, mt hbc_iff.mpr hbc]
  · have hbc : b ≠ c := fun h => hc (h ▸ hb)
    have hda : d ≠ a := fun h => ha (h.symm ▸ hd)
    simp [ha, hb, hc, hd, hbc, hda, opComm_uE_uE]
  · have hbc : b ≠ c := fun h => hc (h ▸ hb)
    have hda : d = a := heq d a hd ha
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, hda, ↓reduceIte, zero_sub]
    rw [opComm_swap, opComm_Eop_uE]
  · have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
    have hda : d ≠ a := fun h => ha (h.symm ▸ hd)
    simp [ha, hb, hc, hd, hbc, hda, opComm_neg_right, opComm_Eop_uD]
  · have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
    have hda : d = a := heq d a hd ha
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, hda, ↓reduceIte, zero_sub,
      opComm_neg_right, opComm_Eop_pdOp, neg_neg]
  · have hbc : b = c := heq b c hb hc
    have hda : d ≠ a := fun h => ha (h.symm ▸ hd)
    simp only [ha, hb, hc, hd, ↓reduceDIte, hbc, hda, ↓reduceIte, sub_zero, opComm_Eop_uE]
  · have hbc : b = c := heq b c hb hc
    have hda : d = a := heq d a hd ha
    simp [ha, hb, hc, hd, hbc, hda, opComm]

private lemma sigmaMap_eq_sum_T0 {m : ℕ} (k : ℝ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : M.trace = 0) :
    sigmaMap m k M = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), M a b • T0 k a b := by
  have htr : M (Fin.last m) (Fin.last m) = -∑ a : Fin m, M a.castSucc a.castSucc := by
    have : ∑ i : Fin (m + 1), M i i = 0 := hM
    rw [Fin.sum_univ_castSucc] at this
    exact eq_neg_of_add_eq_zero_right this
  unfold sigmaMap
  have hdiag : ∑ a : Fin (m + 1), M a a • T0 k a a =
      ∑ a : Fin m, M a.castSucc a.castSucc • Tdiag k a := by
    rw [Fin.sum_univ_castSucc, htr]
    have hlast : T0 k (Fin.last m) (Fin.last m) = Eop k := by simp [T0, Fin.last]
    have hcast : ∀ a : Fin m, T0 k a.castSucc a.castSucc = Tdiag k a + Eop k := fun a => by
      simp [T0, Tdiag, a.isLt]
    rw [hlast]
    simp_rw [hcast, smul_add]
    rw [Finset.sum_add_distrib, show (-∑ a : Fin m, M a.castSucc a.castSucc) • Eop k =
        -(∑ a : Fin m, M a.castSucc a.castSucc • Eop k) from
      op_ext fun f => by simp [neg_smul, Finset.sum_smul]]
    abel
  have hsplit : ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), M a b • T0 k a b =
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if a ≠ b then M a b • Tgen k a b else 0) +
      ∑ a : Fin (m + 1), M a a • T0 k a a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hoff : ∀ b : Fin (m + 1), a ≠ b → T0 k a b = Tgen k a b := fun b hab => by
      unfold T0 Tgen
      by_cases ha : a.val < m <;> by_cases hb : b.val < m
      · have : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp [ha, hb, this]
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (Fin.ext (by omega)) hab
    calc ∑ b : Fin (m + 1), M a b • T0 k a b
        = ∑ b : Fin (m + 1), ((if a ≠ b then M a b • Tgen k a b else 0) +
            (if b = a then M a b • T0 k a b else 0)) :=
          Finset.sum_congr rfl fun b _ => by
            by_cases h : a = b
            · simp [h]
            · simp [h, Ne.symm h, hoff b h]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hsplit, hdiag]

private lemma dpOp_comm {m : ℕ} (a b : ℕ) : opComm (dpOp (m := m) a) (dpOp b) = 0 := by
  unfold dpOp; split_ifs with ha hb
  · exact pdOp_comm ⟨a, ha⟩ ⟨b, hb⟩
  · simp [opComm]
  · simp [opComm]
  · simp [opComm]

private lemma dpOp_mulOp_uSum_comm {m : ℕ} (a : ℕ) (B : Finset (Fin m)) :
    opComm (dpOp (m := m) a) (mulOp (uSum B)) =
      if h : a < m then (if ⟨a, h⟩ ∈ B then (1 : Op m) else 0) else 0 := by
  unfold dpOp
  by_cases ha : a < m
  · simp only [ha, ↓reduceDIte, pdOp_mulOp_comm, pderiv_uSum]
    by_cases hm : (⟨a, ha⟩ : Fin m) ∈ B <;> simp [hm, mulOp_one, mulOp_zero]
  · simp [ha, opComm]

private lemma Eop_dpOp_comm {m : ℕ} (k : ℝ) (a : ℕ) :
    opComm (Eop (m := m) k) (dpOp a) = -dpOp a := by
  unfold dpOp; split_ifs with ha
  · exact opComm_Eop_pdOp k ⟨a, ha⟩
  · simp [opComm]

private lemma dpOp_mem_algD {m : ℕ} (k : ℝ) (a : ℕ) : dpOp (m := m) a ∈ algD m k := by
  unfold dpOp; split_ifs with ha
  · have hmem : Tgen k (⟨a, by omega⟩ : Fin (m + 1)) (Fin.last m) ∈ algD m k :=
      Algebra.subset_adjoin (Or.inl ⟨_, _, fun h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega, rfl⟩)
    have heq : Tgen k (⟨a, by omega⟩ : Fin (m + 1)) (Fin.last m) = -pdOp ⟨a, ha⟩ := by
      simp [Tgen, ha, Fin.last]
    rw [heq] at hmem
    simpa using (algD m k).neg_mem hmem
  · exact (algD m k).zero_mem

private lemma Eop_mem_algD {m : ℕ} (k : ℝ) : Eop (m := m) k ∈ algD m k := by
  have hsum_eq : ∑ a : Fin m, Tdiag k a = -(((m + 1 : ℕ) : ℝ) • Eop k) - k • (1 : Op m) := by
    have h1 : ∑ a : Fin m, Tdiag k a =
        -(∑ a : Fin m, mulOp (X a) * pdOp a) - (m : ℝ) • Eop k := by
      simp [Tdiag, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Nat.cast_smul_eq_nsmul]
    have hE : ∑ a : Fin m, mulOp (X a) * pdOp a = Eop k + k • (1 : Op m) := by
      unfold Eop; abel
    rw [h1, hE]; push_cast; rw [add_smul, one_smul]; abel
  have hmem_sum : ∑ a : Fin m, Tdiag k a ∈ algD m k :=
    (algD m k).sum_mem fun a _ => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hE_eq : Eop (m := m) k =
      (-((m + 1 : ℕ) : ℝ)⁻¹) • ((∑ a : Fin m, Tdiag k a) + k • (1 : Op m)) := by
    rw [hsum_eq, sub_add_cancel, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hpos, one_smul]
  rw [hE_eq]
  exact (algD m k).smul_mem ((algD m k).add_mem hmem_sum
    ((algD m k).smul_mem (algD m k).one_mem k)) _

private lemma uSum_Eop_mem_algD {m : ℕ} (k : ℝ) (B : Finset (Fin m)) :
    mulOp (uSum B) * Eop k ∈ algD m k := by
  have hEq : mulOp (uSum B) * Eop k = ∑ b ∈ B, Tgen k (Fin.last m) b.castSucc := by
    have h1 : mulOp (uSum B) = ∑ b ∈ B, mulOp (X b) :=
      op_ext fun f => by simp [mulOp_apply, uSum, Finset.sum_mul]
    rw [h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by simp [Tgen, Fin.last, b.isLt]
  rw [hEq]
  exact (algD m k).sum_mem fun b _ => Algebra.subset_adjoin (Or.inl ⟨_, _, fun h => by
    have := congrArg Fin.val h; simp [Fin.last] at this; exact b.isLt.ne' this, rfl⟩)

private lemma uSum_pderiv_mem_algD {m : ℕ} (k : ℝ) (B : Finset (Fin m)) (a : Fin m) :
    mulOp (uSum B) * pdOp a ∈ algD m k := by
  have h1 : mulOp (uSum B) = ∑ b ∈ B, mulOp (X b) :=
    op_ext fun f => by simp [mulOp_apply, uSum, Finset.sum_mul]
  rw [h1, Finset.sum_mul]
  refine (algD m k).sum_mem fun b _ => ?_
  by_cases hba : b = a
  · subst hba
    have hT : Tdiag k b ∈ algD m k := Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
    have hE := Eop_mem_algD (m := m) k
    have heq : mulOp (X b) * pdOp b = -(Tdiag k b + Eop k) := by unfold Tdiag; abel
    rw [heq]; exact (algD m k).neg_mem ((algD m k).add_mem hT hE)
  · have hT : Tgen k a.castSucc b.castSucc ∈ algD m k :=
      Algebra.subset_adjoin (Or.inl ⟨_, _, fun h => hba (Fin.ext (congrArg Fin.val h).symm), rfl⟩)
    have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
    have heq : mulOp (X b) * pdOp a = -Tgen k a.castSucc b.castSucc := by
      simp [Tgen, a.isLt, b.isLt, hne]
    rw [heq]; exact (algD m k).neg_mem hT

private lemma uSum_dpOp_mem_algD {m : ℕ} (k : ℝ) (B : Finset (Fin m)) (a : ℕ) :
    mulOp (uSum B) * dpOp a ∈ algD m k := by
  unfold dpOp; split_ifs with ha
  · exact uSum_pderiv_mem_algD k B ⟨a, ha⟩
  · simp [(algD m k).zero_mem]

end OMA.S_arxiv_1910_11723_c2

open OMA.S_arxiv_1910_11723_c2 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723_c2.main := by
  intro n hn k ν
  dsimp only
  set m := n - 2
  have hlie : ∀ A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, A.trace = 0 → B.trace = 0 →
      sigmaMap m k (A * B - B * A) =
        sigmaMap m k A * sigmaMap m k B - sigmaMap m k B * sigmaMap m k A := by
    intro A B hA hB
    have htrAB : (A * B - B * A).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [sigmaMap_eq_sum_T0 k (A * B - B * A) htrAB,
        sigmaMap_eq_sum_T0 k A hA, sigmaMap_eq_sum_T0 k B hB]
    have hswap :
        (∑ c : Fin (m + 1), ∑ d, ∑ a, ∑ b, (B c d * A a b) • (T0 k c d * T0 k a b)) =
        ∑ a, ∑ b, ∑ c, ∑ d, (A a b * B c d) • (T0 k c d * T0 k a b) := by
      calc _ = ∑ c, ∑ a, ∑ d, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ d, ∑ b, _ := Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ b, ∑ d, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have hprod :
        (∑ a : Fin (m + 1), ∑ b, A a b • T0 k a b) * (∑ c, ∑ d, B c d • T0 k c d) -
        (∑ c, ∑ d, B c d • T0 k c d) * (∑ a, ∑ b, A a b • T0 k a b) =
        ∑ a, ∑ b, ∑ c, ∑ d, (A a b * B c d) • opComm (T0 k a b) (T0 k c d) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [hswap]
      simp_rw [← Finset.sum_sub_distrib, opComm, smul_sub]
    rw [hprod]
    simp_rw [opComm_T0, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
    have hs1 : ∑ a : Fin (m + 1), ∑ b, ∑ c, ∑ d,
        (if b = c then (A a b * B c d) • T0 k a d else 0) =
        ∑ a, ∑ d, (A * B) a d • T0 k a d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ b, ∑ c, ∑ d, (if b = c then (A a b * B c d) • T0 k a d else 0)
          = ∑ b, ∑ d, (A a b * B b d) • T0 k a d :=
            Finset.sum_congr rfl fun b _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun d _ => by simp
        _ = ∑ d, ∑ b, (A a b * B b d) • T0 k a d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun d _ => by simp [Matrix.mul_apply, Finset.sum_smul]
    have hs2 : ∑ a : Fin (m + 1), ∑ b, ∑ c, ∑ d,
        (if d = a then (A a b * B c d) • T0 k c b else 0) =
        ∑ c, ∑ b, (B * A) c b • T0 k c b := by
      calc ∑ a : Fin (m + 1), ∑ b, ∑ c, ∑ d, (if d = a then (A a b * B c d) • T0 k c b else 0)
          = ∑ a, ∑ b, ∑ c, (A a b * B c a) • T0 k c b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ a, ∑ c, ∑ b, (A a b * B c a) • T0 k c b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, (A a b * B c a) • T0 k c b := Finset.sum_comm
        _ = ∑ c, ∑ b, ∑ a, (B c a * A a b) • T0 k c b :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
        _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
            simp [Matrix.mul_apply, Finset.sum_smul]
    rw [hs1, hs2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => op_ext fun f => by simp [Matrix.sub_apply, sub_smul]
  have hE := Eop_mem_algD (m := m) k
  have hpd : ∀ a : Fin m, pdOp a ∈ algD m k := fun a => by
    have := dpOp_mem_algD (m := m) k a.val; simpa [dpOp, a.isLt] using this
  have huE := uSum_Eop_mem_algD (m := m) k
  have hup := uSum_pderiv_mem_algD (m := m) k
  have h1 := (algD m k).one_mem
  have hC12 : C12 n k ν (by omega) (by omega) ∈ algD m k := by
    unfold C12
    have hdp0 : dpOp (m := m) 0 ∈ algD m k := dpOp_mem_algD k 0
    have hA : -Eop k - 1 ∈ algD m k := (algD m k).sub_mem ((algD m k).neg_mem hE) h1
    have hB : Eop k - dpOp (m := m) 0 ∈ algD m k := (algD m k).sub_mem hE hdp0
    exact (algD m k).add_mem ((algD m k).sub_mem ((algD m k).add_mem
      ((algD m k).neg_mem ((algD m k).mul_mem hA hB))
      ((algD m k).smul_mem ((algD m k).neg_mem hE) _))
      ((algD m k).smul_mem hB _)) ((algD m k).smul_mem h1 _)
  have hC1j : ∀ j : Fin n, 2 ≤ j.val → C1j n k ν j (by omega) ∈ algD m k := by
    intro j hj
    set B := prefSet m (j.val - 1)
    set u := mulOp (1 - uSum B)
    set d : Op m := dpOp (j.val - 2) - dpOp (j.val - 1)
    have hsub_u : u = 1 - mulOp (uSum B) := by rw [← mulOp_one, ← mulOp_sub]
    have hdu : opComm d u = -1 := by
      have h1' : opComm (dpOp (m := m) (j.val - 2)) (mulOp (uSum B)) = 1 := by
        rw [dpOp_mulOp_uSum_comm]; have hlt : j.val - 2 < m := by omega
        have hmem : (⟨j.val - 2, hlt⟩ : Fin m) ∈ B := by simp [B, prefSet]; omega
        simp [hlt, hmem]
      have h2' : opComm (dpOp (m := m) (j.val - 1)) (mulOp (uSum B)) = 0 := by
        rw [dpOp_mulOp_uSum_comm]; split_ifs with hlt hm
        · simp [B, prefSet] at hm
        · rfl
        · rfl
      rw [hsub_u, opComm_sub_right, show opComm d 1 = 0 by simp [opComm], zero_sub]
      dsimp only [d]; rw [opComm_sub_left, h1', h2', sub_zero]
    have hEd : (-1 - Eop k) * d = -(d * Eop k) := by
      have hE' : opComm (Eop k) d = -d := by
        dsimp only [d]; rw [opComm_sub_right, Eop_dpOp_comm, Eop_dpOp_comm]; abel
      have hEd' : Eop k * d = d * Eop k - d := by
        rw [opComm, sub_eq_iff_eq_add] at hE'
        calc Eop k * d = -d + d * Eop k := hE'
          _ = d * Eop k - d := by abel
      rw [sub_mul, op_neg_mul, one_mul, hEd']; abel
    let L1 : Op m := u * d
    let L2 : Op m := u * Eop k
    have hL1_mem : L1 ∈ algD m k := by
      have : L1 = (dpOp (j.val - 2) - mulOp (uSum B) * dpOp (j.val - 2)) -
          (dpOp (j.val - 1) - mulOp (uSum B) * dpOp (j.val - 1)) := by
        dsimp only [L1, d]; rw [hsub_u]; simp only [sub_mul, mul_sub, one_mul]
      rw [this]; exact (algD m k).sub_mem
        ((algD m k).sub_mem (dpOp_mem_algD k _) (uSum_dpOp_mem_algD k B _))
        ((algD m k).sub_mem (dpOp_mem_algD k _) (uSum_dpOp_mem_algD k B _))
    have hL2_mem : L2 ∈ algD m k := by
      have : L2 = Eop k - mulOp (uSum B) * Eop k := by
        dsimp only [L2]; rw [hsub_u]; simp only [sub_mul, one_mul]
      rw [this]; exact (algD m k).sub_mem hE (huE B)
    have heq : C1j n k ν j (by omega) =
        L1 * L2 - (2 * ν j - 1) • L2 - (2 * ν ⟨0, by omega⟩) • L1 +
        ((ν ⟨0, by omega⟩ + ν j) * (ν ⟨0, by omega⟩ + ν j - 1)) • (1 : Op m) := by
      unfold C1j
      change -(u * u * (-1 - Eop k) * d) + (2 * ν j) • (u * (-Eop k)) -
        (2 * ν ⟨0, by omega⟩) • L1 + _ = _
      have hud : u * d = d * u + 1 := by
        have h : d * u - u * d = -1 := hdu
        rw [sub_eq_iff_eq_add] at h
        calc u * d = (-1 + u * d) + 1 := by abel
          _ = d * u + 1 := by rw [← h]
      have hterm : -(u * u * (-1 - Eop k) * d) = L1 * L2 + L2 := by
        calc -(u * u * (-1 - Eop k) * d)
            = -(u * u * ((-1 - Eop k) * d)) := by simp only [mul_assoc]
          _ = u * (u * d) * Eop k := by rw [hEd]; simp only [op_mul_neg, neg_neg, mul_assoc]
          _ = u * (d * u + 1) * Eop k := by rw [hud]
          _ = L1 * L2 + L2 := by dsimp only [L1, L2]; simp only [mul_add, add_mul, mul_one, mul_assoc]
      rw [hterm, op_mul_neg, show u * Eop k = L2 from rfl, smul_neg, sub_eq_add_neg (2 * ν j) 1, add_smul, neg_one_smul]; abel
    rw [heq]
    exact (algD m k).add_mem ((algD m k).sub_mem ((algD m k).sub_mem
      ((algD m k).mul_mem hL1_mem hL2_mem) ((algD m k).smul_mem hL2_mem _))
      ((algD m k).smul_mem hL1_mem _)) ((algD m k).smul_mem h1 _)
  have hC2j : ∀ j : Fin n, 2 ≤ j.val → C2j n k ν j (by omega) ∈ algD m k := by
    intro j hj
    set B := prefSet m (j.val - 1)
    set u := mulOp (uSum B)
    set d : Op m := dpOp (j.val - 2) - dpOp (j.val - 1)
    have hdu : opComm d u = 1 := by
      have h1' : opComm (dpOp (m := m) (j.val - 2)) u = 1 := by
        rw [dpOp_mulOp_uSum_comm]; have hlt : j.val - 2 < m := by omega
        have hmem : (⟨j.val - 2, hlt⟩ : Fin m) ∈ B := by simp [B, prefSet]; omega
        simp [hlt, hmem]
      have h2' : opComm (dpOp (m := m) (j.val - 1)) u = 0 := by
        rw [dpOp_mulOp_uSum_comm]; split_ifs with hlt hm
        · simp [B, prefSet] at hm
        · rfl
        · rfl
      dsimp only [d]; rw [opComm_sub_left, h1', h2', sub_zero]
    have hEd : (1 - dpOp (m := m) 0 + Eop k) * d = d * (Eop k - dpOp 0) := by
      have hE' : opComm (Eop k) d = -d := by
        dsimp only [d]; rw [opComm_sub_right, Eop_dpOp_comm, Eop_dpOp_comm]; abel
      have hEd' : Eop k * d = d * Eop k - d := by
        rw [opComm, sub_eq_iff_eq_add] at hE'
        calc Eop k * d = -d + d * Eop k := hE'
          _ = d * Eop k - d := by abel
      have hd0c : opComm (dpOp (m := m) 0) d = 0 := by
        dsimp only [d]; rw [opComm_sub_right, dpOp_comm, dpOp_comm, sub_self]
      have hd0 : dpOp (m := m) 0 * d = d * dpOp 0 := sub_eq_zero.mp hd0c
      simp only [add_mul, sub_mul, mul_sub, one_mul, hd0, hEd']; abel
    let L3 : Op m := u * d
    let L4 : Op m := u * (Eop k - dpOp 0)
    have hL3_mem : L3 ∈ algD m k := by
      have : L3 = mulOp (uSum B) * dpOp (j.val - 2) - mulOp (uSum B) * dpOp (j.val - 1) := by
        dsimp only [L3, u, d]; simp only [mul_sub]
      rw [this]; exact (algD m k).sub_mem (uSum_dpOp_mem_algD k B _) (uSum_dpOp_mem_algD k B _)
    have hL4_mem : L4 ∈ algD m k := by
      have : L4 = mulOp (uSum B) * Eop k - mulOp (uSum B) * dpOp 0 := by
        dsimp only [L4, u]; simp only [mul_sub]
      rw [this]; exact (algD m k).sub_mem (huE B) (uSum_dpOp_mem_algD k B 0)
    have heq : C2j n k ν j (by omega) =
        -(L3 * L4) - (2 * ν j - 1) • L4 + (2 * ν ⟨1, by omega⟩) • L3 +
        ((ν ⟨1, by omega⟩ + ν j) * (ν ⟨1, by omega⟩ + ν j - 1)) • (1 : Op m) := by
      unfold C2j
      change -(u * u * (1 - dpOp 0 + Eop k) * d) + (2 * ν j) • (u * (dpOp 0 - Eop k)) +
        (2 * ν ⟨1, by omega⟩) • L3 + _ = _
      have hud : u * d = d * u - 1 := by
        have h : d * u - u * d = 1 := hdu
        rw [sub_eq_iff_eq_add] at h
        calc u * d = (1 + u * d) - 1 := by abel
          _ = d * u - 1 := by rw [← h]
      have hterm : -(u * u * (1 - dpOp 0 + Eop k) * d) = -(L3 * L4) + L4 := by
        calc -(u * u * (1 - dpOp 0 + Eop k) * d)
            = -(u * u * ((1 - dpOp 0 + Eop k) * d)) := by simp only [mul_assoc]
          _ = -(u * (u * d) * (Eop k - dpOp 0)) := by rw [hEd]; simp only [mul_assoc]
          _ = -(u * (d * u - 1) * (Eop k - dpOp 0)) := by rw [hud]
          _ = -(L3 * L4) + L4 := by
                dsimp only [L3, L4]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]; abel
      have hnegL4 : u * (dpOp 0 - Eop k) = -L4 := by
        dsimp only [L4]; simp only [mul_sub]; abel
      rw [hterm, hnegL4, smul_neg, show (2 * ν j - 1) • L4 = (2 * ν j) • L4 - L4 by
        rw [sub_eq_add_neg, add_smul, neg_one_smul]; abel]; abel
    rw [heq]
    exact (algD m k).add_mem ((algD m k).add_mem ((algD m k).sub_mem
      ((algD m k).neg_mem ((algD m k).mul_mem hL3_mem hL4_mem)) ((algD m k).smul_mem hL4_mem _))
      ((algD m k).smul_mem hL3_mem _)) ((algD m k).smul_mem h1 _)
  have hCij : ∀ i j : Fin n, 2 ≤ j.val → j.val < i.val → Cij n k ν i j ∈ algD m k := by
    intro i j hj hji
    set B := rangeSet m (j.val - 1) (i.val - 1)
    set u := mulOp (uSum B)
    set di : Op m := dpOp (i.val - 2) - dpOp (i.val - 1)
    set dj : Op m := dpOp (j.val - 2) - dpOp (j.val - 1)
    have hdiu : opComm di u = 1 := by
      have h1' : opComm (dpOp (m := m) (i.val - 2)) u = 1 := by
        rw [dpOp_mulOp_uSum_comm]; have hlt : i.val - 2 < m := by omega
        have hmem : (⟨i.val - 2, hlt⟩ : Fin m) ∈ B := by simp [B, rangeSet]; omega
        simp [hlt, hmem]
      have h2' : opComm (dpOp (m := m) (i.val - 1)) u = 0 := by
        rw [dpOp_mulOp_uSum_comm]; split_ifs with hlt hm
        · simp [B, rangeSet] at hm
        · rfl
        · rfl
      dsimp only [di]; rw [opComm_sub_left, h1', h2', sub_zero]
    let L5 : Op m := u * di
    let L6 : Op m := u * dj
    have hL5_mem : L5 ∈ algD m k := by
      have : L5 = mulOp (uSum B) * dpOp (i.val - 2) - mulOp (uSum B) * dpOp (i.val - 1) := by
        dsimp only [L5, u, di]; simp only [mul_sub]
      rw [this]; exact (algD m k).sub_mem (uSum_dpOp_mem_algD k B _) (uSum_dpOp_mem_algD k B _)
    have hL6_mem : L6 ∈ algD m k := by
      have : L6 = mulOp (uSum B) * dpOp (j.val - 2) - mulOp (uSum B) * dpOp (j.val - 1) := by
        dsimp only [L6, u, dj]; simp only [mul_sub]
      rw [this]; exact (algD m k).sub_mem (uSum_dpOp_mem_algD k B _) (uSum_dpOp_mem_algD k B _)
    have heq : Cij n k ν i j =
        -(L5 * L6) - (2 * ν i - 1) • L6 + (2 * ν j) • L5 +
        ((ν i + ν j) * (ν i + ν j - 1)) • (1 : Op m) := by
      unfold Cij
      change -(u * u * di * dj) + (2 * ν j) • L5 - (2 * ν i) • L6 + _ = _
      have hud : u * di = di * u - 1 := by
        have h : di * u - u * di = 1 := hdiu
        rw [sub_eq_iff_eq_add] at h
        calc u * di = (1 + u * di) - 1 := by abel
          _ = di * u - 1 := by rw [← h]
      have hterm : -(u * u * di * dj) = -(L5 * L6) + L6 := by
        calc -(u * u * di * dj)
            = -(u * (u * di) * dj) := by simp only [mul_assoc]
          _ = -(u * (di * u - 1) * dj) := by rw [hud]
          _ = -(L5 * L6) + L6 := by
                dsimp only [L5, L6]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]; abel
      rw [hterm, show (2 * ν i - 1) • L6 = (2 * ν i) • L6 - L6 by
        rw [sub_eq_add_neg, add_smul, neg_one_smul]; abel]; abel
    rw [heq]
    exact (algD m k).add_mem ((algD m k).add_mem ((algD m k).sub_mem
      ((algD m k).neg_mem ((algD m k).mul_mem hL5_mem hL6_mem)) ((algD m k).smul_mem hL6_mem _))
      ((algD m k).smul_mem hL5_mem _)) ((algD m k).smul_mem h1 _)
  exact ⟨hlie, ⟨hE, hpd, huE, hup⟩, hC12, hC1j, hC2j, hCij⟩
