import OMAStatements.S_mo_172624_c2

open OMA.S_mo_172624_c2 TrivSqZeroExt
noncomputable section
variable {n : ℕ}

private lemma jet_eq (a b c d : Mat n ℂ) :
    jet a b = jet c d ↔ a = c ∧ b = d := by
  constructor
  · intro H
    exact ⟨congrArg (fun X : Mat n D => X.map TrivSqZeroExt.fst) H,
      congrArg (fun X : Mat n D => X.map TrivSqZeroExt.snd) H⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private lemma jet_mul (a b c d : Mat n ℂ) :
    jet a b * jet c d = jet (a*c) (a*d + b*c) := by
  ext i j
  · simp only [Matrix.mul_apply, fst_sum, fst_mul, jet]
    rfl
  · simp only [Matrix.mul_apply, snd_sum, snd_mul, jet,
      Matrix.add_apply, Finset.sum_add_distrib]
    rfl

private lemma jet_add (a b c d : Mat n ℂ) :
    jet a b + jet c d = jet (a+c) (b+d) := by rfl

private lemma fibre (x y : Rad n ℂ) :
    upper (radJet x y) = jet (upper x) (upper y) := by
  apply Matrix.ext
  intro i j
  change upper (radJet x y) i j = (⟨upper x i j, upper y i j⟩ : D)
  by_cases h : i < j <;> simp [upper, radJet, h] <;> rfl

private lemma frame (u : Rad n ℂ) :
    1 + (upper (radJet 0 u)).transpose = jet 1 (upper u).transpose := by
  apply Matrix.ext
  intro i j
  change (1 : Mat n D) i j + upper (radJet 0 u) j i =
    (⟨(1 : Mat n ℂ) i j, upper u j i⟩ : D)
  by_cases h : j < i
  · simp [upper, radJet, h, h.ne']
    exact zero_add (⟨0, u ⟨(j,i), h⟩⟩ : D)
  · simp [Matrix.one_apply, upper, radJet, h]
    split <;> rfl

private lemma tr_zero (x : Rad n ℂ) : (upper x).trace = 0 := by
  simp [Matrix.trace, upper]

private lemma jet_trace (a b : Mat n ℂ) (ha : a.trace = 0) (hb : b.trace = 0) :
    (jet a b).trace = 0 := by
  apply TrivSqZeroExt.ext
  · rw [Matrix.trace, fst_sum]
    exact ha
  · rw [Matrix.trace, snd_sum]
    exact hb

private lemma upper_add (a b : Rad n ℂ) : upper (a+b) = upper a + upper b := by
  ext i j
  simp [upper]
  split <;> simp

private lemma upper_smul (r : ℂ) (a : Rad n ℂ) :
    upper (r • a) = r • upper a := by
  ext i j
  simp [upper]

private def obstruction (x : Rad n ℂ) (f : Mat n ℂ) : Ambient n →ₗ[ℂ] Mat n ℂ where
  toFun p := velocity x p * f - f * velocity x p
  map_add' p q := by
    simp only [velocity, Prod.fst_add, Prod.snd_add, map_add, upper_add,
      Matrix.transpose_add, add_mul, mul_add, sub_mul, mul_sub]
    abel
  map_smul' r p := by
    simp only [velocity, Prod.smul_fst, Prod.smul_snd, map_smul, upper_smul,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      ← smul_add, RingHom.id_apply]

theorem OMA.solution : type_of% @OMA.S_mo_172624_c2.main := by
  intro n e h f x ht hs
  have base : upper x * f = f * upper x + h := by
    rw [sub_mul, mul_sub] at hs
    rw [← ht.2.2.2.2.2.2]
    exact sub_eq_iff_eq_add.mp hs |>.trans (by abel)
  refine ⟨obstruction x f, fun _ => rfl, ?_⟩
  ext p
  change (∃ v, chart (jet h 0) (jet f 0) (radJet 0 (coords n p.1))
    (radJet x p.2) (jet (upper x) v)) ↔ velocity x p * f - f * velocity x p = 0
  simp only [chart, frame]
  simp only [fibre, jet_mul, jet_add, jet_eq, mul_one, one_mul,
    mul_zero, zero_mul, add_zero, zero_add, base, true_and, sub_eq_zero]
  constructor
  · rintro ⟨v, hv, _, hc⟩
    have eq : velocity x p = v := by
      unfold velocity
      rw [← add_sub_cancel_left (upper x * (upper (coords n p.1)).transpose) v, hv]
      abel
    rwa [eq]
  · intro hc
    refine ⟨velocity x p, ?_, jet_trace _ _ (tr_zero x) ?_, hc⟩
    · unfold velocity
      rw [← add_assoc, add_comm (upper x * _), sub_add_cancel, add_comm]
    · unfold velocity
      rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm, tr_zero, sub_self, add_zero]
