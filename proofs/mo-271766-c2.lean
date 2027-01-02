import OMAStatements.S_mo_271766_c2

open OMA.S_mo_271766_c2 Polynomial

namespace ExactSVD

def p (x : ℝ) : ℝ := x^3 - 5*x^2 + 6*x - 1

def Good (F : Subfield ℝ) := ∀ x ∈ F, p x ≠ 0

lemma base : Good (algebraMap ℚ ℝ).fieldRange := by
  rintro _ ⟨q, rfl⟩ h
  simp [p] at h
  have hq : q^3 - 5*q^2 + 6*q - 1 = 0 := by exact_mod_cast h
  let f : ℤ[X] := X^3 + (-(5*X^2) + 6*X - 1)
  have hf : f.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have he : aeval q f = 0 := by
    norm_num [f, map_ofNat]
    linarith
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hf he
  simp at hz
  rw [← hz] at hq
  have hi : z^3 - 5*z^2 + 6*z - 1 = 0 := by exact_mod_cast hq
  have hm := congrArg (Int.castRingHom (ZMod 2)) hi
  simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, map_zero] at hm
  generalize Int.castRingHom (ZMod 2) z = w at hm
  revert hm
  exact (by decide : ∀ x : ZMod 2, x^3 - 5*x^2 + 6*x - 1 = 0 → False) w

variable {F : Subfield ℝ} {r : ℝ}

lemma splitZero (hr : r ∉ F) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F)
    (h : a + b*r = 0) : a = 0 ∧ b = 0 := by
  by_cases h0 : b = 0
  · simp_all
  have e : r = -a / b := (eq_div_iff h0).mpr (by linarith)
  exact (hr (e.symm ▸ F.div_mem (F.neg_mem ha) hb)).elim

def extend (F : Subfield ℝ) (r : ℝ) (hr : r ∉ F) (hd : r^2 ∈ F) : Subfield ℝ where
  carrier := {x | ∃ a ∈ F, ∃ b ∈ F, x = a + b*r}
  zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by ring⟩
  one_mem' := ⟨1, F.one_mem, 0, F.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd', rfl⟩
    exact ⟨_, F.add_mem ha hc, _, F.add_mem hb hd', by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, F.neg_mem ha, _, F.neg_mem hb, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd', rfl⟩
    exact ⟨_, F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd') hd),
      _, F.add_mem (F.mul_mem ha hd') (F.mul_mem hb hc), by ring⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    by_cases h : a + b*r = 0
    · exact ⟨0, F.zero_mem, 0, F.zero_mem, by simp [h]⟩
    have hn : a + -b*r ≠ 0 := by
      intro e
      obtain ⟨aa, bb⟩ := splitZero hr ha (F.neg_mem hb) e
      simp_all
    have hn' : a^2 - b^2*r^2 ≠ 0 := by
      rw [show a^2 - b^2*r^2 = (a+b*r)*(a+ -b*r) by ring]
      exact mul_ne_zero h hn
    have hm := F.sub_mem (F.pow_mem ha 2) (F.mul_mem (F.pow_mem hb 2) hd)
    refine ⟨_, F.div_mem ha hm, _, F.div_mem (F.neg_mem hb) hm, ?_⟩
    field_simp
    ring

/-- 若三次多项式在二次扩域中有新根，其共轭也是根，第三根 5 - 2a 落在原域。 -/
lemma extendGood (hf : Good F) (hr : r ∉ F) (hd : r^2 ∈ F) :
    Good (extend F r hr hd) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ h
  by_cases h0 : b = 0
  · exact hf a ha (by simpa [h0] using h)
  let u := p a + (3*a-5)*(b^2*r^2)
  let v := 3*a^2 + b^2*r^2 - 10*a + 6
  have hu : u ∈ F := by
    unfold u p
    repeat' first | assumption | apply F.add_mem | apply F.mul_mem | apply F.sub_mem |
      apply F.neg_mem | apply F.pow_mem | exact F.one_mem | apply ofNat_mem
  have hv : v ∈ F := by
    unfold v
    repeat' first | assumption | apply F.add_mem | apply F.mul_mem | apply F.sub_mem |
      apply F.neg_mem | apply F.pow_mem | apply ofNat_mem
  have e : u + b*v*r = 0 := by
    unfold u v
    unfold p at *
    linear_combination h
  obtain ⟨eu, eb⟩ := splitZero hr hu (F.mul_mem hb hv) e
  have ev := (mul_eq_zero.mp eb).resolve_left h0
  apply hf (5-2*a) (F.sub_mem (by exact_mod_cast natCast_mem F 5)
    (F.mul_mem (by exact_mod_cast natCast_mem F 2) ha))
  unfold u at eu
  unfold v at ev
  unfold p at eu ⊢
  linear_combination eu + (5-3*a)*ev


lemma opGood (hf : Good F) (op : Op) {x y : ℝ} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ E : Subfield ℝ, F ≤ E ∧ Good E ∧ op.eval x y ∈ E := by
  cases op with
  | add => exact ⟨F, le_rfl, hf, F.add_mem hx hy⟩
  | sub => exact ⟨F, le_rfl, hf, F.sub_mem hx hy⟩
  | mul => exact ⟨F, le_rfl, hf, F.mul_mem hx hy⟩
  | div => exact ⟨F, le_rfl, hf, F.div_mem hx hy⟩
  | sqrt =>
    by_cases hr : Real.sqrt x ∈ F
    · exact ⟨F, le_rfl, hf, hr⟩
    have hd : Real.sqrt x ^ 2 ∈ F := by
      rcases le_total 0 x with h|h
      · rwa [Real.sq_sqrt h]
      · simp [Real.sqrt_eq_zero_of_nonpos h]
    refine ⟨extend F _ hr hd, ?_, extendGood hf hr hd, ?_⟩
    · intro a ha
      exact ⟨a, ha, 0, F.zero_mem, by simp⟩
    · exact ⟨0, F.zero_mem, 1, F.one_mem, by simp [Op.eval]⟩

lemma runGood {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : Tree m n)
    (r : ℕ → ℝ) (hf : Good F) (ha : ∀ i j, A i j ∈ F) (hr : ∀ i, r i ∈ F) :
    p ((t.run A r).1 ^ 2) ≠ 0 := by
  induction t generalizing F r with
  | out s u v =>
    apply hf
    apply F.pow_mem
    cases s with
    | input i j => exact ha i j
    | const q => exact (q : F).property
    | reg i => exact hr i
  | branch x y t f ht hfalse =>
    rw [Tree.run]
    split
    · exact ht r hf ha hr
    · exact hfalse r hf ha hr
  | step i op x y t ih =>
    have readMem (a : Arg m n) : a.read A r ∈ F := by
      cases a with
      | input i j => exact ha i j
      | const q => exact (q : F).property
      | reg j => exact hr j
    obtain ⟨E, le, he, hm⟩ := opGood hf op (readMem x) (readMem y)
    rw [Tree.run]
    apply ih _ he (fun i j => le (ha i j))
    intro j
    by_cases h : j = i
    · simpa [h] using hm
    · simpa [h] using le (hr j)

variable {k : ℕ}

def pad {α : Type} [Zero α] (a b c : α) : Fin (k+3) → α :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun _ => 0)))

def block (k : ℕ) : Matrix (Fin (k+3)) (Fin (k+3)) ℝ :=
  Matrix.of (pad (pad 1 0 0) (pad 1 1 0) (pad 0 1 1))

lemma blockMem (i j : Fin (k+3)) : block k i j ∈ F := by
  cases i using Fin.cases
  case' succ i =>
    cases i using Fin.cases
    case' succ i => cases i using Fin.cases
  all_goals
    cases j using Fin.cases
    case' succ j =>
      cases j using Fin.cases
      case' succ j => cases j using Fin.cases
  all_goals simp only [block, Matrix.of_apply, pad, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply] <;> simp

lemma cubic {a b c t : ℝ} (ha : a + (a+b) = t*a)
    (hb : a+b+(b+c) = t*b) (hc : b+c = t*c)
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : p t = 0 := by
  have h : a ≠ 0 := by
    intro e
    subst a
    have eb : b = 0 := by simpa using ha
    subst b
    exact hn ⟨rfl, rfl, by simpa using hb⟩
  apply mul_right_cancel₀ h
  unfold p
  linear_combination -(t^2-3*t+1)*ha - (t-1)*hb - hc

/-- 补零块的非零奇异值平方必须满足三次方程。最大性排除了零奇异值。 -/
lemma forced (z : Triple (k+3) (k+3)) (h : Leading (block k) z) : p (z.1^2) = 0 := by
  rcases z with ⟨s,u,v⟩
  obtain ⟨_, hu, _, hv, ht, hmax⟩ := h
  have he : (block k).transpose.mulVec ((block k).mulVec v) = (s^2) • v := by
    rw [hv, Matrix.mulVec_smul, ht, smul_smul, sq]
  have h1 := congrFun he 0
  have h2 := congrFun he (Fin.succ 0)
  have h3 := congrFun he (Fin.succ (Fin.succ 0))
  simp only [block, pad, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
      zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  apply cubic h1 h2 h3
  rintro ⟨ha,hb,hc⟩
  have hzero : sqLen ((block k).mulVec v) = 0 := by
    simp only [sqLen, block, pad, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
      zero_mul, one_mul, Finset.sum_const_zero, add_zero, ha, hb, hc]
    simp
  rw [hv] at hzero
  have hs : s^2 = 0 := by
    unfold sqLen at hzero hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hu, mul_one] at hzero
    exact hzero
  have hbad := hmax (pad 1 0 0)
  rw [hs, zero_mul] at hbad
  simp only [sqLen, block, pad, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
      zero_mul, one_mul, Finset.sum_const_zero, add_zero] at hbad
  norm_num at hbad

end ExactSVD

open ExactSVD

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271766_c2.main) := by
  rintro ⟨C,N,h⟩
  obtain ⟨t, _, ht⟩ := h (N+3) (N+3) (by omega) (by omega) (by omega) (by omega)
  exact runGood (block N) t 0 base blockMem (fun _ => zero_mem _) (forced _ (ht _))
