import OMAStatements.S_mo_387504_c2

open OMA.S_mo_387504_c2 LaurentPolynomial
noncomputable section
namespace NodalExample

/- 每个直和因子在一个分支上次数为零，在另一个分支上次数为 −1。
按 Laurent 系数逐个计算 Čech 微分的核与余核。 -/

private theorem atInfinity (d : ℤ) (f : L) :
    regular false (T (-d) * f) ↔ ∀ n : ℤ, d < n → f.coeff n = 0 := by
  simp only [regular, Bool.false_eq_true, ↓reduceIte, T,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_neg, one_mul]
  constructor
  · intro h n hn
    simpa using h (n - d) (by omega)
  · intro h n hn
    exact h _ (by omega)

private theorem bothCharts (d : ℤ × ℤ) (hd : d = (0,-1) ∨ d = (-1,0))
    (f : R) (hu : f ∈ chart true)
    (hv : ((T (-d.1), T (-d.2)) : R) * f ∈ chart false) : f = 0 := by
  have a := (atInfinity d.1 f.1).mp hv.1
  have b := (atInfinity d.2 f.2).mp hv.2.1
  have h := hu.2.2 rfl
  have z : f.1.coeff 0 = 0 := by
    rcases hd with rfl | rfl
    · exact h.trans (b 0 (by decide))
    · exact a 0 (by decide)
  have da : d.1 ≤ 0 := by rcases hd with rfl | rfl <;> decide
  have db : d.2 ≤ 0 := by rcases hd with rfl | rfl <;> decide
  apply Prod.ext
  · apply LaurentPolynomial.ext
    intro n
    change f.1.coeff n = 0
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact hu.1 n hn
    · exact z
    · exact a n (by omega)
  · apply LaurentPolynomial.ext
    intro n
    change f.2.coeff n = 0
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact hu.2.1 n hn
    · exact h.symm.trans z
    · exact b n (by omega)

/-- 取严格正次的部分，再指定常数项。 -/
private def polynomialPart (f : L) (c : ℂ) : L :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n => 0 < n)) + C c

private theorem polynomialPart_spec (f : L) (c : ℂ) :
    regular true (polynomialPart f c) ∧ (polynomialPart f c).coeff 0 = c ∧
    ∀ n : ℤ, 0 < n → (polynomialPart f c).coeff n = f.coeff n := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change n < 0 at hn
    simp [polynomialPart,
      not_lt.mpr hn.le, hn.ne]
  · simp [polynomialPart]
  · intro n hn
    simp [polynomialPart, hn, hn.ne']

/-- 来自次数 −1 分支的常数项唯一确定 U 上的公共结点值。 -/
private theorem splitSection (d : ℤ × ℤ) (hd : d = (0,-1) ∨ d = (-1,0)) (f : R) :
    ∃ p ∈ chart true, ((T (-d.1), T (-d.2)) : R) * (f - p) ∈ chart false := by
  let c := if d.1 = 0 then f.2.coeff 0 else f.1.coeff 0
  obtain ⟨ha, ea, pa⟩ := polynomialPart_spec f.1 c
  obtain ⟨hb, eb, pb⟩ := polynomialPart_spec f.2 c
  refine ⟨(polynomialPart f.1 c, polynomialPart f.2 c),
    ⟨ha, hb, fun _ => ea.trans eb.symm⟩, ?_, ?_, by simp⟩
  · apply (atInfinity d.1 (f.1 - polynomialPart f.1 c)).mpr
    intro n hn
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero]
    rcases hd with rfl | rfl
    · exact (pa n hn).symm
    · change -1 < n at hn
      by_cases h : n = 0
      · subst n; simpa [c] using ea.symm
      · exact (pa n (by omega)).symm
  · apply (atInfinity d.2 (f.2 - polynomialPart f.2 c)).mpr
    intro n hn
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero]
    rcases hd with rfl | rfl
    · change -1 < n at hn
      by_cases h : n = 0
      · subst n; simpa [c] using eb.symm
      · exact (pb n (by omega)).symm
    · exact (pb n hn).symm

variable {r : ℕ}

private def powers (d : ℤ × ℤ) : R := (T d.1, T d.2)

private theorem powers_inv (d : ℤ × ℤ) : powers d * powers (-d) = 1 := by
  have h (m : ℤ) : (T m : L) * T (-m) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  exact Prod.ext (h d.1) (h d.2)

/-- 每个对角元是一对 Laurent 单位，分别给出两条分支上的过渡函数。 -/
private def splitBundle (d : Fin r → ℤ × ℤ) : Bundle r where
  transition := {
    val := Matrix.diagonal (fun i => powers (d i))
    inv := Matrix.diagonal (fun i => powers (-d i))
    val_inv := by simp [powers_inv]
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]
      simp_rw [show ∀ i, powers (-d i) * powers (d i) = 1 from
        fun i => (mul_comm _ _).trans (powers_inv (d i))]
      exact Matrix.diagonal_one
  }

private theorem acyclic (d : Fin r → ℤ × ℤ)
    (hd : ∀ i, d i = (0,-1) ∨ d i = (-1,0)) :
    (splitBundle d).onU ⊓ (splitBundle d).onV = ⊥ ∧
    (splitBundle d).onU ⊔ (splitBundle d).onV = ⊤ := by
  constructor
  · apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    funext i
    have hu : (1 : Matrix (Fin r) (Fin r) R).mulVec f i ∈ chart true := hf.1 i
    have hv : (Matrix.diagonal fun j => powers (-d j)).mulVec f i ∈ chart false := hf.2 i
    rw [Matrix.mulVec_diagonal] at hv
    exact bothCharts _ (hd i) (f i) (by simpa using hu) hv
  · apply eq_top_iff.mpr
    intro f _
    choose p hp hq using fun i => splitSection _ (hd i) (f i)
    refine Submodule.mem_sup.mpr ⟨p, ?_, f - p, ?_, add_sub_cancel ..⟩
    · intro i
      simpa using hp i
    · intro i
      change (Matrix.diagonal fun j => powers (-d j)).mulVec (f - p) i ∈ chart false
      rw [Matrix.mulVec_diagonal]
      exact hq i

private theorem chi_zero (E : Bundle r) (h₀ : E.onU ⊓ E.onV = ⊥)
    (h₁ : E.onU ⊔ E.onV = ⊤) : E.chi = 0 := by
  unfold Bundle.chi euler
  rw [h₀, h₁, Submodule.comap_top]
  let W := (⊤ : Submodule ℂ (Sections r))
  let N := (⊤ : Submodule ℂ W)
  have z (x : W ⧸ N) : x = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_top)
  have : Subsingleton (W ⧸ N) := ⟨fun x y => (z x).trans (z y).symm⟩
  have he : Module.finrank ℂ (W ⧸ N) = 0 := Module.finrank_zero_of_subsingleton
  rw [he]
  simp

private theorem semistable (E : Bundle r) (h₀ : E.onU ⊓ E.onV = ⊥)
    (hχ : E.chi = 0) (w : ℚ) (hw : 0 < w) (hw' : w < 1) : E.semistable w := by
  refine ⟨hw, hw', fun F => ?_⟩
  have hF : F.u ⊓ F.v = ⊥ := eq_bot_iff.mpr ((inf_le_inf F.inU F.inV).trans h₀.le)
  have h : F.chi ≤ 0 := by
    unfold Subsheaf.chi euler
    rw [hF]
    simp
  rw [hχ, Int.cast_zero, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h)

/-- 零次直和因子的嵌入和投影在两张图上均为常矩阵。 -/
private theorem trivialSummand (d : Fin r → ℤ) (i : Fin r) (hi : d i = 0) :
    hasSubbundle (Matrix.diagonal fun j => (T (d j) : L)) 1 0 := by
  let A : Matrix (Fin r) (Fin 1) L := Matrix.of fun j _ => if j = i then 1 else 0
  have reg (b : Bool) (j : Fin r) (k : Fin 1) : regular b (A j k) := by
    by_cases h : j = i
    · simpa [A, h] using (show regular b (1 : L) from (chart b).one_mem.1)
    · simp [A, h, regular]
  have incl (b : Bool) : directInclusion b A := by
    refine ⟨reg b, A.transpose, fun j k => reg b k j, ?_⟩
    ext j k
    have h : j = k := Subsingleton.elim _ _
    simp [Matrix.mul_apply, A, Matrix.one_apply, h]
  refine ⟨1, 1, A, A, one_ne_zero, by simp, incl true, incl false, ?_⟩
  rw [Matrix.mul_one]
  ext j k
  rw [Matrix.diagonal_mul]
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [A, h]

private theorem unstable (n : ℕ) (hn : 1 ≤ n) (d : Fin (n+1) → ℤ × ℤ)
    (h : d 0 = (0,-1)) (hs : ∀ i : Fin n, d i.succ = (-1,0)) :
    ¬ lineSemistable (splitBundle d).first := by
  have first : (splitBundle d).first = Matrix.diagonal (fun i => (T (d i).1 : L)) := by
    exact Matrix.diagonal_map (f := Prod.fst) (d := fun i => powers (d i)) rfl
  rw [first]
  have det : (Matrix.diagonal (fun i => (T (d i).1 : L))).det = C 1 * T (-(n : ℤ)) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [h, hs, T_pow]
  intro hss
  have line := trivialSummand (fun i => (d i).1) 0 (by simp [h])
  have bad := hss _ _ one_ne_zero det 1 0 (by decide) (by omega) line
  simp at bad
  omega

end NodalExample

theorem OMA.solution : type_of% @OMA.S_mo_387504_c2.main := by
  intro r hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let d : Fin (n+1) → ℤ × ℤ := fun i => if i = 0 then (0,-1) else (-1,0)
  obtain ⟨h₀, h₁⟩ := NodalExample.acyclic d (by
    intro i
    simp only [d]
    split <;> simp)
  have hx := NodalExample.chi_zero _ h₀ h₁
  exact ⟨NodalExample.splitBundle d, hx, NodalExample.semistable _ h₀ hx,
    NodalExample.unstable n (by omega) d (by simp [d]) (by simp [d])⟩

end
