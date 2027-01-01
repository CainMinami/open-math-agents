import OMAStatements.S_mo_455463_c2
import Mathlib

namespace NU455463

open MeasureTheory Filter Topology OMA.S_mo_455463_c2
open scoped ContDiff

/-! ### Line derivatives -/

def H (i : Fin 3) (g g' : E3 → ℝ) : Prop :=
  ∀ x, HasDerivAt (fun t : ℝ => g (x + t • EuclideanSpace.single i (1 : ℝ))) (g' x) 0

lemma H.congr {i g g' g''} (h : H i g g') (e : ∀ x, g' x = g'' x) : H i g g'' := fun x => e x ▸ h x

lemma H.pd_eq {i g g'} (hg : ContDiff ℝ ∞ g) (h : H i g g') : pd i g = g' := by
  funext x
  have h1 : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiable (by simp) x).hasFDerivAt
  exact (h1.hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))).unique (h x)

lemma H.add {i g g' k k'} (h : H i g g') (h' : H i k k') :
    H i (fun x => g x + k x) (fun x => g' x + k' x) := fun x => (h x).add (h' x)

lemma H.sub {i g g' k k'} (h : H i g g') (h' : H i k k') :
    H i (fun x => g x - k x) (fun x => g' x - k' x) := fun x => (h x).sub (h' x)

lemma H.mul {i g g' k k'} (h : H i g g') (h' : H i k k') :
    H i (fun x => g x * k x) (fun x => g' x * k x + g x * k' x) := fun x => by
  have := HasDerivAt.fun_mul (h x) (h' x)
  simpa only [zero_smul, add_zero] using this

lemma H.const {i} (c : ℝ) : H i (fun _ => c) (fun _ => 0) := fun _ => hasDerivAt_const _ _

lemma H.coord (i j : Fin 3) : H i (fun x => x j) (fun _ => if j = i then 1 else 0) := fun x => by
  have : HasDerivAt (fun t : ℝ => x j + t * (if j = i then (1 : ℝ) else 0))
      (1 * if j = i then (1 : ℝ) else 0) 0 := ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  simpa [PiLp.single_apply] using this

lemma H.inv {i g g'} (h : H i g g') (h0 : ∀ x, g x ≠ 0) :
    H i (fun x => (g x)⁻¹) (fun x => -g' x * (g x)⁻¹ * (g x)⁻¹) := fun x => by
  have := (h x).inv (by simpa using h0 x)
  simp only [zero_smul, add_zero] at this
  exact this.congr_deriv (by simp only [div_eq_mul_inv, pow_two, mul_inv, mul_assoc])

lemma H.log {i g g'} (h : H i g g') (h0 : ∀ x, g x ≠ 0) :
    H i (fun x => Real.log (g x)) (fun x => g' x * (g x)⁻¹) := fun x => by
  have := (h x).log (by simpa using h0 x)
  simpa [div_eq_mul_inv] using this

lemma H.rpow {i g g'} (h : H i g g') (h0 : ∀ x, 0 < g x) (a : ℝ) :
    H i (fun x => (g x) ^ a) (fun x => a * g' x * (g x) ^ a * (g x)⁻¹) := fun x => by
  have := (h x).rpow_const (p := a) (Or.inl (by simpa using (h0 x).ne'))
  simp only [zero_smul, add_zero] at this
  exact this.congr_deriv (by rw [Real.rpow_sub_one (h0 x).ne', div_eq_mul_inv]; ring)

/-! ### The functions -/

noncomputable def s (x : E3) : ℝ := 1 + (x 0 * x 0 + x 1 * x 1 + x 2 * x 2)
noncomputable def g (x : E3) : ℝ := 1 + (x 1 * x 1 + x 2 * x 2)
noncomputable def b (x : E3) : ℝ := x 0 * x 0 + 5 * (1 + (x 1 * x 1 + x 2 * x 2))
noncomputable def r (x : E3) : ℝ := s x ^ (-(2 / 5) : ℝ)
noncomputable def D (x : E3) : ℝ := Real.log (b x) - Real.log (s x)
noncomputable def W (x : E3) : ℝ := x 0 * r x
noncomputable def P (x : E3) : ℝ := 2 / 5 * (11 * Real.log (b x) - 7 / 2 * ((g x)⁻¹ * D x))

lemma s_ge (x : E3) : 1 ≤ s x := by unfold s; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
lemma g_ge (x : E3) : 1 ≤ g x := by unfold g; nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
lemma b_ge (x : E3) : s x ≤ b x := by unfold s b; nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
lemma s_pos (x : E3) : 0 < s x := by linarith [s_ge x]
lemma g_pos (x : E3) : 0 < g x := by linarith [g_ge x]
lemma b_pos (x : E3) : 0 < b x := by linarith [s_pos x, b_ge x]
lemma s_ne (x : E3) : s x ≠ 0 := (s_pos x).ne'
lemma g_ne (x : E3) : g x ≠ 0 := (g_pos x).ne'
lemma b_ne (x : E3) : b x ≠ 0 := (b_pos x).ne'
lemma r_pos (x : E3) : 0 < r x := Real.rpow_pos_of_pos (s_pos x) _

lemma cc (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) := contDiff_piLp_apply 2
lemma cs : ContDiff ℝ ∞ s := by
  have h0 := cc 0; have h1 := cc 1; have h2 := cc 2
  exact contDiff_const.add (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2))
lemma cg : ContDiff ℝ ∞ g := by
  have h1 := cc 1; have h2 := cc 2
  exact contDiff_const.add ((h1.mul h1).add (h2.mul h2))
lemma cb : ContDiff ℝ ∞ b := by
  have h0 := cc 0; have h1 := cc 1; have h2 := cc 2
  exact (h0.mul h0).add (contDiff_const.mul (contDiff_const.add ((h1.mul h1).add (h2.mul h2))))
lemma cW : ContDiff ℝ ∞ W := (cc 0).mul (cs.rpow_const_of_ne s_ne)
lemma cP : ContDiff ℝ ∞ P :=
  contDiff_const.mul ((contDiff_const.mul (cb.log b_ne)).sub (contDiff_const.mul
    ((cg.inv g_ne).mul ((cb.log b_ne).sub (cs.log s_ne)))))

lemma cpd {g : E3 → ℝ} (h : ContDiff ℝ ∞ g) (i : Fin 3) : ContDiff ℝ ∞ (pd i g) := by
  unfold pd
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hs (i : Fin 3) : H i s (fun x => 2 * x i) := by
  refine ((H.const 1).add ((((H.coord i 0).mul (H.coord i 0)).add ((H.coord i 1).mul (H.coord i 1))).add
    ((H.coord i 2).mul (H.coord i 2)))).congr fun x => ?_
  fin_cases i <;> simp <;> ring

lemma hg (i : Fin 3) : H i g (fun x => (if i = 0 then 0 else 2) * x i) := by
  refine ((H.const 1).add (((H.coord i 1).mul (H.coord i 1)).add
    ((H.coord i 2).mul (H.coord i 2)))).congr fun x => ?_
  fin_cases i <;> simp <;> ring

lemma hb (i : Fin 3) : H i b (fun x => (if i = 0 then 2 else 10) * x i) := by
  refine (((H.coord i 0).mul (H.coord i 0)).add ((H.const 5).mul ((H.const 1).add
    (((H.coord i 1).mul (H.coord i 1)).add ((H.coord i 2).mul (H.coord i 2)))))).congr fun x => ?_
  fin_cases i <;> simp <;> ring

lemma hr (i : Fin 3) : H i r (fun x => -(4 / 5) * (x i * r x * (s x)⁻¹)) :=
  ((hs i).rpow s_pos _).congr fun x => by unfold r; ring

def hsi (i : Fin 3) := (hs i).inv s_ne
def hbi (i : Fin 3) := (hb i).inv b_ne
def hgi (i : Fin 3) := (hg i).inv g_ne
def hD (i : Fin 3) := ((hb i).log b_ne).sub ((hs i).log s_ne)

/-! ### First and second derivatives of `W` -/

noncomputable def W1 (i : Fin 3) (x : E3) : ℝ :=
  (if 0 = i then 1 else 0) * r x + -(4 / 5) * (x 0 * (x i * r x * (s x)⁻¹))

lemma hW (i : Fin 3) : H i W (W1 i) :=
  ((H.coord i 0).mul (hr i)).congr fun x => by unfold W1; ring

def hW2 (i j : Fin 3) := ((H.const (i := j) (if (0 : Fin 3) = i then 1 else 0)).mul (hr j)).add
  ((H.const (-(4 / 5))).mul ((H.coord j 0).mul (((H.coord j i).mul (hr j)).mul (hsi j))))

/-! ### First and second derivatives of `P` -/

noncomputable def p (x : E3) : ℝ := 4 / 5 * (x 0 * ((11 + 14 * (s x)⁻¹) * (b x)⁻¹))

noncomputable def P1 (i : Fin 3) (x : E3) : ℝ :=
  44 * (x i * (b x)⁻¹) + 14 / 5 * (x i * ((g x)⁻¹ * ((g x)⁻¹ * D x)))
    + -(56 / 5) * ((g x)⁻¹ * (x i * ((x 0 * x 0) * ((b x)⁻¹ * (s x)⁻¹))))

def hP (i : Fin 3) := (H.const (i := i) (2 / 5)).mul (((H.const 11).mul ((hb i).log b_ne)).sub
  ((H.const (7 / 2)).mul ((hgi i).mul (hD i))))

lemma hP0 : H 0 P p := (hP 0).congr fun x => by
  have h1 := s_ne x; have h2 := g_ne x; have h3 := b_ne x
  have e1 : s x = x 0 * x 0 + g x := by unfold s g; ring
  have e2 : b x = x 0 * x 0 + 5 * g x := by unfold b g; ring
  unfold p
  simp only [if_true]
  rw [e1] at h1; rw [e2] at h3; rw [e1, e2]
  generalize x 0 * x 0 = X at *
  field_simp
  ring

lemma hPi (i : Fin 3) (hi : i ≠ 0) : H i P (P1 i) := (hP i).congr fun x => by
  have h1 := s_ne x; have h2 := g_ne x; have h3 := b_ne x
  have e1 : s x = x 0 * x 0 + g x := by unfold s g; ring
  have e2 : b x = x 0 * x 0 + 5 * g x := by unfold b g; ring
  have e3 : Real.log (b x) - Real.log (s x) = D x := rfl
  unfold P1
  simp only [hi, if_false, e3]
  generalize D x = d
  rw [e1] at h1; rw [e2] at h3; rw [e1, e2]
  generalize x 0 * x 0 = X at *
  field_simp
  ring

def hp (j : Fin 3) := (H.const (i := j) (4 / 5)).mul ((H.coord j 0).mul
  (((H.const 11).add ((H.const 14).mul (hsi j))).mul (hbi j)))

def hP1 (i j : Fin 3) := (((H.const (i := j) 44).mul ((H.coord j i).mul (hbi j))).add
  ((H.const (14 / 5)).mul ((H.coord j i).mul ((hgi j).mul ((hgi j).mul (hD j)))))).add
  ((H.const (-(56 / 5))).mul ((hgi j).mul ((H.coord j i).mul (((H.coord j 0).mul (H.coord j 0)).mul
    ((hbi j).mul (hsi j))))))

lemma pdW (i : Fin 3) : pd i W = W1 i := (hW i).pd_eq cW
lemma pdP0 : pd 0 P = p := hP0.pd_eq cP
lemma pdP (i : Fin 3) (hi : i ≠ 0) : pd i P = P1 i := (hPi i hi).pd_eq cP
lemma cp : ContDiff ℝ ∞ p := pdP0 ▸ cpd cP 0
noncomputable def w : E3 → ℝ := W1 0
lemma cW1 (i) : ContDiff ℝ ∞ (W1 i) := pdW i ▸ cpd cW i
lemma cw : ContDiff ℝ ∞ w := cW1 0

lemma lapW (x : E3) : lap W x = -(p x * w x) := by
  unfold lap
  simp only [pdW, Fin.sum_univ_three, (hW2 _ _).pd_eq (cW1 _)]
  unfold p w W1
  have h1 := s_ne x; have h3 := b_ne x
  have e1 : s x = 1 + (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) := rfl
  have e2 : b x = 5 * s x - 4 * x 0 ^ 2 := by unfold b s; ring
  have e3 : x 2 * x 2 = s x - 1 - x 0 * x 0 - x 1 * x 1 := by rw [e1]; ring
  simp
  generalize r x = R
  rw [e2] at h3 ⊢
  generalize s x = S at *
  field_simp
  have e4 : x 2 ^ 2 = S - 1 - x 0 ^2 - x 1 ^ 2 := by linarith
  ring_nf
  simp only [e4]
  ring

/-! ### The equation -/

lemma pd_symm {g : E3 → ℝ} (h : ContDiff ℝ ∞ g) (i j : Fin 3) : pd i (pd j g) = pd j (pd i g) := by
  funext x
  have h2 : ContDiffAt ℝ ∞ g x := h.contDiffAt
  have hs := h2.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have key : ∀ i j : Fin 3, pd i (pd j g) x = fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
    intro i j
    show fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]; exact hs _ _

lemma H_pd {g : E3 → ℝ} (h : ContDiff ℝ ∞ g) (i : Fin 3) : H i g (pd i g) := fun x =>
  ((h.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))

lemma lap_pd {g : E3 → ℝ} (h : ContDiff ℝ ∞ g) : lap (pd 0 g) = pd 0 (lap g) := by
  have e : lap g = fun x => pd 0 (pd 0 g) x + pd 1 (pd 1 g) x + pd 2 (pd 2 g) x := by
    funext x; simp [lap, Fin.sum_univ_three]
  have hc := fun i => cpd (cpd h i) i
  have h1 : H 0 (lap g) (fun x => pd 0 (pd 0 (pd 0 g)) x + pd 0 (pd 1 (pd 1 g)) x
      + pd 0 (pd 2 (pd 2 g)) x) := by
    rw [e]; exact ((H_pd (hc 0) 0).add (H_pd (hc 1) 0)).add (H_pd (hc 2) 0)
  have hl : ContDiff ℝ ∞ (lap g) := by rw [e]; exact ((hc 0).add (hc 1)).add (hc 2)
  rw [h1.pd_eq hl]
  funext x
  simp only [lap, Fin.sum_univ_three]
  rw [pd_symm h 1 0, pd_symm h 2 0, pd_symm (cpd h 1) 1 0, pd_symm (cpd h 2) 2 0]

lemma clap {g : E3 → ℝ} (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lap g) := by
  have hc := fun i => cpd (cpd h i) i
  have e : lap g = fun x => pd 0 (pd 0 g) x + pd 1 (pd 1 g) x + pd 2 (pd 2 g) x := by
    funext x; simp [lap, Fin.sum_univ_three]
  rw [e]; exact ((hc 0).add (hc 1)).add (hc 2)

noncomputable def f (x : E3) : ℝ := -(1 / 2) * lap P x + -(1 / 4) * (p x * p x + w x * w x)
noncomputable def u (e : ℝ) (x : E3) : ℝ := 1 / 2 * p x + e / 2 * w x

lemma cf : ContDiff ℝ ∞ f := (contDiff_const.mul (clap cP)).add
  (contDiff_const.mul ((cp.mul cp).add (cw.mul cw)))
lemma cu (e) : ContDiff ℝ ∞ (u e) := (contDiff_const.mul cp).add (contDiff_const.mul cw)

lemma pd_lin {a b : ℝ} {g k : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (i : Fin 3) :
    pd i (fun x => a * g x + b * k x) = fun x => a * pd i g x + b * pd i k x := by
  refine (((H.const a).mul (H_pd hg i)).add ((H.const b).mul (H_pd hk i))).congr
    (fun x => ?_) |>.pd_eq ((contDiff_const.mul hg).add (contDiff_const.mul hk))
  ring

lemma pdu (e : ℝ) (i : Fin 3) : pd i (u e) = fun x => 1 / 2 * pd i p x + e / 2 * pd i w x :=
  pd_lin cp cw i

lemma eqn (e : ℝ) (he : e * e = 1) (x : E3) :
    -lap (u e) x = pd 0 (fun y => u e y ^ 2 + f y) x := by
  have h1 : (fun y => u e y ^ 2 + f y) = fun y => -(1 / 2) * lap P y + -(e / 2) * lap W y := by
    funext y
    rw [lapW]; unfold u f
    linear_combination (1 / 4 * w y * w y) * he
  rw [h1, pd_lin (clap cP) (clap cW), ← lap_pd cP, ← lap_pd cW, pdP0, pdW]
  show -lap (u e) x = -(1 / 2) * lap p x + -(e / 2) * lap w x
  simp only [lap, pdu, pd_lin (cpd cp _) (cpd cw _), Fin.sum_univ_three]
  ring

/-! ### Size bounds -/

def B (m : ℝ) (k : E3 → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |k x| ≤ C * s x ^ m

lemma B.mono {m n k} (h : B m k) (e : m ≤ n) : B n k := by
  obtain ⟨C, h0, h⟩ := h
  exact ⟨C, h0, fun x => (h x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (s_ge x) e) h0)⟩

lemma B.add {m k l} (h : B m k) (h' : B m l) : B m (fun x => k x + l x) := by
  obtain ⟨C, h0, h⟩ := h; obtain ⟨C', h0', h'⟩ := h'
  exact ⟨C + C', by positivity, fun x => (abs_add_le _ _).trans (by linarith [h x, h' x])⟩

lemma B.neg {m k} (h : B m k) : B m (fun x => -k x) := by
  obtain ⟨C, h0, h⟩ := h
  exact ⟨C, h0, fun x => by simpa using h x⟩

lemma B.mul {m n l k k'} (h : B m k) (h' : B n k') (e : m + n ≤ l) : B l (fun x => k x * k' x) := by
  obtain ⟨C, h0, h⟩ := h; obtain ⟨C', h0', h'⟩ := h'
  refine B.mono ⟨C * C', by positivity, fun x => ?_⟩ e
  rw [abs_mul, Real.rpow_add (s_pos x)]
  have := mul_le_mul (h x) (h' x) (abs_nonneg _)
    (mul_nonneg h0 (Real.rpow_nonneg (s_pos x).le _))
  linarith

lemma B.const (c : ℝ) : B 0 (fun _ => c) := ⟨|c|, abs_nonneg _, fun x => by simp⟩
lemma B.zero (m : ℝ) : B m (fun _ => 0) := ⟨0, le_rfl, fun x => by simp⟩

lemma Bx (i : Fin 3) : B (1 / 2) (fun x => x i) := ⟨1, zero_le_one, fun x => by
  rw [← Real.sqrt_eq_rpow, one_mul]
  refine Real.abs_le_sqrt ?_
  unfold s
  fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]⟩

lemma Bsi : B (-1) (fun x => (s x)⁻¹) := ⟨1, zero_le_one, fun x => by
  rw [Real.rpow_neg_one, one_mul, abs_of_pos (inv_pos.2 (s_pos x))]⟩
lemma Bbi : B (-1) (fun x => (b x)⁻¹) := ⟨1, zero_le_one, fun x => by
  rw [Real.rpow_neg_one, one_mul, abs_of_pos (inv_pos.2 (b_pos x))]
  exact inv_anti₀ (s_pos x) (b_ge x)⟩
lemma Br : B (-(2 / 5)) r := ⟨1, zero_le_one, fun x => by
  rw [one_mul, abs_of_pos (r_pos x)]; rfl⟩
lemma Bgi : B 0 (fun x => (g x)⁻¹) := ⟨1, zero_le_one, fun x => by
  rw [abs_of_pos (inv_pos.2 (g_pos x))]; simpa using inv_le_one_of_one_le₀ (g_ge x)⟩
lemma Bxg (i : Fin 3) (hi : i ≠ 0) : B 0 (fun x => x i * (g x)⁻¹) := ⟨1, zero_le_one, fun x => by
  rw [abs_mul, abs_of_pos (inv_pos.2 (g_pos x)), ← div_eq_mul_inv, Real.rpow_zero, mul_one,
    div_le_one (g_pos x), abs_le]
  unfold g
  fin_cases i
  · simp at hi
  · constructor <;> simp <;> nlinarith [mul_self_nonneg (x 2), sq_nonneg (x 1 + 1), sq_nonneg (x 1 - 1)]
  · constructor <;> simp <;> nlinarith [mul_self_nonneg (x 1), sq_nonneg (x 2 + 1), sq_nonneg (x 2 - 1)]⟩
lemma BgD : B (-1) (fun x => (g x)⁻¹ * D x) := ⟨4, by norm_num, fun x => by
  have h0 : D x = Real.log (b x / s x) := (Real.log_div (b_ne x) (s_ne x)).symm
  have h1 : 0 ≤ D x := by
    rw [h0]; exact Real.log_nonneg ((one_le_div (s_pos x)).2 (b_ge x))
  have h2 : D x ≤ 4 * g x * (s x)⁻¹ := by
    rw [h0]
    refine (Real.log_le_sub_one_of_pos (div_pos (b_pos x) (s_pos x))).trans (le_of_eq ?_)
    have h3 : b x = s x + 4 * g x := by unfold b s g; ring
    have := s_ne x
    rw [h3]; field_simp; ring
  rw [abs_of_nonneg (mul_nonneg (inv_pos.2 (g_pos x)).le h1), Real.rpow_neg_one]
  calc (g x)⁻¹ * D x ≤ (g x)⁻¹ * (4 * g x * (s x)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 (g_pos x)).le
    _ = 4 * (s x)⁻¹ := by have := g_ne x; field_simp⟩

lemma B.congr {m k l} (h : B m k) (e : ∀ x, k x = l x) : B m l := (funext e : k = l) ▸ h

lemma Bw : B (-(2 / 5)) w := by
  have h1 : B (-(2 / 5)) (fun x => x 0 * (x 0 * (r x * (s x)⁻¹))) :=
    (Bx 0).mul ((Bx 0).mul (Br.mul Bsi (l := -(7 / 5)) (by norm_num)) (l := -(9 / 10)) (by norm_num))
      (by norm_num)
  refine (Br.add ((B.const (-(4 / 5))).mul h1 (by norm_num))).congr fun x => ?_
  unfold w W1
  rw [if_pos rfl]; ring

lemma Bp : B (-(1 / 2)) p :=
  (B.const _).mul ((Bx 0).mul (((B.const 11).add ((B.const 14).mul (Bsi.mono (n := 0) (by norm_num))
    (by norm_num))).mul Bbi (l := -1) (by norm_num)) (l := -(1 / 2)) (by norm_num)) (by norm_num)

lemma Bdw (j : Fin 3) : B (-(9 / 10)) (pd j w) := by
  have h (c : ℝ) (i : Fin 3) : B (-(9 / 10)) (fun x => c * (x i * (r x * (s x)⁻¹))) :=
    (B.const c).mul ((Bx i).mul (Br.mul Bsi (l := -(7 / 5)) (by norm_num)) (l := -(9 / 10))
      (by norm_num)) (by norm_num)
  have h0 : B 0 (fun x => x 0 * (x 0 * (s x)⁻¹)) :=
    (Bx 0).mul ((Bx 0).mul Bsi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  refine (((h (-(4 / 5)) j).add (h (if 0 = j then -(8 / 5) else 0) 0)).add
    (h0.mul (h (56 / 25) j) (by norm_num))).congr fun x => ?_
  rw [show w = W1 0 from rfl, (hW2 0 j).pd_eq (cW1 0)]
  fin_cases j <;> simp <;> ring

lemma Bdp (j : Fin 3) : B (-1) (pd j p) := by
  have h1 : B 0 (fun x => 11 + 14 * (s x)⁻¹) :=
    (B.const 11).add ((B.const 14).mul (Bsi.mono (n := 0) (by norm_num)) (by norm_num))
  have h2 : B 0 (fun x => x 0 * (x j * (s x)⁻¹)) :=
    (Bx 0).mul ((Bx j).mul Bsi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  have h3 : B 0 (fun x => x 0 * (x j * (b x)⁻¹)) :=
    (Bx 0).mul ((Bx j).mul Bbi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  refine ((((B.const (if 0 = j then 4 / 5 else 0)).mul (h1.mul Bbi le_rfl) (by norm_num)).add
    ((B.const (-(112 / 5))).mul (h2.mul (Bsi.mul (Bbi.mono (n := 0) (by norm_num)) le_rfl) le_rfl)
      (by norm_num))).add ((B.const (if 0 = j then -(8 / 5) else -8)).mul (h3.mul (h1.mul Bbi le_rfl)
      le_rfl) (by norm_num))).congr fun x => ?_
  rw [(hp j).pd_eq cp]
  fin_cases j <;> simp <;> ring

lemma BP (i : Fin 3) (hi : i ≠ 0) : B (-1) (pd i (pd i P)) := by
  have hq := Bxg i hi
  have hqq : B 0 (fun x => x i * (g x)⁻¹ * (x i * (g x)⁻¹)) := hq.mul hq (by norm_num)
  have hX : B 0 (fun x => x 0 * (x 0 * (s x)⁻¹)) :=
    (Bx 0).mul ((Bx 0).mul Bsi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  have hY : B 0 (fun x => x i * (x i * (b x)⁻¹)) :=
    (Bx i).mul ((Bx i).mul Bbi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  have hZ : B 0 (fun x => x i * (x i * (s x)⁻¹)) :=
    (Bx i).mul ((Bx i).mul Bsi (l := -(1 / 2)) (by norm_num)) (by norm_num)
  have hXb : B (-1) (fun x => x 0 * (x 0 * (s x)⁻¹) * (b x)⁻¹) := hX.mul Bbi (by norm_num)
  have hgX : B (-1) (fun x => (g x)⁻¹ * (x 0 * (x 0 * (s x)⁻¹) * (b x)⁻¹)) := Bgi.mul hXb (by norm_num)
  have m {k} (c : ℝ) (h : B (-1) k) : B (-1) (fun x => c * k x) := (B.const c).mul h (by norm_num)
  refine (((((((((m 44 Bbi).add (m (-440) (hY.mul Bbi (by norm_num)))).add
    (m (14 / 5) (Bgi.mul BgD (by norm_num)))).add
    (m (-(56 / 5)) (hqq.mul BgD (by norm_num)))).add
    (m 28 (hqq.mul Bbi (by norm_num)))).add
    (m (-(28 / 5)) (hqq.mul Bsi (by norm_num)))).add
    (m (112 / 5) (hqq.mul hXb (by norm_num)))).add
    (m (-(56 / 5)) hgX)).add
    ((m 112 (hY.mul hgX (by norm_num))).add
      (m (112 / 5) (hZ.mul hgX (by norm_num))))).congr fun x => ?_
  have hc : ContDiff ℝ ∞ (P1 i) := pdP i hi ▸ cpd cP i
  have e : pd i (P1 i) = _ := (hP1 i i).pd_eq hc
  rw [pdP i hi, e]
  simp [hi, hi.symm, D]
  ring

lemma BlapP : B (-1) (lap P) := by
  refine (((Bdp 0).add (BP 1 (by decide))).add (BP 2 (by decide))).congr fun x => ?_
  simp [lap, Fin.sum_univ_three, pdP0]

lemma Bf : B (-(4 / 5)) f :=
  ((B.const _).mul BlapP (by norm_num)).add ((B.const _).mul
    ((Bp.mul Bp (l := -(4 / 5)) (by norm_num)).add (Bw.mul Bw (by norm_num))) (by norm_num))

lemma s_eq (x : E3) : s x = 1 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [s, Fin.sum_univ_three]; ring

lemma B.memLp {m k} (h : B m k) (hc : Continuous k) (q : ℕ) (hq : q ≠ 0) (hm : 3 < -2 * (m * q)) :
    MemLp k q volume := by
  obtain ⟨C, h0, h⟩ := h
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by exact_mod_cast hq) (by simp)]
  have hi : Integrable (fun x : E3 => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(-2 * (m * q)) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hm)
  refine (hi.const_mul (C ^ q)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hc.norm.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable
  · have hs := s_pos x
    rw [← s_eq, show -(-2 * (m * (q : ℝ))) / 2 = m * q by ring, Real.rpow_mul hs.le, Real.rpow_natCast,
      ← mul_pow, Real.norm_of_nonneg (by positivity)]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) q

lemma B.decay {m k} (h : B m k) (hm : m < 0) : Tendsto k (cocompact E3) (𝓝 0) := by
  obtain ⟨C, h0, h⟩ := h
  have h1 : Tendsto s (cocompact E3) atTop := by
    have : s = fun x => 1 + ‖x‖ ^ 2 := funext s_eq
    rw [this]
    exact tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  have h2 : Tendsto (fun x => C * s x ^ m) (cocompact E3) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (neg_pos.2 hm)).comp h1).const_mul C
    simpa using this
  exact squeeze_zero_norm h h2

lemma sol (e : ℝ) (he : e * e = 1) : IsSolution f (u e) := by
  have Bu : B (-(2 / 5)) (u e) := ((B.const _).mul Bp (by norm_num)).add ((B.const _).mul Bw (by norm_num))
  refine ⟨cu e, ?_, fun i => ?_, Bu.decay (by norm_num), eqn e he⟩
  · exact_mod_cast Bu.memLp (cu e).continuous 6 (by norm_num) (by norm_num)
  · have : B (-(9 / 10)) (pd i (u e)) := by
      rw [pdu]
      exact ((B.const _).mul (Bdp i) (by norm_num)).add ((B.const _).mul (Bdw i) (by norm_num))
    exact_mod_cast this.memLp (cpd (cu e) i).continuous 2 (by norm_num) (by norm_num)

end NU455463

open NU455463 in
theorem OMA.solution : type_of% @OMA.S_mo_455463_c2.main := by
  refine ⟨f, u 1, u (-1), cf, ?_, sol 1 (by norm_num), sol (-1) (by norm_num), fun h => ?_⟩
  · exact_mod_cast Bf.memLp cf.continuous 2 (by norm_num) (by norm_num)
  · have h0 := congrFun h 0
    have h1 : w 0 = 1 := by simp [w, W1, r, s]
    simp only [u, h1] at h0
    linarith
