import OMAStatements.S_mo_297758_c2

open OMA.S_mo_297758_c2 Matrix Real
open scoped Matrix ComplexConjugate
noncomputable section
namespace Step

abbrev G := ↥(specialUnitaryGroup (Fin 2) ℂ)

def z (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
lemma z_add (t s : ℝ) : z (t+s) = z t * z s := by
  simp [z, add_mul, Complex.exp_add]
@[simp] lemma z_zero : z 0 = 1 := by simp [z]
@[simp] lemma z_norm (t : ℝ) : ‖z t‖ = 1 := by simp [z]
@[simp] lemma z_conj (t : ℝ) : conj (z t) = z (-t) := by
  simp [z, ← Complex.exp_conj]
@[simp] lemma zz (t : ℝ) : z t * z (-t) = 1 := by rw [← z_add]; simp

def D (t : ℝ) : G := ⟨!![z t, 0; 0, z (-t)], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        show z (-t) * z t = 1 by rw [mul_comm, zz]]
  · simp [det_fin_two]⟩

lemma rot_add (t s : ℝ) : rot t * rot s = rot (t+s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two,
    cos_add, sin_add] <;> ring

@[simp] lemma rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

def R (u : ℝ) : G := ⟨rot u, by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · have h : star (rot u) = rot (-u) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [h, rot_add, add_neg_cancel, rot_zero]
  · simp [rot, det_fin_two]
    exact_mod_cast (by nlinarith [sin_sq_add_cos_sq u] : cos u * cos u + sin u * sin u = 1)⟩

lemma R_add (t s : ℝ) : R t * R s = R (t+s) := Subtype.ext (rot_add t s)
@[simp] lemma R_zero : R 0 = 1 := Subtype.ext rot_zero
@[simp] lemma R_inv (t : ℝ) : (R t)⁻¹ = R (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [R_add, add_neg_cancel, R_zero]

lemma D_add (t s : ℝ) : D t * D s = D (t+s) := by
  apply Subtype.ext
  change (D t).val * (D s).val = (D (t+s)).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, z_add, mul_comm]
@[simp] lemma D_zero : D 0 = 1 := by
  apply Subtype.ext
  change (D 0).val = (1 : M)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

lemma expX (t : ℝ) : NormedSpace.exp (t • X) = (D t).val := by
  have hx : t • X = diagonal ![(t : ℂ) * Complex.I, ↑(-t) * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Complex.real_smul]
  rw [hx, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, z]

lemma val_mul (g h : G) : (g*h).val = g.val * h.val := rfl
def a (g : G) := g.val 0 0
def b (g : G) := g.val 0 1

lemma entries (g : G) : g.val 1 0 = -conj (b g) ∧ g.val 1 1 = conj (a g) := by
  have h : g.val.adjugate = star g.val := by
    have h₁ := mul_adjugate g.val
    rw [(mem_specialUnitaryGroup_iff.mp g.prop).2, one_smul] at h₁
    exact left_inv_eq_right_inv g.prop.1.1 h₁ |>.symm
  rw [adjugate_fin_two] at h
  have h₁ := congrArg (fun m : M => m 1 0) h
  have h₂ := congrArg (fun m : M => m 0 0) h
  simp at h₁ h₂
  exact ⟨neg_eq_iff_eq_neg.mp h₁, h₂⟩

lemma row_ext {g h : G} (ha : a g = a h) (hb : b g = b h) : g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact (entries g).1.trans (by rw [hb]; exact (entries h).1.symm)
  · exact (entries g).2.trans (by rw [ha]; exact (entries h).2.symm)

lemma norm_row (g : G) : ‖a g‖ ^ 2 + ‖b g‖ ^ 2 = 1 := by
  have h := (mem_specialUnitaryGroup_iff.mp g.prop).2
  rw [det_fin_two, (entries g).1, (entries g).2] at h
  change a g * conj (a g) - b g * -conj (b g) = 1 at h
  rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma phases {g h : G} (he : ‖a g‖ = ‖a h‖) :
    ∃ l r, g = D l * h * D r := by
  have hb : ‖b g‖ = ‖b h‖ := by
    have h1 := norm_row g; rw [he] at h1; nlinarith [h1, norm_row h, norm_nonneg (b g), norm_nonneg (b h)]
  have ph (v w : ℂ) (hw : ‖v‖ = ‖w‖) : z (v.arg - w.arg) * w = v := by
    have hv : ↑‖v‖ * z v.arg = v := Complex.norm_mul_exp_arg_mul_I v
    have hw' : ↑‖v‖ * z w.arg = w := by rw [hw]; exact Complex.norm_mul_exp_arg_mul_I w
    calc
      _ = ↑‖v‖ * (z (v.arg - w.arg) * z w.arg) := by rw [← mul_assoc, mul_comm (↑‖v‖ : ℂ), mul_assoc, hw']
      _ = v := by rw [← z_add, sub_add_cancel, hv]
  let p := (a g).arg - (a h).arg
  let q := (b g).arg - (b h).arg
  let l := (p+q)/2
  let r := (p-q)/2
  refine ⟨l, r, row_ext ?_ ?_⟩
  · calc
      a g = z (l+r) * a h := by rw [show l+r = p by unfold l r; ring]; exact (ph _ _ he).symm
      _ = _ := by rw [z_add]; simp only [a, val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]; ring
  · calc
      b g = z (l + -r) * b h := by rw [show l + -r = q by unfold l r; ring]; exact (ph _ _ hb).symm
      _ = _ := by rw [z_add]; simp only [b, val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]; ring

def ang (g : G) := arccos ‖a g‖
lemma ang_nn (g : G) : 0 ≤ ang g := arccos_nonneg _
lemma ang_le (g : G) : ang g ≤ π/2 := arccos_le_pi_div_two.mpr (norm_nonneg _)
lemma ang_cos (g : G) : cos (ang g) = ‖a g‖ :=
  cos_arccos (by linarith [norm_nonneg (a g)]) (by nlinarith [norm_row g, sq_nonneg ‖b g‖])
lemma ang_sin (g : G) : sin (ang g) = ‖b g‖ := by
  unfold ang
  rw [sin_arccos, show 1 - ‖a g‖^2 = ‖b g‖^2 by linarith [norm_row g],
    Real.sqrt_sq (norm_nonneg _)]
lemma a_R (t : ℝ) : a (R t) = ↑(cos t) := rfl
lemma norm_R {t : ℝ} (ht : |t| ≤ π/2) : ‖a (R t)‖ = cos |t| := by
  rw [a_R, Complex.norm_real, Real.norm_eq_abs, cos_abs, abs_of_nonneg]
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp ht).1]) (abs_le.mp ht).2
lemma ang_R {t : ℝ} (ht : |t| ≤ π/2) : ang (R t) = |t| := by
  unfold ang
  rw [norm_R ht, arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]


lemma norm_left (t : ℝ) (g : G) : ‖a (D t * g)‖ = ‖a g‖ := by
  simp only [a, val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [D]
lemma norm_right (t : ℝ) (g : G) : ‖a (g * D t)‖ = ‖a g‖ := by
  simp only [a, val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [D]

lemma triangle (g h : G) : ang (g*h) ≤ ang g + ang h := by
  have e : a (g*h) = a g * a h - b g * conj (b h) := by
    simp only [a, b, val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [(entries h).1, mul_neg, ← sub_eq_add_neg]; rfl
  have hc : cos (ang g + ang h) ≤ cos (ang (g*h)) := by
    rw [cos_add, ang_cos, ang_cos, ang_sin, ang_sin, ang_cos, e]
    simpa only [norm_mul, Complex.norm_conj] using
      norm_sub_norm_le (a g * a h) (b g * conj (b h))
  by_contra! hlt
  exact (cos_lt_cos_of_nonneg_of_le_pi_div_two
    (add_nonneg (ang_nn g) (ang_nn h)) (ang_le _) hlt).not_ge hc

/- Moving to the eigenbasis of the last factor gives k changes of basis
   for k+1 exponentials. The free diagonal factors adjust both phases. -/
def chain : ℕ → ℝ → G → Prop
  | 0, _, g => ∃ t, g = D t
  | n+1, u, g => ∃ t h, chain n (-u) h ∧ g = D t * R u * h

lemma chain_phase {n : ℕ} {u : ℝ} {g : G} (hg : chain n u g) (l r : ℝ) :
    chain n u (D l * g * D r) := by
  induction n generalizing u g l with
  | zero =>
    obtain ⟨t, rfl⟩ := hg
    exact ⟨l+t+r, by rw [D_add, D_add]⟩
  | succ n ih =>
    obtain ⟨t,h,hh,rfl⟩ := hg
    refine ⟨l+t, D 0 * h * D r, ih hh 0, ?_⟩
    rw [D_zero, one_mul, ← D_add]
    simp only [mul_assoc]

lemma transfer {n : ℕ} {u : ℝ} {g h : G} (hh : chain n u h) (he : ang g = ang h) :
    chain n u g := by
  obtain ⟨l,r,rfl⟩ := phases (g := g) (h := h) (by rw [← ang_cos, ← ang_cos, he])
  exact chain_phase hh l r

lemma lower {n : ℕ} {u : ℝ} (hu : |u| ≤ π/4) {g : G} (hg : chain n u g) :
    ang g ≤ n * |u| := by
  induction n generalizing u g with
  | zero =>
    obtain ⟨t,rfl⟩ := hg
    simp [ang, a, D]
  | succ n ih =>
    obtain ⟨t,h,hh,rfl⟩ := hg
    have ht : ang (D t * R u) = |u| := by
      unfold ang
      rw [norm_left]
      exact ang_R (by linarith [pi_pos])
    have hi := ih (by simpa using hu) hh
    rw [abs_neg] at hi
    rw [Nat.cast_succ]
    linarith [triangle (D t * R u) h]

lemma flipR (u : ℝ) : D (π/2) * R (-u) = R u * D (π/2) := by
  have hp : z (π/2) = Complex.I := by
    simp [z]
  have hm : z (-(π/2)) = -Complex.I := by rw [← z_conj, hp, Complex.conj_I]
  apply Subtype.ext
  simp only [val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, R, rot, Matrix.mul_apply, Fin.sum_univ_two, hp, hm] <;> ring

lemma two {u : ℝ} (hu : |u| ≤ π/4) {g : G} (hg : ang g ≤ 2 * |u|) :
    chain 2 u g := by
  let f (t : ℝ) := ‖a (R u * D t * R (-u))‖
  have hf : Continuous f := by
    unfold f a
    simp only [val_mul, Matrix.mul_apply, Fin.sum_univ_two, D,
      z]
    fun_prop
  have h0 : f 0 = 1 := by
    unfold f
    rw [D_zero, mul_one, R_add, add_neg_cancel, a_R]
    simp
  have hp : f (π/2) = cos (2 * |u|) := by
    unfold f
    rw [mul_assoc, flipR, ← mul_assoc, norm_right, R_add,
        norm_R (by rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith),
        ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi : ‖a g‖ ∈ Set.Icc (f (π/2)) (f 0) := by
    rw [h0, hp, ← ang_cos]
    exact ⟨cos_le_cos_of_nonneg_of_le_pi (ang_nn _) (by linarith [pi_pos]) hg, cos_le_one _⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ π/2) hf.continuousOn hi
  apply transfer (h := R u * D t * R (-u)) _ (congrArg arccos ht.symm)
  refine ⟨0, D t * R (-u) * D 0, ⟨t, D 0, ⟨0,rfl⟩,rfl⟩, ?_⟩
  simp [mul_assoc]


lemma upper {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : |u| ≤ π/4) {g : G}
    (hg : ang g ≤ n * |u|) : chain n u g := by
  induction n, hn using Nat.le_induction generalizing u g with
  | base => exact two hu (by simpa using hg)
  | succ n hn ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hg
    have hnu : |u| ≤ n * |u| := le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))
    obtain ⟨t,ht,hs⟩ : ∃ t : ℝ, |t| = ang g ∧ |t-u| ≤ n * |u| := by
      have h0 := ang_nn g
      rcases le_total 0 u with h|h
      · refine ⟨ang g, abs_of_nonneg h0, ?_⟩
        rw [abs_of_nonneg h] at hg hnu ⊢
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine ⟨-ang g, by rw [abs_neg, abs_of_nonneg h0], ?_⟩
        rw [abs_of_nonpos h] at hg hnu ⊢
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have prev : chain n (-u) (R (t-u)) := by
      apply ih (by simpa using hu)
      rw [abs_neg]
      by_cases h : n * |u| ≤ π/2
      · rwa [ang_R (hs.trans h)]
      · exact (ang_le _).trans (le_of_not_ge h)
    apply transfer (h := R t)
    · refine ⟨0, R (t-u), prev, ?_⟩
      rw [D_zero, one_mul, R_add, add_sub_cancel]
    · rw [ang_R (ht.le.trans (ang_le g)), ht]

lemma full {u : ℝ} (hu : |u| ≤ π/4) (n : ℕ) :
    (∀ g : G, chain n u g) ↔ π/2 ≤ n * |u| := by
  constructor
  · intro hh
    have h := lower hu (hh (R (π/2)))
    rwa [ang_R (by rw [abs_of_pos (by positivity : (0:ℝ)<π/2)]),
      abs_of_pos (by positivity : (0:ℝ)<π/2)] at h
  · intro hh g
    have hn : 2 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num at hh <;> linarith [pi_pos]
    exact upper hn hu ((ang_le g).trans hh)

def axis (p : G) : M := p.val * X * (p⁻¹).val
lemma exp_axis (p : G) (t : ℝ) :
    NormedSpace.exp (t • axis p) = (p * D t * p⁻¹).val := by
  let U : Mˣ := ⟨p.val, (p⁻¹).val, congrArg Subtype.val (mul_inv_cancel p),
    congrArg Subtype.val (inv_mul_cancel p)⟩
  unfold axis
  rw [← smul_mul_assoc, ← mul_smul_comm]
  change NormedSpace.exp (U.val * (t • X) * (U⁻¹).val) = _
  rw [Matrix.exp_units_conj, expX]
  rfl

def lastBasis : ℕ → G → G → G
  | 0, p, _ => p
  | n+1, p, q => lastBasis n q p

lemma normalized (n : ℕ) (p q : G) (u : ℝ) (hp : p⁻¹ * q = R u) (g : M) :
    word (n+1) (axis p) (axis q) g ↔
    ∃ h : G, chain n u h ∧ g = (p * h * (lastBasis n p q)⁻¹).val := by
  induction n generalizing p q u g with
  | zero =>
    simp only [word, chain, lastBasis, exp_axis, exists_eq_left, mul_one]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨D t, ⟨t,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,rfl⟩
  | succ n ih =>
    have hq : q⁻¹ * p = R (-u) := by rw [← R_inv, ← hp, _root_.mul_inv_rev, inv_inv]
    have he (t : ℝ) (h : G) :
        (p * D t * p⁻¹).val * (q * h * (lastBasis n q p)⁻¹).val =
        (p * (D t * R u * h) * (lastBasis (n+1) p q)⁻¹).val := by
      rw [← val_mul, ← hp, lastBasis]
      simp only [mul_assoc]
    rw [word]
    constructor
    · rintro ⟨t,w,hw,rfl⟩
      obtain ⟨h,hh,rfl⟩ := (ih q p (-u) hq w).mp hw
      exact ⟨_, ⟨t,h,hh,rfl⟩, by rw [exp_axis, he]⟩
    · rintro ⟨_,⟨t,h,hh,rfl⟩,rfl⟩
      exact ⟨t,_, (ih q p (-u) hq _).mpr ⟨h,hh,rfl⟩, by rw [exp_axis, he]⟩

lemma cover_axes (n : ℕ) (p q : G) (u : ℝ) (hp : p⁻¹ * q = R u) (hu : |u| ≤ π/4) :
    covers (axis p) (axis q) (n+1) ↔ π/2 ≤ n * |u| := by
  rw [← full hu n]
  constructor
  · intro h g
    let w := p * g * (lastBasis n p q)⁻¹
    obtain ⟨v,hv,he⟩ := (normalized n p q u hp w.val).mp (h _ w.prop)
    have hw : p * g * (lastBasis n p q)⁻¹ = p * v * (lastBasis n p q)⁻¹ := Subtype.ext he
    rwa [mul_left_cancel (mul_right_cancel hw)]
  · intro h g hg
    let w : G := ⟨g,hg⟩
    apply (normalized n p q u hp g).mpr
    refine ⟨_, h (p⁻¹ * w * lastBasis n p q), ?_⟩
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]


lemma cover_formula {u : ℝ} (hu : 0 < u) (hu' : u ≤ π/4) (n : ℕ) :
    covers X (Y u) n ↔ π/2 ≤ ((n : ℝ)-1)*u := by
  cases n with
  | zero =>
    constructor
    · intro h
      have he : rot (π/2) = 1 := h _ (R (π/2)).prop
      have he' := congrArg (fun m : M => m 0 0) he
      simp [rot, -Complex.ofReal_cos] at he'
    · norm_num; intro h; linarith [pi_pos]
  | succ n =>
    have hx : axis 1 = X := by simp [axis]
    have hy : axis (R u) = Y u := by unfold axis; rw [R_inv]; rfl
    have he := cover_axes n 1 (R u) u (by simp) (by rwa [abs_of_pos hu])
    simpa [hx, hy, abs_of_pos hu] using he

def B : M := !![0, Complex.I; Complex.I, 0]
def C : M := !![0, 1; -1, 0]

lemma X_mem : inSu X := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · simp [X, trace, Fin.sum_univ_two]

lemma B_mem : inSu B := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · simp [B, trace, Fin.sum_univ_two]

lemma C_mem : inSu C := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  · simp [C, trace, Fin.sum_univ_two]

lemma span_su (L : Submodule ℝ M) (hx : X ∈ L) (hb : B ∈ L) (hc : C ∈ L)
    (Z : M) (hz : inSu Z) : Z ∈ L := by
  have h0 := congrArg (fun m : M => (m 0 0).re) hz.1
  have h1 := congrArg (fun m : M => m 1 0) hz.1
  simp at h0 h1
  have h2 := hz.2
  simp [trace, Fin.sum_univ_two] at h2
  have e : Z = (Z 0 0).im • X + (Z 0 1).im • B + (Z 0 1).re • C := by
    have e0 : (Z 0 0).re = 0 := by linarith
    have e1 : Z 1 0 = -conj (Z 0 1) := by rw [h1, neg_neg]
    have e2 : Z 1 1 = -Z 0 0 := by linear_combination h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, B, C, e1, e2, Complex.real_smul] <;>
      apply Complex.ext <;> simp [e0]
  rw [e]
  exact L.add_mem (L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hb)) (L.smul_mem _ hc)

lemma Y_eq (u : ℝ) : Y u = cos (2*u) • X - sin (2*u) • B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y, rot, X, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      two_mul, cos_add, sin_add] <;> ring

lemma gen {u : ℝ} (hu : 0 < u) (hu' : u ≤ π/4) : generates X (Y u) := by
  rw [Y_eq]
  refine ⟨X_mem, ⟨?_, ?_⟩, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      X_mem.1, B_mem.1, star_trivial, star_trivial, smul_neg, smul_neg, neg_sub']
  · rw [trace_sub, trace_smul, trace_smul, X_mem.2, B_mem.2, smul_zero, smul_zero, sub_zero]
  · intro L hl hx hy
    have hs : sin (2*u) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
    have hb : B ∈ L := by
      have h := L.sub_mem (L.smul_mem (cos (2*u)) hx) hy
      rw [sub_sub_cancel] at h
      simpa [smul_smul, hs] using L.smul_mem (sin (2*u))⁻¹ h
    have hc : C ∈ L := by
      have e : C = (-1/2 : ℝ) • (X * B - B * X) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [C, X, B, Complex.real_smul]; ring
      rw [e]
      exact L.smul_mem _ (hl _ hx _ hb)
    exact span_su L hx hb hc

lemma all_minima (m : ℕ) (hm : 2 ≤ m) :
    ∃ A B : M, generates A B ∧ IsLeast {n : ℕ | covers A B n} (m+1) := by
  let u := π / 2 / m
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hu : 0 < u := by unfold u; positivity
  have he : (m : ℝ) * u = π/2 := mul_div_cancel₀ _ hm0.ne'
  have hu' : u ≤ π/4 := by nlinarith
  refine ⟨X, Y u, gen hu hu', (cover_formula hu hu' _).mpr ?_, ?_⟩
  · rw [Nat.cast_succ, add_sub_cancel_right, he]
  · intro n hn
    have hi := (cover_formula hu hu' _).mp hn
    rw [← he] at hi
    have h : (m : ℝ) + 1 ≤ n := by linarith [le_of_mul_le_mul_right hi hu]
    exact_mod_cast h


lemma axis_mul (p q : G) : axis (p*q) = p.val * axis q * (p⁻¹).val := by
  simp only [axis, _root_.mul_inv_rev, val_mul, mul_assoc]

lemma axis_R (u : ℝ) : axis (R u) = Y u := by unfold axis; rw [R_inv]; rfl
lemma axis_D (t : ℝ) : axis (D t) = X := by
  have ht : (D t)⁻¹ = D (-t) := inv_eq_of_mul_eq_one_right (by rw [D_add, add_neg_cancel, D_zero])
  unfold axis
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, X]
  · linear_combination Complex.I * (zz t)
  · linear_combination Complex.I * (zz t)

lemma axis_B : axis (R (-(π/4)) * D (π/4)) = B := by
  rw [axis_mul, axis_D]
  change axis (R (-(π/4))) = _
  rw [axis_R, Y_eq, show 2 * -(π/4) = -(π/2) by ring]
  simp

lemma axis_C : axis (R (-(π/4)) * D (π/4) * R (π/4)) = C := by
  have hd : axis (D (π/4) * R (π/4)) = C := by
    rw [axis_mul, axis_R, Y_eq, show 2 * (π/4) = π/2 by ring, cos_pi_div_two,
        sin_pi_div_two, zero_smul, one_smul, zero_sub]
    have ht : (D (π/4))⁻¹ = D (-(π/4)) :=
      inv_eq_of_mul_eq_one_right (by rw [D_add, add_neg_cancel, D_zero])
    have hz : z (π/4) * z (π/4) = Complex.I := by
      rw [← z_add, show π/4 + π/4 = π/2 by ring]; simp [z]
    have hz' : z (-(π/4)) * z (-(π/4)) = -Complex.I := by
      rw [← z_conj, ← map_mul, hz, Complex.conj_I]
    rw [ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, B, C, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_right_comm, hz]; simp
    · rw [mul_right_comm, hz']; simp
  rw [mul_assoc, axis_mul, hd, R_inv, neg_neg]
  have hc (t : ℝ) : rot t * C = C * rot t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, C]
  change rot (-(π/4)) * C * rot (π/4) = C
  rw [hc, mul_assoc, rot_add, neg_add_cancel, rot_zero, mul_one]

lemma pauli : generates B C ∧ IsLeast {n : ℕ | covers B C n} 3 := by
  constructor
  · refine ⟨B_mem, C_mem, ?_⟩
    intro L hl hb hc
    have hx : X ∈ L := by
      have e : X = (-1/2 : ℝ) • (B * C - C * B) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C, X, B, Complex.real_smul] <;> ring
      rw [e]
      exact L.smul_mem _ (hl _ hb _ hc)
    exact span_su L hx hb hc
  · let p := R (-(π/4)) * D (π/4)
    have cov (n : ℕ) : covers B C (n+1) ↔ π/2 ≤ n * (π/4) := by
      have h := cover_axes n p (p * R (π/4)) (π/4) (inv_mul_cancel_left _ _)
        (by rw [abs_of_pos (by positivity : (0:ℝ)<π/4)])
      unfold p at h
      rwa [axis_B, axis_C, abs_of_pos (by positivity : (0:ℝ)<π/4)] at h
    refine ⟨(cov 2).mpr (by norm_num; linarith), ?_⟩
    intro n hn
    by_contra! h
    change covers B C n at hn
    interval_cases n
    · have he : rot (π/2) = 1 := hn _ (R (π/2)).prop
      have he' := congrArg (fun m : M => m 0 0) he
      simp [rot, -Complex.ofReal_cos] at he'
    · have := (cov 0).mp hn; norm_num at this; linarith [pi_pos]
    · have := (cov 1).mp hn; norm_num at this; linarith [pi_pos]

end Step

namespace General
open scoped Pointwise
open Set

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H]

omit [CompactSpace H] [T2Space H] in
lemma sigma_mul {S T : Set H} (hs : IsSigmaCompact S) (ht : IsSigmaCompact T) :
    IsSigmaCompact (S*T) := by
  obtain ⟨K,hK,rfl⟩ := hs
  obtain ⟨L,hL,rfl⟩ := ht
  rw [iUnion_mul]
  apply isSigmaCompact_iUnion
  intro i
  rw [mul_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun j => (hK i).mul (hL j)

lemma finite_power {T : Set H} (ht : 1 ∈ T) (hs : IsSigmaCompact T)
    (hg : ∀ x : H, ∃ n : ℕ, x ∈ T^n) : ∃ k : ℕ, T^k = univ := by
  have sc (n : ℕ) : IsSigmaCompact (T^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact (isCompact_singleton (x := (1:H))).isSigmaCompact
    | succ n ih => rw [pow_succ]; exact sigma_mul ih hs
  choose K hc he using sc
  have cov : ⋃ p : ℕ × ℕ, K p.1 p.2 = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨n,hx⟩ := hg x
    rw [← he n] at hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(n,m),hm⟩
  obtain ⟨⟨i,j⟩,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun p : ℕ × ℕ => (hc p.1 p.2).isClosed) cov
  have hy' : y ∈ interior (T^i) := by
    rw [← he i]
    exact interior_mono (subset_iUnion (K i) j) hy
  have cover : (univ : Set H) ⊆ ⋃ n : ℕ, interior (T^n) := by
    intro x _
    obtain ⟨n,hn⟩ := hg (x * y⁻¹)
    refine mem_iUnion.mpr ⟨n+i, ?_⟩
    rw [pow_add]
    apply subset_interior_mul_right
    exact mem_mul.mpr ⟨_,hn,_,hy',inv_mul_cancel_right x y⟩
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover _ (fun _ => isOpen_interior) cover
    (fun i j => ⟨max i j, interior_mono (pow_subset_pow_right ht (le_max_left i j)),
      interior_mono (pow_subset_pow_right ht (le_max_right i j))⟩)
  exact ⟨k, univ_subset_iff.mp (hk.trans interior_subset)⟩

variable {A B : ℝ → H}
omit [IsTopologicalGroup H] [CompactSpace H] [T2Space H] in
lemma inv_range (ha : flow A) {x : H} (hx : x ∈ range A) : x⁻¹ ∈ range A := by
  obtain ⟨s,rfl⟩ := hx
  exact ⟨-s, (inv_eq_of_mul_eq_one_right (by rw [← ha.2.2, add_neg_cancel, ha.2.1])).symm⟩

omit [IsTopologicalGroup H] [CompactSpace H] [T2Space H] in
lemma generated (ha : flow A) (hb : flow B)
    (h : Subgroup.closure (range A ∪ range B) = ⊤) (x : H) :
    ∃ n : ℕ, x ∈ (range A * range B)^n := by
  have hx : x ∈ Subgroup.closure (range A ∪ range B) := by rw [h]; trivial
  have sub : range A ∪ range B ⊆ range A * range B :=
    union_subset (subset_mul_left _ ⟨0,hb.2.1⟩) (subset_mul_right _ ⟨0,ha.2.1⟩)
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨0, by simp⟩
  | mul_left x hx y _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by rw [pow_succ']; exact mul_mem_mul (sub hx) hn⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨n,hn⟩ := ih
    have hi : x⁻¹ ∈ range A ∪ range B :=
      hx.imp (fun h => inv_range ha h) (fun h => inv_range hb h)
    exact ⟨n+1, by rw [pow_succ']; exact mul_mem_mul (sub hi) hn⟩

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] in
lemma even_stage (n : ℕ) (A B : ℝ → H) :
    products (2*n) A B = (range A * range B)^n := by
  induction n with
  | zero => simp [products]
  | succ n ih =>
    rw [Nat.mul_succ, products, products, ih, ← mul_assoc, pow_succ']

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] in
lemma odd_stage (n : ℕ) (A B : ℝ → H) :
    products (2*n+1) A B = (range A * range B)^n * range A := by
  induction n with
  | zero => simp [products]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, products, products, ih, ← mul_assoc,
      ← mul_assoc, ← pow_succ']

omit [IsTopologicalGroup H] [CompactSpace H] [T2Space H] in
lemma stages_mono (ha : flow A) (hb : flow B) : Monotone (fun n => products n A B) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing A B with
  | zero =>
    simp only [products, mul_one]
    exact singleton_subset_iff.mpr ⟨0,ha.2.1⟩
  | succ n ih =>
    change range A * products n B A ⊆ range A * products (n+1) B A
    exact mul_subset_mul_left (ih hb ha)


open Classical in
lemma minimum (ha : flow A) (hb : flow B)
    (h : Subgroup.closure (range A ∪ range B) = ⊤) :
    let T := range A * range B
    ∃ k : ℕ, IsLeast {j : ℕ | T ^ j = T ^ (j+1)} k ∧
      IsLeast {n : ℕ | products n A B = univ}
        (if T ^ (k-1) * range A = T ^ k then 2*k-1 else 2*k) := by
  let T := range A * range B
  have ht : 1 ∈ T := mem_mul.mpr ⟨_,⟨0,rfl⟩,_,⟨0,rfl⟩,by rw [ha.2.1,hb.2.1,one_mul]⟩
  have ex : ∃ k : ℕ, T^k = univ :=
    finite_power ht (sigma_mul (isSigmaCompact_range ha.1) (isSigmaCompact_range hb.1))
      (generated ha hb h)
  let k := Nat.find ex
  have hk : T^k = univ := Nat.find_spec ex
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · change T^k = T^(k+1)
    rw [pow_succ, hk, univ_mul_of_one_mem ht]
  · intro j hj
    change T^j = T^(j+1) at hj
    apply Nat.find_min' ex
    have sub (n : ℕ) : T^n ⊆ T^j := by
      induction n with
      | zero => exact pow_subset_pow_right ht (Nat.zero_le j)
      | succ n ih =>
        rw [pow_succ]
        exact (mul_subset_mul_right ih).trans (by rw [← pow_succ, ← hj])
    exact univ_subset_iff.mp (hk ▸ sub k : univ ⊆ T^j)
  · have even : products (2*k) A B = univ := (even_stage k A B).trans hk
    have lower (n : ℕ) (hn : products n A B = univ) : 2*k-1 ≤ n := by
      by_contra! hlt
      have he : products (2*(k-1)) A B = univ := by
        apply univ_subset_iff.mp
        rw [← hn]
        exact stages_mono ha hb (by omega)
      rw [even_stage] at he
      have : k ≤ k-1 := Nat.find_min' ex he
      omega
    by_cases hz : k = 0
    · rw [hz] at even ⊢
      simp only [Nat.mul_zero, Nat.zero_sub, ite_self]
      exact ⟨even, fun _ _ => Nat.zero_le _⟩
    have odd : products (2*k-1) A B = T^(k-1) * range A := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega, odd_stage]
    change IsLeast _ (if T ^ (k-1) * range A = T ^ k then 2*k-1 else 2*k)
    split
    next he => exact ⟨odd.trans (he.trans hk), fun n hn => lower n hn⟩
    next he =>
        refine ⟨even, ?_⟩
        intro n hn
        have hl := lower n hn
        by_contra! hn'
        have en : 2*k-1 = n := by omega
        apply he
        rw [← odd, en, hk]
        exact hn

end General

theorem OMA.solution : type_of% @OMA.S_mo_297758_c2.main := by
  refine ⟨?_, fun _ hu hu' => ⟨Step.gen hu hu', Step.cover_formula hu hu'⟩,
    Step.all_minima, Step.pauli⟩
  intro H _ _ _ _ _ A B ha hb hg
  exact General.minimum ha hb hg

end

