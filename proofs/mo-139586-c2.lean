import OMAStatements.S_mo_139586_c2

open Polynomial OMA.S_mo_139586_c2

namespace ChebSurface
open Polynomial.Chebyshev
noncomputable section

lemma degP (d : ℕ) : (P d).natDegree = d := by
  simp [P, natDegree_T]

lemma binary_scale (d : ℕ) (r x w : ℂ) :
    binary d (r*x) (r*w) = r^d * binary d x w := by
  unfold binary
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ d := Finset.mem_range_succ_iff.mp hi
  rw [mul_pow, mul_pow]
  calc
    _ = (r^i * r^(d-i)) * ((P d).coeff i * x^i * w^(d-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

lemma scale (d : ℕ) (r x y z w : ℂ) :
    F d (r*x) (r*y) (r*z) (r*w) = r^d * F d x y z w := by
  simp only [F, binary_scale, mul_pow]
  ring

lemma binary_zero (d : ℕ) (x : ℂ) : binary d x 0 = (P d).leadingCoeff * x^d := by
  unfold binary
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [Polynomial.leadingCoeff, degP]
  · intro i hi
    rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

lemma infinity {d : ℕ} (hd : 0 < d) (x y z : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ¬ singularSlice d x y z 0 := by
  have hp : P d ≠ 0 := by
    intro h
    have := degP d
    rw [h, natDegree_zero] at this
    omega
  have h (t : ℂ) (ht : t ≠ 0) :
      (P d).leadingCoeff * ((d : ℂ) * t ^ (d-1)) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ ht))
  rintro ⟨_, hx, hy, hz⟩
  simp only [F, binary_zero, deriv_add_const, deriv_const_add,
    deriv_const_mul_field, deriv_pow_field] at hx hy hz
  rcases hne with h1 | h2 | h3
  · exact h x h1 hx
  · exact h y h2 hy
  · exact h z h3 hz

lemma binary_one (d : ℕ) (x : ℂ) : binary d x 1 = (P d).eval x := by
  simp [binary, eval_eq_sum_range, degP]

lemma affine (d : ℕ) (x y z : ℂ) :
    F d x y z 1 = (P d).eval x + (P d).eval y + (P d).eval z +
      (if d = 2 then 3 else 1) := by
  simp [F, binary_one]

lemma jac (d : ℕ) (x y z : ℂ) :
    singularSlice d x y z 1 ↔
      (P d).eval x + (P d).eval y + (P d).eval z + (if d = 2 then 3 else 1) = 0 ∧
      (P d).derivative.eval x = 0 ∧ (P d).derivative.eval y = 0 ∧
      (P d).derivative.eval z = 0 := by
  simp only [singularSlice, affine, deriv_add_const, deriv_const_add, Polynomial.deriv]

lemma sqrt_sq (x : ℂ) : (x ^ (2 : ℂ)⁻¹) ^ (2 : ℕ) = x := by
  rw [← Complex.cpow_mul_nat]
  norm_num

/-- 在临界点提出二重因子，将剩余因子在中心处的值归一化为 1，
从而平方根的主支在中心附近全纯。 -/
lemma normal (p : ℂ[X]) (a : ℂ) (h : p.derivative.eval a = 0)
    (h2 : p.derivative.derivative.eval a ≠ 0) :
    ∃ u, coord a u ∧ ∀ x, u x ^ 2 = p.eval x - p.eval a := by
  have hd : X - Polynomial.C a ∣ p - Polynomial.C (p.eval a) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨l, hl⟩ := hd
  have dl := congrArg (fun f : ℂ[X] => f.derivative.eval a) hl
  simp [derivative_mul, h] at dl
  have hd' : X - Polynomial.C a ∣ l := dvd_iff_isRoot.mpr dl.symm
  obtain ⟨q, hq⟩ := hd'
  rw [hq] at hl
  have dd := congrArg (fun f : ℂ[X] => f.derivative.derivative.eval a) hl
  simp [derivative_mul] at dd
  have hn : q.eval a ≠ 0 := by
    intro he
    apply h2
    simpa [he] using dd
  let b := q.eval a ^ (2 : ℂ)⁻¹
  have hb : b^2 = q.eval a := sqrt_sq _
  have hbn : b ≠ 0 := by
    intro e
    apply hn
    rw [← hb, e]
    norm_num
  let g : ℂ → ℂ := fun x => (q.eval x / q.eval a) ^ (2 : ℂ)⁻¹
  have hg : AnalyticAt ℂ g a := by
    have ha : AnalyticAt ℂ (fun x => q.eval x / q.eval a) a :=
      (q.differentiable.analyticAt a).div analyticAt_const hn
    exact ha.cpow analyticAt_const (by simp [hn])
  have hu : AnalyticAt ℂ (fun x => (x - a) * (b * g x)) a :=
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_const.mul hg)
  refine ⟨fun x => (x - a) * (b * g x), ⟨hu, by simp, ?_⟩, ?_⟩
  · have hdif : DifferentiableAt ℂ (fun x => b * g x) a :=
      hg.differentiableAt.const_mul b
    have hlin : DifferentiableAt ℂ (fun x => x - a) a := differentiableAt_id.sub_const a
    rw [deriv_fun_mul hlin hdif]
    simp [g, hn, hbn]
  · intro x
    have he := congrArg (fun f : ℂ[X] => f.eval x) hl
    simp only [eval_sub, eval_C, eval_mul, eval_X] at he
    rw [he, mul_pow, mul_pow, hb, show g x ^ 2 = q.eval x / q.eval a from sqrt_sq _]
    field_simp

lemma simple {d : ℕ} (hd : 0 < d) {a : ℂ} (ha : (P d).derivative.eval a = 0)
    (hv : (P d).eval a ≠ 0) : (P d).derivative.derivative.eval a ≠ 0 := by
  have he := congrArg (fun f : ℂ[X] => f.eval a)
    (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℂ) d)
  change ((1 - X ^ 2) * (P d).derivative.derivative).eval a =
    (X * (P d).derivative - ((d : ℤ) : ℂ[X]) ^ 2 * P d).eval a at he
  intro h
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [ha, h, hn, hv] at he

lemma extremum {d k : ℕ} (hk : 0 < k) (hlt : k < d) :
    (P d).derivative.eval (node d k : ℂ) = 0 ∧
    (P d).eval (node d k : ℂ) = (-1)^k := by
  have hr := (isLocalExtr_T_real (by omega : d ≠ 0) hk hlt).deriv_eq_zero
  rw [Polynomial.deriv] at hr
  change (T ℝ d).derivative.eval (node d k) = 0 at hr
  have hv := eval_T_real_node (n := d) (i := k) (Finset.mem_Iic.mpr hlt.le)
  unfold P
  rw [← map_T Complex.ofRealHom (d : ℤ), derivative_map]
  change (Polynomial.map Complex.ofRealHom (T ℝ d).derivative).eval
      (Complex.ofRealHom (node d k)) = 0 ∧
    (Polynomial.map Complex.ofRealHom (T ℝ d)).eval (Complex.ofRealHom (node d k)) = _
  rw [eval_map_apply, eval_map_apply, hr, hv]
  simp

def level (d j n : ℕ) : Finset ℂ :=
  (Finset.range n).image (fun i => (node d (2*i+j) : ℂ))

lemma level_spec {d j n : ℕ} (hj : 0 < j) (hi : ∀ i < n, 2*i+j < d) :
    (level d j n).card = n ∧
    ∀ x ∈ level d j n, (P d).derivative.eval x = 0 ∧ (P d).eval x = (-1)^j := by
  constructor
  · unfold level
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i h₁ k h₂ he
    have hi' := hi i (Finset.mem_range.mp h₁)
    have hk' := hi k (Finset.mem_range.mp h₂)
    have he' : node d (2*i+j) = node d (2*k+j) := Complex.ofReal_injective he
    rcases lt_trichotomy i k with h | h | h
    · exact False.elim ((node_lt hk'.le (show 2*i+j < 2*k+j by omega)).ne he'.symm)
    · exact h
    · exact False.elim ((node_lt hi'.le (show 2*k+j < 2*i+j by omega)).ne he')
  · intro x hx
    obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb⟩ := extremum (by omega : 0 < 2*i+j) (hi i (Finset.mem_range.mp h))
    refine ⟨ha, ?_⟩
    rw [hb, pow_add, pow_mul]
    norm_num

lemma partition {d : ℕ} (hd : 0 < d) :
    ∃ A B : Finset ℂ, A.card = d/2 ∧ B.card = (d-1)/2 ∧ Disjoint A B ∧
      (∀ x ∈ A, (P d).eval x = -1) ∧ (∀ x ∈ B, (P d).eval x = 1) ∧
      (∀ x : ℂ, (P d).derivative.eval x = 0 ↔ x ∈ A ∨ x ∈ B) := by
  let A := level d 1 (d/2)
  let B := level d 2 ((d-1)/2)
  obtain ⟨ca, ha⟩ := level_spec (d := d) (j := 1) (n := d/2) (by decide) (by intros; omega)
  obtain ⟨cb, hb⟩ := level_spec (d := d) (j := 2) (n := (d-1)/2) (by decide) (by intros; omega)
  have va : ∀ x ∈ A, (P d).eval x = -1 := fun x h => by simpa using (ha x h).2
  have vb : ∀ x ∈ B, (P d).eval x = 1 := fun x h => by simpa using (hb x h).2
  have hab : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x h k
    have := (va x h).symm.trans (vb x k)
    norm_num at this
  refine ⟨A, B, ca, cb, hab, va, vb, ?_⟩
  have hn : (P d).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [degP]; omega)
  have hc : (A ∪ B).card = d - 1 := by
    rw [Finset.card_union_of_disjoint hab, show A.card = d/2 from ca,
      show B.card = (d-1)/2 from cb]
    omega
  have hr : (P d).derivative.roots = (A ∪ B).val := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ hn
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (ha x h).1
      · exact (hb x h).1
    · rw [hc]
      simpa only [degP] using natDegree_derivative_le (P d)
  intro x
  rw [← IsRoot.def, ← mem_roots hn, hr, Finset.mem_val, Finset.mem_union]

def triples (d : ℕ) (A B : Finset ℂ) : Finset (ℂ × ℂ × ℂ) :=
  if d = 2 then A ×ˢ A ×ˢ A else
    (B ×ˢ A ×ˢ A) ∪ (A ×ˢ B ×ˢ A) ∪ (A ×ˢ A ×ˢ B)

lemma count {d : ℕ} {A B : Finset ℂ} (ca : A.card = d/2) (cb : B.card = (d-1)/2)
    (hab : Disjoint A B) :
    (triples d A B).card = if d = 2 then 1 else 3 * (d/2)^2 * ((d-1)/2) := by
  have hn := Finset.disjoint_left.mp hab
  have h₁ : Disjoint (B ×ˢ A ×ˢ A) (A ×ˢ B ×ˢ A) := by
    simp only [Finset.disjoint_left, Finset.mem_product]
    exact fun _ h k => hn k.1 h.1
  have h₂ : Disjoint ((B ×ˢ A ×ˢ A) ∪ (A ×ˢ B ×ˢ A)) (A ×ˢ A ×ˢ B) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_product]
    rintro _ (h | h) k
    · exact hn h.2.2 k.2.2
    · exact hn h.2.2 k.2.2
  unfold triples
  split
  · subst d
    norm_num [Finset.card_product, ca]
  · rw [Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]
    simp only [Finset.card_product, ca, cb]
    ring

lemma locus {d : ℕ} {A B : Finset ℂ} (va : ∀ x ∈ A, (P d).eval x = -1)
    (vb : ∀ x ∈ B, (P d).eval x = 1)
    (crit : ∀ x, (P d).derivative.eval x = 0 ↔ x ∈ A ∨ x ∈ B) (x y z : ℂ) :
    singularSlice d x y z 1 ↔ (x,y,z) ∈ triples d A B := by
  rw [jac, crit, crit, crit]
  unfold triples
  constructor
  · rintro ⟨h, hx | hx, hy | hy, hz | hz⟩
    all_goals
      first | rw [va x hx] at h | rw [vb x hx] at h
      first | rw [va y hy] at h | rw [vb y hy] at h
      first | rw [va z hz] at h | rw [vb z hz] at h
      split at h <;> rename_i he <;> norm_num at h <;> simp [he, hx, hy, hz]
  · split
    · simp only [Finset.mem_product]
      rintro ⟨hx, hy, hz⟩
      norm_num [va x hx, va y hy, va z hz, hx, hy, hz]
    · simp only [Finset.mem_union, Finset.mem_product]
      rintro ((⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩) | ⟨hx, hy, hz⟩)
      · norm_num [vb x hx, va y hy, va z hz, hx, hy, hz]
      · norm_num [va x hx, vb y hy, va z hz, hx, hy, hz]
      · norm_num [va x hx, va y hy, vb z hz, hx, hy, hz]

lemma benchmark {d : ℕ} (hd : 3 ≤ d) :
    let n := 3 * (d/2)^2 * ((d-1)/2)
    32*n ≤ 12*d*(d-1)^2 ∧ 12*d*(d-1)^2 ≤ 32*n + 12*(d-1)^2 := by
  dsimp only
  generalize ha : d / 2 = a
  generalize hb : (d-1) / 2 = b
  have h : (a = b+1 ∧ d = 2*b+2 ∧ d-1 = 2*b+1) ∨
      (a = b ∧ d = 2*b+1 ∧ d-1 = 2*b) := by omega
  have hpos : 1 ≤ b := by omega
  rcases h with ⟨e, f, g⟩ | ⟨e, f, g⟩
  · rw [e, g, f]
    constructor <;> nlinarith
  · rw [e, g, f]
    constructor <;> nlinarith

end
end ChebSurface

open ChebSurface

theorem OMA.solution : type_of% @OMA.S_mo_139586_c2.main := by
  intro d hd
  obtain ⟨A, B, ca, cb, hab, va, vb, crit⟩ := partition hd
  have hs := locus va vb crit
  have hc := count ca cb hab
  refine ⟨degP d, scale d, infinity hd, triples d A B, hs, ?_, hc, ?_⟩
  · intro a b c h
    have hsing := (hs a b c).mpr h
    have hcoord (x : ℂ) (hx : (P d).derivative.eval x = 0) :
        ∃ u, coord x u ∧ ∀ t, u t ^ 2 = (P d).eval t - (P d).eval x := by
      refine normal _ _ hx (simple hd hx ?_)
      rcases (crit x).mp hx with h₁ | h₁
      · rw [va x h₁]
        norm_num
      · rw [vb x h₁]
        norm_num
    obtain ⟨he, ha, hb, hc'⟩ := (jac d a b c).mp hsing
    obtain ⟨u, hu, eu⟩ := hcoord a ha
    obtain ⟨v, hv, ev⟩ := hcoord b hb
    obtain ⟨s, hs', es⟩ := hcoord c hc'
    refine ⟨u, v, s, hu, hv, hs', ?_⟩
    intro x y z
    rw [affine, eu, ev, es]
    linear_combination he
  · intro h
    rw [hc, if_neg (by omega : d ≠ 2)]
    exact benchmark h
