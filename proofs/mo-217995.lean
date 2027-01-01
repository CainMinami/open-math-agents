import OMAStatements.S_mo_217995

/-!
A nonconstant period-five orbit refutes Question 1 of MathOverflow 217995.
Source: Iosif Pinelis, https://mathoverflow.net/questions/217995.
Credit: @rgoldman73-dev.

The center is (0.820, 0.483, 1.420, 1.463, 1.216).
An exact rational Newton correction is a contraction on the sup-norm ball
of radius 0.001. Banach's theorem supplies an actual orbit there.
All certificate identities and bounds below use exact kernel-checked arithmetic.
The separate period-four question is not addressed.
-/



namespace PeriodicCertificate

abbrev E := Fin 5 → ℝ

def monomial (l : List (Fin 5)) (x : E) : ℝ := (l.map x).prod

def evaluate (p : List (ℝ × List (Fin 5))) (x : E) : ℝ :=
  (p.map fun t => t.1 * monomial t.2 x).sum

def weight (ρ : ℝ) (p : List (ℝ × List (Fin 5))) : ℝ :=
  (p.map fun t => |t.1| * t.2.length * ρ ^ (t.2.length - 1)).sum

theorem monomial_bound (l : List (Fin 5)) {x : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hx : ∀ i, |x i| ≤ ρ) : |monomial l x| ≤ ρ ^ l.length := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    simp only [monomial, List.map_cons, List.prod_cons, List.length_cons, abs_mul] at *
    simpa [pow_succ, mul_comm] using mul_le_mul (hx i) ih (abs_nonneg _) hρ

theorem monomial_difference (l : List (Fin 5)) {x y : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i, |x i| ≤ ρ) (hy : ∀ i, |y i| ≤ ρ) :
    |monomial l x - monomial l y| ≤ l.length * ρ ^ (l.length - 1) * dist x y := by
  have hd (i : Fin 5) : |x i - y i| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    cases l with
    | nil => simpa [monomial] using hd i
    | cons j l =>
      have hb := monomial_bound (j::l) hρ.le hy
      have he : monomial (i::j::l) x - monomial (i::j::l) y =
          x i * (monomial (j::l) x - monomial (j::l) y) +
            (x i-y i) * monomial (j::l) y := by
        simp only [monomial, List.map_cons, List.prod_cons]; ring
      rw [he]
      calc
        _ ≤ |x i| * |monomial (j::l) x - monomial (j::l) y| +
            |x i-y i| * |monomial (j::l) y| := by
          simpa only [abs_mul] using abs_add_le
            (x i * (monomial (j::l) x - monomial (j::l) y))
            ((x i-y i) * monomial (j::l) y)
        _ ≤ ρ * ((j::l).length * ρ ^ ((j::l).length-1) * dist x y) +
            dist x y * ρ ^ (j::l).length := by
          exact add_le_add (mul_le_mul (hx i) ih (abs_nonneg _) hρ.le)
            (mul_le_mul (hd i) hb (abs_nonneg _) (dist_nonneg))
        _ = _ := by
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ]
          ring

theorem evaluate_difference (p : List (ℝ × List (Fin 5))) {x y : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i, |x i| ≤ ρ) (hy : ∀ i, |y i| ≤ ρ) :
    |evaluate p x - evaluate p y| ≤ weight ρ p * dist x y := by
  induction p with
  | nil => simp [evaluate, weight]
  | cons t p ih =>
    simp only [evaluate, List.map_cons, List.sum_cons] at *
    have ht := monomial_difference t.2 hρ hx hy
    have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg t.1)
    calc
      _ = |t.1 * (monomial t.2 x - monomial t.2 y) +
          ((p.map fun t => t.1 * monomial t.2 x).sum -
           (p.map fun t => t.1 * monomial t.2 y).sum)| := by congr 1; ring
      _ ≤ |t.1| * |monomial t.2 x - monomial t.2 y| +
          |(p.map fun t => t.1 * monomial t.2 x).sum -
           (p.map fun t => t.1 * monomial t.2 y).sum| := by
        simpa only [abs_mul] using abs_add_le
          (t.1 * (monomial t.2 x - monomial t.2 y))
          ((p.map fun t => t.1 * monomial t.2 x).sum -
           (p.map fun t => t.1 * monomial t.2 y).sum)
      _ ≤ _ := by
        have hh := add_le_add hm ih
        simpa [weight, add_mul, mul_assoc] using hh

theorem polynomial_fixed_point (p : Fin 5 → List (ℝ × List (Fin 5)))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ∀ i, weight ρ (p i) ≤ 1/2)
    (hc : ∀ i, |evaluate (p i) 0| ≤ ρ/2) :
    ∃ x : E, (∀ i, |x i| ≤ ρ) ∧ ∀ i, evaluate (p i) x = x i := by
  let f : E → E := fun x i => evaluate (p i) x
  let s : Set E := Metric.closedBall 0 ρ
  have coord {x : E} (hx : x ∈ s) (i : Fin 5) : |x i| ≤ ρ := by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm x i).trans (show ‖x‖ ≤ ρ by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx)
  have zero_mem : (0:E) ∈ s := by simp [s, hρ.le]
  have lip {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
      dist (f x) (f y) ≤ (1/2:ℝ) * dist x y := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h := (evaluate_difference (p i) hρ (coord hx) (coord hy)).trans
      (mul_le_mul_of_nonneg_right (hw i) dist_nonneg)
    simpa [f, Real.norm_eq_abs] using h
  have hc' : dist (f 0) 0 ≤ ρ/2 := by
    rw [dist_eq_norm, sub_zero]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa [f, Real.norm_eq_abs] using hc i
  have maps : Set.MapsTo f s s := by
    intro x hx
    change dist (f x) 0 ≤ ρ
    have h := dist_triangle (f x) (f 0) 0
    have hh := lip hx zero_mem
    have hx' : dist x 0 ≤ ρ := hx
    linarith
  have contract : ContractingWith (1/2) (maps.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ ((1/2:NNReal):ℝ) * dist x.val y.val
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact lip x.property y.property
  obtain ⟨x,hx,he,_,_⟩ := contract.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) maps zero_mem (by finiteness)
  exact ⟨x,coord hx,fun i => congrFun he i⟩

end PeriodicCertificate

namespace PeriodFive
open PeriodicCertificate


noncomputable def center (i : Fin 5) : ℝ := ![820,483,1420,1463,1216] i / 1000

noncomputable def inverse (i j : Fin 5) : ℝ :=
  ![![11,2,2,3,1], ![-10,4,7,15,17], ![17,-8,-5,-1,11],
    ![15,-2,-5,-3,6], ![15,0,-1,-4,4]] i j / 25

def residual (x : E) (i : Fin 5) : ℝ :=
  x i ^ 2 + 2 * x (i+1) ^ 3 * x (i+2) - x (i+1) ^ 5 - 2*x (i+1)

-- Group the translated polynomial by variable j. The only mixed
-- monomials of degree ≥ 2 have the form hⱼ^k * hⱼ₊₁.
noncomputable def block (i j : Fin 5) : List (ℝ × List (Fin 5)) :=
  let x := center j
  let y := center (j+1)
  let k := inverse i (j+4)
  [((if i = j then 1 else 0) - 2*x*inverse i j -
      (6*x^2*y-5*x^4-2)*k - 2*center (j+4)^3*inverse i (j+3), [j]),
    ((10*x^3-6*x*y)*k - inverse i j, [j,j]),
    (-6*x^2*k, [j,j+1]),
    ((10*x^2-2*y)*k, [j,j,j]),
    (-6*x*k, [j,j,j+1]),
    (5*x*k, [j,j,j,j]),
    (-2*k, [j,j,j,j+1]),
    (k, [j,j,j,j,j])]

noncomputable def correction (i : Fin 5) : List (ℝ × List (Fin 5)) :=
  (-(∑ j, inverse i j * residual center j), []) ::
    [⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,⟨4, by decide⟩].flatMap (block i)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 2000 in
theorem certificate_weight : ∀ i, weight (1/1000) (correction i) ≤ 1/2 := by
  intro i
  fin_cases i <;> norm_num [weight, correction, block, inverse, center, residual,
    Fin.sum_univ_succ, Fin.succ, Fin.add_def, Fin.ext_iff, Matrix.cons_val_three, Matrix.cons_val_four, List.flatMap]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4200000 in
theorem certificate_center : ∀ i, |evaluate (correction i) 0| ≤ (1/1000:ℝ)/2 := by
  intro i
  fin_cases i <;> norm_num [evaluate, monomial, correction, block, inverse, center, residual,
    Fin.sum_univ_succ, Fin.succ, Fin.add_def, Fin.ext_iff, Matrix.cons_val_three, Matrix.cons_val_four, List.flatMap]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4200000 in
theorem correction_eq (x : E) (i : Fin 5) :
    evaluate (correction i) x = x i - ∑ j : Fin 5, inverse i j * residual (center+x) j := by
  fin_cases i <;>
    norm_num [evaluate, monomial, correction, block, inverse, center, residual,
      Fin.sum_univ_succ, Fin.succ, Fin.add_def, Fin.ext_iff, Matrix.cons_val_three, Matrix.cons_val_four, List.flatMap] <;> ring!

theorem inverse_injective (v : E) (h : ∀ i, (∑ j : Fin 5, inverse i j*v j) = 0) :
    ∀ j, v j = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [inverse, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  intro j
  fin_cases j <;> simp <;> linarith

theorem exists_cycle : ∃ x : E, (∀ i, |x i-center i| ≤ 1/1000) ∧
    ∀ i, residual x i = 0 := by
  obtain ⟨h,hh,he⟩ := polynomial_fixed_point correction (1/1000) (by norm_num)
    certificate_weight certificate_center
  refine ⟨center+h, ?_, ?_⟩
  · intro i; simpa using hh i
  · apply inverse_injective
    intro i
    have hi := he i
    rw [correction_eq] at hi
    linarith

end PeriodFive

open PeriodicCertificate PeriodFive

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217995.main) := by
  intro conjecture
  obtain ⟨x,hx,he⟩ := exists_cycle
  have pos (i : Fin 5) : 0 < x i := by
    have h := (abs_le.mp (hx i)).1
    fin_cases i <;> norm_num [center] at h ⊢ <;> linarith
  have recurrence (i : Fin 5) :
      x (i+2) = x (i+1)^2/2 + (x (i+1)-x i^2/2)/x (i+1)^3 := by
    have h := he i
    unfold PeriodFive.residual at h
    have hn : x (i+1) ≠ 0 := ne_of_gt (pos _)
    field_simp [hn]
    nlinarith [h]
  have h0 := abs_le.mp (hx 0)
  have h1 := abs_le.mp (hx 1)
  norm_num [center] at h0 h1
  have domain : x 0 ^ 2/2 < x 1 := by
    have hh : x 0 < 83/100 := by linarith [h0.2]
    have hp := pos 0
    nlinarith [h1.1]
  let r : ℕ → ℝ := fun n => x (Fin.ofNat 5 n)
  have per : ∀ i, r (i+5) = r i := by
    intro i
    apply congrArg x
    apply Fin.ext
    simp [Fin.ofNat]
  have hrec : ∀ i, r (i+2) = r (i+1)^2/2 + (r (i+1)-r i^2/2)/r (i+1)^3 := by
    intro i
    have h1 : Fin.ofNat 5 (i+1) = Fin.ofNat 5 i + 1 :=
      (Fin.ofNat_add i (1 : Fin 5)).symm
    have h2 : Fin.ofNat 5 (i+2) = Fin.ofNat 5 i + 2 :=
      (Fin.ofNat_add i (2 : Fin 5)).symm
    simpa only [r, h1, h2] using recurrence (Fin.ofNat 5 i)
  have bad := conjecture r (pos 0) domain hrec ⟨5,by norm_num,per⟩ 0
  change x 0 = 1 at bad
  linarith [h0.2]
