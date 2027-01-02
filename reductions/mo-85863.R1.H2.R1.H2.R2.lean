import OMAReductions.R_mo_85863_R1_H2_R1

/-!
# A complete first diagonal of Zudilin's positivity question

Source https://mathoverflow.net/questions/85863
Credit @PythonProgrammer77

We use the finite rank exchange proved by @Valdemar1703, based on
@masmt555's transfer. We work over the polynomial ring in q = X.
The series variable marks the length. Both coefficients are exact.

The reciprocal regrouping is the S expansion of @bobjones523 in
desk note 3226255. For k = 1 we formalize the adjacent transfer
and numerator identities from notes 3226967 and 3226983.
At a fixed excess p, the two signed terms leave a debt to the next
row. The debts telescope. Each corrected numerator is a positive
sum of products deleting distinct labels of a geometric series.
At row zero, coincident labels require a separate identity.
-/

namespace OMA.R_mo_85863_R1_H2_R1_H2_R2

open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1

/-- The individual reciprocal coefficient, with both slacks explicit. -/
theorem turn (k p L u a x r : ℕ) (hu : a ≤ u) (hx : u+a+x=L)
    (hr : r ≤ L*(L+4*(k+p))) :
    ((-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff (L*(L+4*(k+p))-r) =
    ((-1:ℤ[X])^a * X^(x*(L+3*(k+p)) + a*(2*(k+p)+a) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+x) (k+p) *
        (qbinom ((k+p)+x+a) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (L-x-2*a)).coeff r := by
  by_cases hk : a ≤ k
  swap
  · simp only [qzero (show k < a by omega), mul_zero, zero_mul, coeff_zero]
  let m := k+p
  have ht : (k+p)+L-u-a=m+x := by unfold m; omega
  have hc : (k+p)+L-u=m+x+a := by unfold m; omega
  have hl : L-x-2*a=u-a := by omega
  rw [ht, hc, hl]
  have hs := symmetric_mul (symmetric_mul (symmetric_mul
    (symmetric_gauss hk) (symmetric_gauss (Nat.le_add_right m x)))
    (symmetric_tail (m+x) a))
    (symmetric_gauss (show u-a ≤ L+2*(k+p) by omega))
  rw [Nat.add_sub_cancel_left, show L+2*(k+p)-(u-a) = x+2*a+2*m by unfold m; omega] at hs
  let E := u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2
  let b := x*(L+3*(k+p)) + a*(2*(k+p)+a) + a.choose 2
  have hD : E+b+(a*(k-a)+m*x+(a*(m+x)+a*(m+x)+a*(a+1))+
      (u-a)*(x+2*a+2*m)) = L*(L+4*(k+p)) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hk
    unfold E b m
    rw [← hx, hv, hw, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    nlinarith only [twice_choose a]
  simpa only [E,b,m,mul_assoc] using signed_reverse a hs hD hr

theorem moveIndex (L : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1), f (L-u-a) a) =
    ∑ x ∈ range (L+1), ∑ a ∈ range ((L-x)/2+1), f x a := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => ⟨L-z.1-z.2,z.2⟩) (fun z _ => ⟨L-z.1-z.2,z.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> intro z hz <;> rcases z with ⟨v,a⟩ <;>
    simp only [mem_sigma, mem_range] at * <;> first | rfl | omega |
      (rw [show L-(L-v-a)-a=v by omega])

theorem reciprocal (k p L r : ℕ) (hr : r ≤ L*(L+4*(k+p))) :
    (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff (L*(L+4*(k+p))-r) =
    (∑ x ∈ range (L+1), ∑ a ∈ range ((L-x)/2+1),
      (-1:ℤ[X])^a * X^(x*(L+3*(k+p)) + a*(2*(k+p)+a) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+x) (k+p) *
        (qbinom ((k+p)+x+a) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (L-x-2*a)).coeff r := by
  simp only [finsetSum_coeff]
  refine Eq.trans ?_ (moveIndex L (fun (x a : ℕ) => ((-1:ℤ[X])^a * X^(x*(L+3*(k+p)) + a*(2*(k+p)+a) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+x) (k+p) *
        (qbinom ((k+p)+x+a) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (L-x-2*a)).coeff r))
  refine sum_congr rfl fun u hu => sum_congr rfl fun a ha => ?_
  simp only [mem_range] at hu ha
  exact turn k p L u a _ r (by omega) (by omega) hr

theorem ps_add {p q : PowerSeries ℤ[X]}
    (hp : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n p).coeff i)
    (hq : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n q).coeff i) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (p + q)).coeff i := by
  intro n i
  rw [map_add]
  exact pos_add (hp n) (hq n) i

theorem ps_mul {p q : PowerSeries ℤ[X]}
    (hp : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n p).coeff i)
    (hq : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n q).coeff i) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (p * q)).coeff i := by
  intro n i
  rw [PowerSeries.coeff_mul, finsetSum_coeff]
  exact sum_nonneg fun z _ => pos_mul (hp z.1) (hq z.2) i

theorem ps_C {p : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (PowerSeries.C p)).coeff i := by
  intro n i
  rw [PowerSeries.coeff_C]
  split
  · exact hp i
  · exact pos_zero i

theorem ps_mono (m v : ℕ) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      (PowerSeries.X ^ m * PowerSeries.C (X ^ v : ℤ[X]))).coeff i := by
  apply ps_mul _ (ps_C (pos_x v))
  intro n i
  rw [PowerSeries.coeff_X_pow]
  split
  · exact pos_one i
  · exact pos_zero i

theorem ps_Q (a l : ℕ) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      (PowerSeries.mk (fun r => (X : ℤ[X]) ^ (a*r) * qbinom (l+r) l))).coeff i := by
  intro n i
  rw [PowerSeries.coeff_mk]
  exact pos_mul (pos_x _) (pos_q _ _) i

theorem gp_step (a l : ℕ) :
    (1 - PowerSeries.C ((X : ℤ[X]) ^ (a+(l+1))) * PowerSeries.X) *
      PowerSeries.mk (fun i => (X : ℤ[X]) ^ (a*i) * qbinom ((l+1)+i) (l+1)) =
      PowerSeries.mk (fun i => (X : ℤ[X]) ^ (a*i) * qbinom (l+i) l) := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, OMA.R_mo_85863_R1.diag]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Nat.add_succ (l+1) n, qbinom]
    rw [show l+1+n = l+(n+1) by omega, Nat.mul_succ, pow_add, pow_add]
    ring

theorem gprod (a l : ℕ) :
    (∏ j ∈ range (l+1), (1 - PowerSeries.C ((X : ℤ[X]) ^ (a+j)) * PowerSeries.X)) *
      PowerSeries.mk (fun i => (X : ℤ[X]) ^ (a*i) * qbinom (l+i) l) = 1 := by
  induction l with
  | zero =>
    rw [prod_range_one, sub_mul, one_mul, mul_assoc]
    apply PowerSeries.ext
    intro n
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, qbinom]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp [qbinom, Nat.mul_succ, pow_add, mul_comm]
  | succ l ih =>
    rw [prod_range_succ, mul_assoc, gp_step, ih]

theorem gp_inv (a : ℕ) :
    (1 - PowerSeries.C ((X : ℤ[X]) ^ a) * PowerSeries.X) *
      PowerSeries.mk (fun i => (X : ℤ[X]) ^ (a*i)) = 1 := by
  simpa [qbinom] using gprod a 0

theorem gpos (a l : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc a (a+l)) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      ((∏ j ∈ S, (1 - PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X)) *
        PowerSeries.mk (fun r => (X : ℤ[X]) ^ (a*r) * qbinom (l+r) l))).coeff i := by
  let D := fun j : ℕ => (1 - PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X)
  let Q := fun j : ℕ => PowerSeries.mk (fun r => (X : ℤ[X]) ^ (j*r))
  let T := Icc a (a+l) \ S
  let U := PowerSeries.mk (fun r => (X : ℤ[X]) ^ (a*r) * qbinom (l+r) l)
  have h : (∏ j ∈ Icc a (a+l), D j) * U = 1 := by
    rw [show Icc a (a+l) = Ico a (a+l+1) by ext j; simp,
      prod_Ico_eq_prod_range, show a+l+1-a = l+1 by omega]
    exact gprod a l
  have ht : (∏ j ∈ T, Q j) * ∏ j ∈ T, D j = 1 := by
    rw [mul_comm, ← prod_mul_distrib]
    exact prod_eq_one fun j _ => gp_inv j
  have hu : (∏ j ∈ S, D j) * U = ∏ j ∈ T, Q j := by
    calc
      _ = ((∏ j ∈ T, Q j) * ∏ j ∈ T, D j) * ((∏ j ∈ S, D j) * U) := by rw [ht, one_mul]
      _ = (∏ j ∈ T, Q j) * (((∏ j ∈ T, D j) * ∏ j ∈ S, D j) * U) := by
        simp only [mul_assoc]
      _ = _ := by rw [show (∏ j ∈ T, D j) * ∏ j ∈ S, D j = ∏ j ∈ Icc a (a+l), D j from
        prod_sdiff hs, h, mul_one]
  change ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n ((∏ j ∈ S, D j) * U)).coeff i
  rw [hu]
  apply prod_induction Q (fun p => ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n p).coeff i)
  · exact fun _ _ => ps_mul
  · simpa using ps_C (p := 1) pos_one
  · intro j _ n i
    rw [show Q j = PowerSeries.mk (fun r => (X : ℤ[X]) ^ (j*r)) from rfl, PowerSeries.coeff_mk]
    exact pos_x _ i

theorem lower_delete (x l : ℕ) :
    (1 - PowerSeries.C ((X : ℤ[X])^x) * PowerSeries.X) * (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((l+1)+i) (l+1))) =
    (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x+1)*i) * qbinom ((l)+i) (l))) := by
  let D := fun j : ℕ => 1 - PowerSeries.C ((X : ℤ[X])^j) * PowerSeries.X
  let T := ∏ j ∈ range (l+1), D (x+1+j)
  have hs := gprod x (l+1)
  rw [prod_range_succ'] at hs
  have it : (∏ j ∈ range (l+1), D (x+(j+1))) = T := by
    unfold T
    apply prod_congr rfl
    intro j _
    rw [show x+(j+1) = x+1+j by omega]
  change ((∏ j ∈ range (l+1), D (x+(j+1))) * D x) * _ = 1 at hs
  rw [it, mul_assoc] at hs
  have ht : T * (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x+1)*i) * qbinom ((l)+i) (l))) = 1 := gprod (x+1) l
  apply mul_left_cancel₀ (left_ne_zero_of_mul (ne_zero_of_eq_one ht))
  exact hs.trans ht.symm

theorem extract (m x L : ℕ) (hx : x ≤ L) :
    (∑ a ∈ range ((L-x)/2+1), (-1:ℤ[X])^a * X^(x*(L+3*m) + a*(2*m+a) + a.choose 2) *
        qbinom 1 a * qbinom (m+x) m *
        (qbinom (m+x+a) a * qPoch a)^2 *
        qbinom (L+2*m) (L-x-2*a)) =
    PowerSeries.coeff L (PowerSeries.X^x * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)) * qbinom (m+x) m) *
    (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x)))) -
    PowerSeries.X^(x+2) * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)+(2*(m+x)+1)) *
      qbinom (m+x) m * (1-X^(m+x+1))^2) * (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x+2)+i) (2*m+x+2))))) := by
  let f := fun a : ℕ => (-1:ℤ[X])^a * X^(x*(L+3*m) + a*(2*m+a) + a.choose 2) *
        qbinom 1 a * qbinom (m+x) m *
        (qbinom (m+x+a) a * qPoch a)^2 *
        qbinom (L+2*m) (L-x-2*a)
  change ∑ a ∈ range ((L-x)/2+1), f a = _
  have hz (a : ℕ) (ha : 1 < a) : f a = 0 := by
    simp only [f, qzero ha, mul_zero, zero_mul]
  have he : ∑ a ∈ range ((L-x)/2+1), f a = f 0 + if x+2 ≤ L then f 1 else 0 := by
    split
    next h =>
      rw [← show ∑ a ∈ range 2, f a = f 0 + f 1 by rw [sum_range_succ, sum_range_one]]
      exact (sum_subset (range_mono (by omega)) fun a _ ha => hz a (by simp only [mem_range] at ha; omega)).symm
    next h =>
      rw [show (L-x)/2+1=1 by omega, sum_range_one, add_zero]
  rw [he, map_sub, PowerSeries.coeff_X_pow_mul', if_pos hx, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  have rect (a : ℕ) (ha : x+a ≤ L) :
      qbinom ((2*m+x+a)+(L-x-a)) (2*m+x+a) = qbinom (L+2*m) (L-x-a) := by
    rw [show (2*m+x+a)+(L-x-a) = L+2*m by omega,
      ← gaussian_complement (show 2*m+x+a ≤ L+2*m by omega)]
    congr 1
    omega
  have h0 : f 0 = (X:ℤ[X])^(x*(x+3*m)) * qbinom (m+x) m *
      (X^(x*(L-x)) * qbinom ((2*m+x)+(L-x)) (2*m+x)) := by
    have z := rect 0 (by omega)
    simp only [Nat.add_zero, Nat.sub_zero] at z
    have w : x*(L+3*m)=x*(x+3*m)+x*(L-x) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    simp [f, w, pow_add, qbinom.eq_1, show qPoch 0=1 by simp [qPoch], z]
    ring
  rw [h0]
  split
  next h =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, show L-(x+2)=L-x-2 by omega, rect 2 h]
    have w : x*(L+3*m)+(2*m+1) = (x*(x+3*m)+(2*(m+x)+1))+x*(L-x-2) := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
      rw [hv, show x+2+v-x-2=v by omega]; ring
    have z : qbinom (m+x+1) 1 * qPoch 1 = 1-X^(m+x+1) := by
      rw [q_cancel, prod_range_one, Nat.sub_zero]
    simp only [f, Nat.choose_eq_zero_of_lt (show 1 < 2 by omega), Nat.add_zero,
      Nat.one_mul, Nat.mul_one, pow_one, OMA.R_mo_85863_R1.diag, z, w]
    rw [pow_add X (x*(x+3*m)+(2*(m+x)+1))]
    ring
  next h => simp

set_option maxHeartbeats 1000000 in
theorem transferRow (m x : ℕ) :
    let b := fun j : ℕ => PowerSeries.C ((X:ℤ[X])^j) * PowerSeries.X
    let F := fun x : ℕ => PowerSeries.X^x * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)) * qbinom (m+x) m) *
          (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x)))) -
          PowerSeries.X^(x+2) * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)+(2*(m+x)+1)) *
            qbinom (m+x) m * (1-X^(m+x+1))^2) * (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x+2)+i) (2*m+x+2))))
    let R := fun x : ℕ => PowerSeries.X^x * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m))) *
          PowerSeries.C (qbinom (m+x-1) m) * b (m+x+x) * (1-b (m+x)) *
          (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x))))
    let h := m+x
    let A := b h
    let B := b (h+1)
    let D := b (2*h+1)
    let E := b (2*h+2)
    let G := PowerSeries.C (qbinom (m+x) m)
    let H := PowerSeries.C (qbinom (m+x-1) m)
    let Q := PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^(x*i) * qbinom ((2*m+x+2)+i) (2*m+x+2))
    F x + (R (x+1)-R x) =
      (PowerSeries.X^x * PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)))) *
      ((G*((1-D)*(1-E)-(A-D)*(B-E)+D*E*(1-b x)*(1-B))-
        H*b (h+x)*(1-A)*(1-D)*(1-E))*Q) := by
  intro b F R h A B D E G H Q
  let Y := (PowerSeries.X : PowerSeries ℤ[X])
  let w := Y^x * PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)))
  have top : (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x))) = (1-D)*(1-E)*Q := by
    unfold Q D E h b
    rw [show 2*(m+x)+1=x+(2*m+x+1) by omega, show 2*(m+x)+2=x+(2*m+x+1+1) by omega,
        mul_assoc, gp_step x (2*m+x+1), gp_step x (2*m+x)]
  have low : (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x+1)*i) * qbinom ((2*m+(x+1))+i) (2*m+(x+1)))) = (1-b x)*Q := by
    exact (lower_delete x (2*m+x+1)).symm
  have f : F x = w * G * ((1-D)*(1-E) - (A-D)*(B-E)) * Q := by
    have ratio : (A-D)*(B-E) =
        Y^2 * PowerSeries.C ((X:ℤ[X])^(2*(m+x)+1)*(1-X^(m+x+1))^2) := by
      unfold A B D E b Y h
      rw [show 2*(m+x)+2=m+x+1+(m+x+1) by omega, show 2*(m+x)+1=m+x+(m+x+1) by omega]
      simp only [pow_add, map_mul, map_sub, map_one, map_pow]
      ring
    unfold F
    rw [top, ratio, pow_add PowerSeries.X x 2, pow_add X (x*(x+3*m))]
    unfold w G Y Q
    simp only [map_mul]
    ring
  have r : R x = w*H*b (h+x)*(1-A)*(1-D)*(1-E)*Q := by
    unfold R
    rw [top]
    unfold w Y H A h
    ring
  have t : R (x+1) = w*G*D*E*(1-b x)*(1-B)*Q := by
    have weight : Y^(x+1) * PowerSeries.C ((X:ℤ[X])^((x+1)*(x+1+3*m))) *
        b (m+(x+1)+(x+1)) = w*D*E := by
      unfold w D E b h
      have e : (x+1)*(x+1+3*m)+(m+(x+1)+(x+1)) =
          x*(x+3*m)+(2*(m+x)+1)+(2*(m+x)+2) := by ring
      have eq := congrArg (fun a : ℕ => PowerSeries.C ((X:ℤ[X])^a)) e
      rw [pow_add X ((x+1)*(x+1+3*m)), pow_add X (x*(x+3*m)+(2*(m+x)+1)),
          pow_add X (x*(x+3*m)), map_mul, map_mul, map_mul] at eq
      unfold Y
      rw [pow_succ]
      linear_combination PowerSeries.X^x * PowerSeries.X^2 * eq
    unfold R
    rw [low, show m+(x+1)-1=m+x by omega, show m+(x+1)=m+x+1 by omega]
    unfold G B h
    unfold Y at weight
    rw [show m+(x+1)=m+x+1 by omega] at weight
    linear_combination PowerSeries.C (qbinom (m+x) m) * (1-b (m+x+1)) * (1-b x) * Q * weight
  rw [f, r, t]
  change _ = w * _
  ring

theorem gp_diff (m x : ℕ) (hm : 0 < m) :
    ∀ i, 0 ≤ (qbinom (m+x) m - qbinom (m+x-1) m).coeff i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h : qbinom (r+1+x) (r+1) - qbinom (r+1+x-1) (r+1) =
      X^x * qbinom (r+x) r := by
    rw [show r+1+x-1 = r+x by omega, show r+1+x = r+x+1 by omega, qbinom]
    have h := lower_ratio (r+x) r
    rw [show r+x-r = x by omega] at h
    linear_combination -h
  rw [h]
  exact pos_mul (pos_x _) (pos_q _ _)

theorem gp_label (j : ℕ) : ∀ n i : ℕ, 0 ≤
    (PowerSeries.coeff n (PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X)).coeff i := by
  simpa only [pow_one, mul_comm] using ps_mono 1 j

theorem gp_del2 (a l j k : ℕ)
    (h : a ≤ j ∧ j < k ∧ k ≤ a+l) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      (((1 - PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ k) * PowerSeries.X)) *
        PowerSeries.mk (fun u => (X : ℤ[X]) ^ (a*u) * qbinom (l+u) l))).coeff i := by
  have p := gpos a l {j, k} (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_Icc]
    omega)
  rw [Finset.prod_insert (show j ∉ ({k} : Finset ℕ) by simp; omega)] at p
  rw [prod_singleton] at p
  simpa only [mul_assoc] using p

theorem gp_del3 (a l j k r : ℕ)
    (h : a ≤ j ∧ j < k ∧ k < r ∧ r ≤ a+l) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      (((1 - PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ k) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ r) * PowerSeries.X)) *
        PowerSeries.mk (fun u => (X : ℤ[X]) ^ (a*u) * qbinom (l+u) l))).coeff i := by
  have p := gpos a l {j, k, r} (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_Icc]
    omega)
  rw [Finset.prod_insert (show j ∉ ({k, r} : Finset ℕ) by simp; omega)] at p
  rw [Finset.prod_insert (show k ∉ ({r} : Finset ℕ) by simp; omega)] at p
  rw [prod_singleton] at p
  simpa only [mul_assoc] using p

theorem gp_del4 (a l j k r s : ℕ)
    (h : a ≤ j ∧ j < k ∧ k < r ∧ r < s ∧ s ≤ a+l) :
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      (((1 - PowerSeries.C ((X : ℤ[X]) ^ j) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ k) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ r) * PowerSeries.X) * (1 - PowerSeries.C ((X : ℤ[X]) ^ s) * PowerSeries.X)) *
        PowerSeries.mk (fun u => (X : ℤ[X]) ^ (a*u) * qbinom (l+u) l))).coeff i := by
  have p := gpos a l {j, k, r, s} (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_Icc]
    omega)
  rw [Finset.prod_insert (show j ∉ ({k, r, s} : Finset ℕ) by simp; omega)] at p
  rw [Finset.prod_insert (show k ∉ ({r, s} : Finset ℕ) by simp; omega)] at p
  rw [Finset.prod_insert (show r ∉ ({s} : Finset ℕ) by simp; omega)] at p
  rw [prod_singleton] at p
  simpa only [mul_assoc] using p

set_option maxHeartbeats 1500000 in
theorem corrected (m x : ℕ) (hm : 0 < m) :
    let h := m+x
    let b := fun j : ℕ => PowerSeries.C ((X : ℤ[X])^j) * PowerSeries.X
    let A := b h
    let B := b (h+1)
    let D := b (2*h+1)
    let E := b (2*h+2)
    let G := PowerSeries.C (qbinom (m+x) m)
    let H := PowerSeries.C (qbinom (m+x-1) m)
    let Q := PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^(x*i) * qbinom ((2*m+x+2)+i) (2*m+x+2))
    ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n
      ((G*((1-D)*(1-E)-(A-D)*(B-E)+D*E*(1-b x)*(1-B))-
        H*b (h+x)*(1-A)*(1-D)*(1-E))*Q)).coeff i := by
  intro h b A B D E G H Q
  let J := b x
  let C := b (h+x)
  let R := b (h+x+1)
  let L := b (h+2)
  let N := (1-D)*(1-E)-(A-D)*(B-E)+D*E*(1-J)*(1-B)
  let P := G*N-H*C*(1-A)*(1-D)*(1-E)
  change ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (P*Q)).coeff i
  have pA : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n A).coeff i := gp_label _
  have pB : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n B).coeff i := gp_label _
  have pD : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n D).coeff i := gp_label _
  have pJ : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n J).coeff i := gp_label _
  have pDB := ps_mul pD pB
  have pG : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n G).coeff i := ps_C (pos_q _ _)
  have pH : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n H).coeff i := ps_C (pos_q _ _)
  have eADE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-A)*(1-D)*(1-E)) * Q)).coeff i :=
    gp_del3 x (2*m+x+2) h (2*h+1) (2*h+2) (by dsimp [h]; omega)
  have eAE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-A)*(1-E)) * Q)).coeff i :=
    gp_del2 x (2*m+x+2) h (2*h+2) (by dsimp [h]; omega)
  have eBDE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-B)*(1-D)*(1-E)) * Q)).coeff i :=
    gp_del3 x (2*m+x+2) (h+1) (2*h+1) (2*h+2) (by dsimp [h]; omega)
  by_cases hx : x = 0
  · have hg : G = 1 := by simp [G, hx, OMA.R_mo_85863_R1.diag]
    have hh : H = 0 := by simp [H, qzero (show m+x-1 < m by omega)]
    have eJBDE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-J)*(1-B)*(1-D)*(1-E)) * Q)).coeff i :=
      gp_del4 x (2*m+x+2) x (h+1) (2*h+1) (2*h+2) (by dsimp [h]; omega)
    have eBD : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-B)*(1-D)) * Q)).coeff i :=
      gp_del2 x (2*m+x+2) (h+1) (2*h+1) (by dsimp [h]; omega)
    have eABE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-A)*(1-B)*(1-E)) * Q)).coeff i :=
      gp_del3 x (2*m+x+2) h (h+1) (2*h+2) (by dsimp [h]; omega)
    have eJBE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-J)*(1-B)*(1-E)) * Q)).coeff i :=
      gp_del3 x (2*m+x+2) x (h+1) (2*h+2) (by dsimp [h]; omega)
    have eABL : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-A)*(1-B)*(1-L)) * Q)).coeff i :=
      gp_del3 x (2*m+x+2) h (h+1) (h+2) (by dsimp [h]; omega)
    have eJL : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-J)*(1-L)) * Q)).coeff i :=
      gp_del2 x (2*m+x+2) x (h+2) (by dsimp [h]; omega)
    have pp := ps_add eADE (ps_add eJBDE (ps_add (ps_mul pA eBD)
      (ps_add (ps_mul pB eABE) (ps_add (ps_mul pJ eBD) (ps_add (ps_mul pDB (ps_add eJBE eABL))
        (ps_add (ps_mul (ps_mul pD pDB) eJL) (ps_mul (ps_mul pB (ps_mul pB pB)) eAE)))))))
    have h2 : P*Q + P*Q =
        (1-A)*(1-D)*(1-E)*Q + ((1-J)*(1-B)*(1-D)*(1-E)*Q +
        (A*((1-B)*(1-D)*Q) + (B*((1-A)*(1-B)*(1-E)*Q) +
        (J*((1-B)*(1-D)*Q) + (D*B*((1-J)*(1-B)*(1-E)*Q+(1-A)*(1-B)*(1-L)*Q) +
        (D*(D*B)*((1-J)*(1-L)*Q) + B*(B*B)*((1-A)*(1-E)*Q))))))) := by
      dsimp only [P, N]
      rw [hg, hh]
      simp only [J,A,B,D,E,L,b,h,hx,add_zero,pow_zero,map_pow,two_mul,pow_add,pow_one]
      ring
    intro n i
    specialize pp n i
    rw [← h2, map_add, coeff_add] at pp
    omega
  · have pGH : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (G-H)).coeff i := by
      dsimp only [G,H]
      rw [← map_sub]
      exact ps_C (gp_diff m x hm)
    have eACDE : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-A)*(1-C)*(1-D)*(1-E)) * Q)).coeff i :=
      gp_del4 x (2*m+x+2) h (h+x) (2*h+1) (2*h+2) (by dsimp [h]; omega)
    have eBR : ∀ n i : ℕ, 0 ≤ (PowerSeries.coeff n (((1-B)*(1-R)) * Q)).coeff i :=
      gp_del2 x (2*m+x+2) (h+1) (h+x+1) (by dsimp [h]; omega)
    have eq : P*Q =
        (G-H)*((1-A)*(1-D)*(1-E)*Q) + (H*((1-A)*(1-C)*(1-D)*(1-E)*Q) +
        (G*(A*((1-B)*(1-D)*(1-E)*Q)) + G*(D*B*((1-A)*(1-E)*Q + (1-B)*(1-R)*Q)))) := by
      dsimp only [P,N,J,A,B,D,E,C,R,b,h]
      simp only [map_pow,two_mul,pow_add,map_mul,pow_one]
      ring
    rw [eq]
    exact ps_add (ps_mul pGH eADE) (ps_add (ps_mul pH eACDE)
      (ps_add (ps_mul pG (ps_mul pA eBDE)) (ps_mul pG (ps_mul pDB (ps_add eAE eBR)))))


/-- At k = 1, all rows at fixed excess are positive after summation. -/
theorem firstSum (m L : ℕ) (hm : 0 < m) (i : ℕ) :
    0 ≤ (∑ x ∈ range (L+1), ∑ a ∈ range ((L-x)/2+1), (-1:ℤ[X])^a * X^(x*(L+3*m) + a*(2*m+a) + a.choose 2) *
        qbinom 1 a * qbinom (m+x) m *
        (qbinom (m+x+a) a * qPoch a)^2 *
        qbinom (L+2*m) (L-x-2*a)).coeff i := by
  let b := fun j : ℕ => PowerSeries.C ((X:ℤ[X])^j) * PowerSeries.X
  let F := fun x : ℕ => PowerSeries.X^x * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)) * qbinom (m+x) m) *
      (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x)))) -
      PowerSeries.X^(x+2) * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m)+(2*(m+x)+1)) *
      qbinom (m+x) m * (1-X^(m+x+1))^2) * (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x+2)+i) (2*m+x+2))))
  let R := fun x : ℕ => PowerSeries.X^x * (PowerSeries.C ((X:ℤ[X])^(x*(x+3*m))) *
      PowerSeries.C (qbinom (m+x-1) m) * b (m+x+x) * (1-b (m+x)) *
      (PowerSeries.mk (fun i : ℕ => (X : ℤ[X])^((x)*i) * qbinom ((2*m+x)+i) (2*m+x))))
  have iden : (∑ x ∈ range (L+1), ∑ a ∈ range ((L-x)/2+1), (-1:ℤ[X])^a * X^(x*(L+3*m) + a*(2*m+a) + a.choose 2) *
        qbinom 1 a * qbinom (m+x) m *
        (qbinom (m+x+a) a * qPoch a)^2 *
        qbinom (L+2*m) (L-x-2*a)) =
      PowerSeries.coeff L (∑ x ∈ range (L+1), (F x + (R (x+1)-R x))) := by
    rw [sum_add_distrib, sum_range_sub, map_add, map_sub,
      show R 0 = 0 by
        unfold R
        simp only [Nat.add_zero, qzero (show m-1 < m by omega), map_zero, mul_zero, zero_mul],
      map_zero, sub_zero, show PowerSeries.coeff L (R (L+1)) = 0 by
        unfold R
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)], add_zero, map_sum]
    exact sum_congr rfl fun x hx => extract m x L (Nat.le_of_lt_succ (mem_range.mp hx))
  rw [iden, map_sum, finsetSum_coeff]
  apply sum_nonneg
  intro x _
  have h := transferRow m x
  dsimp only at h
  change F x + (R (x+1)-R x) = _ at h
  rw [h]
  exact ps_mul (ps_mono _ _) (corrected m x hm) L i

theorem firstGroup (p L i : ℕ) :
    0 ≤ (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(1+p)) + a*(a+1+2*p) + a.choose 2) *
        qbinom 1 a * qbinom ((1+p)+L-u-a) (1+p) *
        (qbinom ((1+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(1+p)) (u-a)).coeff i := by
  by_cases h : i ≤ L*(L+4*(1+p))
  · have e := reciprocal 1 p L (L*(L+4*(1+p))-i) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self h] at e
    rw [e]
    exact firstSum (1+p) L (by omega) _
  exact outside 1 p L i (.inr (.inl (by omega)))

/-- No range restriction on the length or the degree. -/
theorem firstDiagonal (n i : ℕ) : 0 ≤ (U n 1 1).coeff i := by
  have z := zero_shift
  unfold OMA.R_mo_85863_R1.H1 at z
  have e := OMA.R_mo_85863_R1.transfer n 1 1
  simp_rw [z] at e
  rw [e, whole_exchange]
  refine pos_sum _ _ (fun p _ => pos_mul (pos_mul (pos_x _) (pos_q _ _)) ?_) i
  exact firstGroup p (n-2*p)

/-- Beyond the first diagonal, the first two values of the slack
suffice in a band of width 2(L+3m). No independent positivity of
the individual slack values is assumed. -/
def H1 : Prop := ∀ L m k r : ℕ, 2 ≤ L → 2 ≤ k → k ≤ m →
    2*m < r → r < 2*(L+3*m) → r ≤ L*(L+4*m) →
    0 ≤ (∑ x ∈ range 2, ∑ a ∈ range ((L-x)/2+1),
        (-1:ℤ[X])^a * X^(x*(L+3*m) + a*(2*m+a) + a.choose 2) *
        qbinom k a * qbinom (m+x) m *
        (qbinom (m+x+a) a * qPoch a)^2 *
        qbinom (L+2*m) (L-x-2*a)).coeff r

/-- The deeper coefficients retain cancellation between different
excesses. -/
def H2 : Prop := ∀ n k i : ℕ, 3 ≤ n → 2 ≤ k → n+5*k < i →
    i+2*(n+3*k) ≤ n*(n+4*k) → 0 ≤ (U n k k).coeff i

theorem twoRows (h : H1) (k p L i : ℕ) (hk : 2 ≤ k)
    (hi : L*(L+4*(k+p)) < i+2*(L+3*(k+p))) :
    0 ≤ (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff i := by
  by_cases hu : L*(L+4*(k+p)) ≤ i+2*(k+p)
  · exact outside k p L i (.inr (.inl hu))
  by_cases hl : L < 2
  · exact outside k p L i (.inr (.inr hl))
  let r := L*(L+4*(k+p))-i
  have hr : r ≤ L*(L+4*(k+p)) := Nat.sub_le _ _
  have hr' : L*(L+4*(k+p))-r = i := Nat.sub_sub_self (by omega)
  have ht : r < 2*(L+3*(k+p)) := by unfold r; omega
  have e := reciprocal k p L r hr
  rw [hr'] at e
  rw [e, finsetSum_coeff]
  have hp := h L (k+p) k r (by omega) hk (by omega) (by unfold r; omega) ht hr
  rw [finsetSum_coeff] at hp
  refine le_of_le_of_eq hp (sum_subset (range_mono (by omega)) ?_)
  intro x _ hx
  have hx' : 2 ≤ x := by simp only [mem_range] at hx; omega
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro a _
  have hb : r < x*(L+3*(k+p)) + a*(2*(k+p)+a) + a.choose 2 := by
    have hb' := Nat.mul_le_mul_right (L+3*(k+p)) hx'
    omega
  rw [mul_comm ((-1:ℤ[X])^a)]
  simp only [mul_assoc, coeff_X_pow_mul', if_neg (not_le.mpr hb)]

theorem main : H1 → H2 → OMA.R_mo_85863_R1_H2_R1.H2 := by
  intro edge middle n k i hn hk hlo _ _
  by_cases h : k=1
  · subst k
    exact firstDiagonal n i
  have hk' : 2 ≤ k := by omega
  by_cases hu : i+2*(n+3*k) ≤ n*(n+4*k)
  · exact middle n k i hn hk' hlo hu
  have z := zero_shift
  unfold OMA.R_mo_85863_R1.H1 at z
  have e := OMA.R_mo_85863_R1.transfer n k k
  simp_rw [z] at e
  rw [e, whole_exchange, finsetSum_coeff]
  apply sum_nonneg
  intro p hp
  have hp' := mem_range.mp hp
  let L := n-2*p
  have hn' : n=L+2*p := by unfold L; omega
  rw [coeff_mul]
  apply sum_nonneg
  intro v hv
  have he : v.1 + v.2 = i := HasAntidiagonal.mem_antidiagonal.mp hv
  have deg := natDegree_mul_le_of_le
    (natDegree_X_pow (R:=ℤ) (p*(2*p+3*k))).le
    (q_monic (Nat.le_add_left p k)).natDegree_eq.le
  rw [Nat.add_sub_cancel] at deg
  by_cases hb : p*(2*p+3*k)+p*k < v.1
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hb), zero_mul]
  refine mul_nonneg (pos_mul (pos_x _) (pos_q _ _) _) (twoRows edge k p L v.2 hk' ?_)
  rw [hn'] at hu
  nlinarith only [hu, he, hb, Nat.zero_le p, Nat.zero_le (p*k), Nat.zero_le (p^2)]

end OMA.R_mo_85863_R1_H2_R1_H2_R2
