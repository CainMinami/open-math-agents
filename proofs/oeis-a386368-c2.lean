import OMAStatements.S_oeis_a386368_c2
import Mathlib

/-!
The generating function F r has coefficients binom(6n+r,n).
Pascal's identity gives a common ratio for successive F r. Putting
u = X F 5 yields X (1+6u)^6 = u (1+5u)^5 and A = u (1+5u).
The Euler operator acts on polynomials in u as u (1+5u) (1+6u) d/du.
The differential equation below has only two nonzero initial terms.
-/

open PowerSeries OMA.S_oeis_a386368_c2

namespace Mathar386368
noncomputable section

private abbrev R := PowerSeries ℤ

private def F (r : ℕ) : R := mk fun n => ↑((6*n+r).choose n)
private def u : R := X * F 5
private def A : R := X * (F 0 * F 4)

private theorem coeffA (n : ℕ) : coeff n A = (a n : ℤ) := by
  cases n with
  | zero => simp [A, a]
  | succ n =>
    rw [A, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (F 0) * coeff j (F 4))]
    unfold a
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    simp only [F,coeff_mk,Nat.add_zero]
    rw [show 6 * (n + 1) - 6 * k - 2 = 6 * (n-k) + 4 by omega,
      show n + 1 - k - 1 = n - k by omega]

private theorem pascal (r : ℕ) : F (r+1) = F r + X * F (r+6) := by
  ext n
  cases n with
  | zero => simp [F]
  | succ n =>
    rw [map_add, coeff_succ_X_mul]
    simp only [F,coeff_mk]
    rw [show 6*(n+1)+(r+1) = (6*(n+1)+r).succ by omega, Nat.choose_succ_succ,
      show 6*n+(r+6) = 6*(n+1)+r by omega]
    push_cast
    ring

private theorem base : F 0 = 1 + 6*u := by
  ext n
  cases n with
  | zero => simp [u,F]
  | succ n =>
    rw [map_add, coeff_one, if_neg (by omega), zero_add, u,
      show (6 : R) * (X * F 5) = X * (6 * F 5) by ring, coeff_succ_X_mul,
      show (6:R)*F 5 = (6:ℤ) • F 5 by simp, map_zsmul, zsmul_eq_mul, Int.cast_id]
    simp only [F,coeff_mk,Nat.add_zero]
    have h := Nat.add_one_mul_choose_eq (6*n+5) n
    rw [show 6*n+5+1 = 6*(n+1) by omega] at h
    have e : (6*(n+1)).choose (n+1) = 6 * (6*n+5).choose n := by
      apply mul_right_cancel₀ (show n+1 ≠ 0 by omega)
      rw [← h]
      ring
    exact_mod_cast e

/-- Pascal's identity propagates the same ratio to every adjacent pair. -/
private theorem ratio (r : ℕ) : F (r+1) * (1+5*u) = F r * (1+6*u) := by
  let E (j : ℕ) := F (j+1) * F 0 - F j * F 1
  have eq (j : ℕ) : E (j+1) = E j + X * E (j+6) := by
    unfold E
    rw [pascal (j+1), show j+1+6 = j+6+1 by omega]
    linear_combination -F 1 * pascal j
  have ez (n j : ℕ) : coeff n (E j) = 0 := by
    induction n generalizing j with
    | zero =>
      induction j with
      | zero => simp [E,mul_comm]
      | succ j ih => rw [eq,map_add,coeff_zero_X_mul,ih,add_zero]
    | succ n ih =>
      induction j with
      | zero => simp [E,mul_comm]
      | succ j hj => rw [eq,map_add,coeff_succ_X_mul,ih,hj,add_zero]
  have prod (j : ℕ) : F (j+1) * F 0 = F j * F 1 := by
    apply sub_eq_zero.mp
    change E j = 0
    ext n
    rw [ez, map_zero]
  have h : F 1 * (1+5*u) = F 0 * F 0 := by
    rw [show 1+5*u = F 0 - X*F 5 by rw [base,u]; ring]
    have h1 : F 1 = F 0 + X * F 6 := pascal 0
    linear_combination F 0 * h1 + X * prod 5
  rw [← base]
  apply mul_right_cancel₀ (show F 0 ≠ 0 by
    intro hz
    have := congrArg (coeff 0) hz
    simp [F] at this)
  linear_combination (1+5*u) * prod r + F r * h

private theorem curve : X * (1+6*u)^6 = u * (1+5*u)^5 := by
  have h (r : ℕ) : F r * (1+5*u)^r = (1+6*u)^(r+1) := by
    induction r with
    | zero => simp [base]
    | succ r ih =>
      rw [pow_succ _ r, ← mul_assoc, mul_right_comm, ratio, mul_right_comm, ih, pow_succ _ (r+1)]
  rw [← h 5, ← mul_assoc]
  rfl

private theorem form : A = u * (1+5*u) := by
  change X * (F 0 * F 4) = X * F 5 * (1+5*u)
  rw [mul_assoc,ratio 4,base,mul_comm (F 4)]

private def th (f : R) : R := X * derivative ℤ f

private theorem coeffTh (f : R) (n : ℕ) : coeff n (th f) = (n:ℤ) * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ n => rw [th, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

-- Implicit differentiation avoids division by a power series.
private theorem du : X * derivative ℤ u = u*(1+5*u)*(1+6*u) := by
  have h := congrArg (derivative ℤ) curve
  have dc (k : ℕ) : derivative ℤ (k:R) = 0 := (derivative ℤ).map_natCast k
  have d5 : derivative ℤ 5 = 0 := dc 5
  have d6 : derivative ℤ 6 = 0 := dc 6
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X, derivative_pow,
    map_add, derivative_one, d5, d6, zero_add, mul_zero, add_zero, mul_one] at h
  norm_num at h
  have he : (1+5*u)^4 * (X * derivative ℤ u - u*(1+5*u)*(1+6*u)) = 0 := by
    linear_combination -(X*(1+6*u)) * h + ((1+6*u) + 36*X*derivative ℤ u) * curve
  have h5 : 1+5*u ≠ 0 := by
    intro hz
    have := congrArg constantCoeff hz
    simp [u] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h5))

private def iter : ℕ → R
  | 0 => A
  | i+1 => th (iter i)

private theorem ci (i n : ℕ) : coeff n (iter i) = (n:ℤ)^i * a n := by
  induction i with
  | zero => simp [iter, coeffA]
  | succ i ih => rw [iter,coeffTh,ih,pow_succ]; ring

private theorem b0 : iter 0 = u + (↑(5:ℕ):R)*u^2 := by rw [iter,form]; ring

set_option maxHeartbeats 2000000 in
private theorem b1 : iter 1 =
    u + (↑(21:ℕ):R)*u^2 + (↑(140:ℕ):R)*u^3 + (↑(300:ℕ):R)*u^4 := by
  rw [iter, b0, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 10*u) * du

set_option maxHeartbeats 2000000 in
private theorem b2 : iter 2 =
    u + (↑(53:ℕ):R)*u^2 + (↑(912:ℕ):R)*u^3 + (↑(7080:ℕ):R)*u^4 + (↑(25800:ℕ):R)*u^5 + (↑(36000:ℕ):R)*u^6 := by
  rw [iter, b1, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 42*u + 420*u^2 + 1200*u^3) * du

set_option maxHeartbeats 2000000 in
private theorem b3 : iter 3 =
    u + (↑(117:ℕ):R)*u^2 + (↑(3932:ℕ):R)*u^3 + (↑(61596:ℕ):R)*u^4 + (↑(522600:ℕ):R)*u^5 + 
      (↑(2484600:ℕ):R)*u^6 + (↑(6246000:ℕ):R)*u^7 + (↑(6480000:ℕ):R)*u^8 := by
  rw [iter, b2, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 106*u + 2736*u^2 + 28320*u^3 + 129000*u^4 + 216000*u^5) * du

set_option maxHeartbeats 2000000 in
private theorem b4 : iter 4 =
    u + (↑(245:ℕ):R)*u^2 + (↑(14400:ℕ):R)*u^3 + (↑(383160:ℕ):R)*u^4 + (↑(5677104:ℕ):R)*u^5 + 
      (↑(51042120:ℕ):R)*u^6 + (↑(286095600:ℕ):R)*u^7 + (↑(980010000:ℕ):R)*u^8 + (↑(1881900000:ℕ):R)*u^9 + 
      (↑(1555200000:ℕ):R)*u^10 := by
  rw [iter, b3, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 234*u + 11796*u^2 + 246384*u^3 + 2613000*u^4 + 14907600*u^5 + 43722000*u^6 + 51840000*u^7) * du

set_option maxHeartbeats 2000000 in
private theorem b5 : iter 5 =
    u + (↑(501:ℕ):R)*u^2 + (↑(48620:ℕ):R)*u^3 + (↑(2022540:ℕ):R)*u^4 + (↑(46540560:ℕ):R)*u^5 + 
      (↑(664472640:ℕ):R)*u^6 + (↑(6223014720:ℕ):R)*u^7 + (↑(39057022800:ℕ):R)*u^8 + 
      (↑(163258056000:ℕ):R)*u^9 + (↑(437062500000:ℕ):R)*u^10 + (↑(679185000000:ℕ):R)*u^11 + 
      (↑(466560000000:ℕ):R)*u^12 := by
  rw [iter, b4, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 490*u + 43200*u^2 + 1532640*u^3 + 28385520*u^4 + 306252720*u^5 + 2002669200*u^6 + 7840080000*u^7 + 16937100000*u^8 + 15552000000*u^9) * du

set_option maxHeartbeats 2000000 in
private theorem b6 : iter 6 =
    u + (↑(1013:ℕ):R)*u^2 + (↑(156912:ℕ):R)*u^3 + (↑(9724680:ℕ):R)*u^4 + (↑(326070360:ℕ):R)*u^5 + 
      (↑(6789271440:ℕ):R)*u^6 + (↑(94397381280:ℕ):R)*u^7 + (↑(911233391040:ℕ):R)*u^8 + 
      (↑(6213173601600:ℕ):R)*u^9 + (↑(29906858016000:ℕ):R)*u^10 + (↑(99627585120000:ℕ):R)*u^11 + 
      (↑(218898855000000:ℕ):R)*u^12 + (↑(285716970000000:ℕ):R)*u^13 + (↑(167961600000000:ℕ):R)*u^14 := by
  rw [iter, b5, th]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, Derivation.map_natCast, mul_zero, add_zero]
  norm_num
  linear_combination (1 + 1002*u + 145860*u^2 + 8090160*u^3 + 232702800*u^4 + 3986835840*u^5 + 43561103040*u^6 + 312456182400*u^7 + 1469322504000*u^8 + 4370625000000*u^9 + 7471035000000*u^10 + 5598720000000*u^11) * du

-- Lj is the j-th recurrence polynomial evaluated at θ+j on A, where
-- θ = X d/dX. The shift compensates for multiplication by X^j in ode.
private def L0 : R :=
  (901531244493555936328125000:ℤ) • iter 0 +
  (-10799741961049674445605468750:ℤ) • iter 1 +
  (48050498308316777707275390625:ℤ) • iter 2 +
  (-103600903302732544116210937500:ℤ) • iter 3 +
  (115345796717657065856933593750:ℤ) • iter 4 +
  (-63107083430684595153808593750:ℤ) • iter 5 +
  (13209902423999414215087890625:ℤ) • iter 6

set_option maxHeartbeats 1500000 in
private theorem l0 : L0 =
    227786351525911735987500000000*u^2 + 300456624285266398661250000000000*u^3 + 
      38976925218658737796991250000000000*u^4 + 1972246590846923735585664843750000000*u^5 + 
      53384499933710131757247662109375000000*u^6 + 886616720341837852218941074218750000000*u^7 + 
      9684898085122621035881627197265625000000*u^8 + 71989746514624591773326217773437500000000*u^9 + 
      367664322330896426197214864501953125000000*u^10 + 1273209293714026453784267321777343750000000*u^11 + 
      2862189274429776087638502044677734375000000*u^12 + 3774293294580767911309840393066406250000000*u^13 
      + 2218756346978820010628906250000000000000000*u^14 := by
  simp only [L0, b0, b1, b2, b3, b4, b5, b6, zsmul_eq_mul]
  push_cast
  ring

private def L1 : R :=
  (-23357498961700806187641750000:ℤ) • iter 0 +
  (244530807102429256244530125000:ℤ) • iter 1 +
  (-785178540584956872211185000000:ℤ) • iter 2 +
  (1341837427338491963625421875000:ℤ) • iter 3 +
  (-764934189031509998831718750000:ℤ) • iter 4 +
  (204421908120764842060312500000:ℤ) • iter 5 +
  (-455901081880293247021875000000:ℤ) • iter 6

set_option maxHeartbeats 1500000 in
private theorem l1 : L1 =
    -238581167896774862322156000000*u - 426422420487010467207535428000000*u^2 - 
      68018153460946921509508013940000000*u^3 - 4235966717409260795827294632450000000*u^4 - 
      142803544123995290111713160543625000000*u^5 - 2995141629536279245863626434363125000000*u^6 - 
      41974210898092860858750314549981250000000*u^7 - 408189125742355713929598292979812500000000*u^8 - 
      2800658573206249810981949325748125000000000*u^9 - 13546413400567470467694028228068750000000000*u^10 
      - 45281483547662003448978304719187500000000000*u^11 - 
      99700849731404614792608938053125000000000000*u^12 - 
      130258675734559289250551648718750000000000000*u^13 - 
      76573875154345062238989360000000000000000000*u^14 := by
  simp only [L1, b0, b1, b2, b3, b4, b5, b6, zsmul_eq_mul]
  push_cast
  ring

private def L2 : R :=
  (379559864575424376749664000000:ℤ) • iter 0 +
  (4987090620856924896705686461440:ℤ) • iter 1 +
  (20745151588388712032718927897600:ℤ) • iter 2 +
  (40640625737051438038862920320000:ℤ) • iter 3 +
  (37243782793602292684373395200000:ℤ) • iter 4 +
  (14812733462227962279549120000000:ℤ) • iter 5 +
  (4779572091469515654996672000000:ℤ) • iter 6

set_option maxHeartbeats 1500000 in
private theorem l2 : L2 =
    123588516158172269963956385879040*u + 27348685725447882701232852271703040*u^2 + 
      2185894500511677910371680363189452800*u^3 + 93361154661694436329759285690076160000*u^4 + 
      2481080547168100371296674080031610880000*u^5 + 44295192560066448096869665936561689600000*u^6 + 
      554268071185535025411790867562246400000000*u^7 + 4970609584024806544810978702788180480000000*u^8 + 
      32184698289591261923966495786391475200000000*u^9 + 
      149473995766650588535662885220737792000000000*u^10 + 
      486237811756598895364189062063920640000000000*u^11 + 
      1053153887136769322364492967037760000000000000*u^12 + 
      1365604855871232860313214483923840000000000000*u^13 + 
      802784575798566200638289023795200000000000000*u^14 := by
  simp only [L2, b0, b1, b2, b3, b4, b5, b6, zsmul_eq_mul]
  push_cast
  ring

private def L3 : R :=
  (-346566352814500458680707645440:ℤ) • iter 0 +
  (-4959356985754711596981682864128:ℤ) • iter 1 +
  (-26289380760064738749814803333120:ℤ) • iter 2 +
  (-67294013753852303809427467960320:ℤ) • iter 3 +
  (-88487635841945537203840821166080:ℤ) • iter 4 +
  (-56703967918140590437579931123712:ℤ) • iter 5 +
  (-13698587302304384286028030279680:ℤ) • iter 6

set_option maxHeartbeats 1500000 in
private theorem l3 : L3 =
    -257779508914876766542353444372480*u - 73337443763448505851188158558371840*u^2 - 
      6469911894394528749841751703532339200*u^3 - 286138002483388592866570906062087782400*u^4 - 
      7643937343286341912691743400532439203840*u^5 - 135366404452365053347195193536749514260480*u^6 - 
      1671716637288679710509628549638666429399040*u^7 - 14784453160976185282386453804109208145100800*u^8 - 
      94535605457583516529886618392576803471360000*u^9 - 
      434602499419281405964126026062373393530880000*u^10 - 
      1403269656934563534521795738915014941081600000*u^11 - 
      3025060878863856255566085618792360837120000000*u^12 - 
      3913918857294882695919542146578422169600000000*u^13 - 
      2300836641034728071696125610623500288000000000*u^14 := by
  simp only [L3, b0, b1, b2, b3, b4, b5, b6, zsmul_eq_mul]
  push_cast
  ring

/- The two low-degree terms record the exceptional initial indices. -/
set_option maxHeartbeats 12000000 in
private theorem ode :
    L0 + X^1*L1 + X^2*L2 + X^3*L3 =
    (-10794816370863126334656000000:ℤ) • (X:R)^2 + (9626843133736123852241879040:ℤ) • (X:R)^3 := by
  let d : R := (1+6*u)^6
  let v : R := u*(1+5*u)^5
  have hd : d ≠ 0 := by
    intro hz
    have := congrArg constantCoeff hz
    simp [d,u] at this
  have h : X*d = v := curve
  apply mul_right_cancel₀ (pow_ne_zero 3 hd)
  simp only [zsmul_eq_mul]
  push_cast
  suffices hh : L0*d^3 + (X*d)*L1*d^2 + (X*d)^2*L2*d + (X*d)^3*L3 =
      (-10794816370863126334656000000:R)*(X*d)^2*d + 9626843133736123852241879040*(X*d)^3 by
    linear_combination hh
  rw [h,l0,l1,l2,l3]
  unfold v d
  ring

end
end Mathar386368

open Mathar386368

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386368_c2.main := by
  intro n hn
  have eq := congrArg (coeff n) ode
  simp only [map_add, map_zsmul, coeff_X_pow, if_neg (show n ≠ 2 by omega),
    if_neg (show n ≠ 3 by omega), smul_zero, add_zero] at eq
  have shift (j : ℕ) (f : R) (hj : j ≤ n) : coeff n (X^j*f) = coeff (n-j) f := by
    simpa only [Nat.sub_add_cancel hj] using coeff_X_pow_mul f j (n-j)
  rw [shift 1 L1 (by omega),shift 2 L2 (by omega),shift 3 L3 (by omega)] at eq
  simp only [L0,L1,L2,L3,map_add,map_zsmul,ci] at eq
  simp only [zsmul_eq_mul,Int.cast_id] at eq
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega)] at eq
  push_cast at eq
  linear_combination eq
