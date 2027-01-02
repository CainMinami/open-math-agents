import OMAReductions.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Four-cube sieve certificates for MSE 2751881 on (1200, 2400]

Adapts the square-root-of-2 modulo P certificate method from
proofs/mse-2751881.R3.H2.R1.H2.R1.H1.lean to (1200, 2400], using modular
Pell exponentiation so arbitrary prime witnesses q < 32768 verify in milliseconds.
-/

namespace OMA.FourCube_1200_2400

private def u : Zsqrtd 2 := ⟨3, 2⟩

private def pellMod (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % q, 0)
  | s + 1, n =>
    let (x, y) := pellMod q s (n / 2)
    let a := (x * x + 2 * y * y) % q
    let b := (2 * x * y) % q
    if n % 2 = 0 then (a, b) else ((17 * a + 24 * b) % q, (12 * a + 17 * b) % q)

private theorem pellMod_spec (q s n : ℕ) (hn : n < 2 ^ s) :
    (u ^ (2 * n)).re % (q : ℤ) = ((pellMod q s n).1 : ℤ) % (q : ℤ) ∧
    (u ^ (2 * n)).im % (q : ℤ) = ((pellMod q s n).2 : ℤ) % (q : ℤ) := by
  induction s generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    simp [pellMod, u]
  | succ s ih =>
    rw [pow_succ] at hn
    have e : 2 * n = 2 * (n / 2) + 2 * (n / 2) + 2 * (n % 2) := by omega
    obtain ⟨hre, him⟩ := ih (n / 2) (by omega)
    rw [e, pow_add, pow_add, pellMod]
    rcases hp : pellMod q s (n / 2) with ⟨x, y⟩
    rw [hp] at hre him
    set X := (u ^ (2 * (n / 2))).re
    set Y := (u ^ (2 * (n / 2))).im
    have hX : X ≡ (x : ℤ) [ZMOD (q : ℤ)] := hre
    have hY : Y ≡ (y : ℤ) [ZMOD (q : ℤ)] := him
    have ha : X * X + 2 * Y * Y ≡ ((x * x + 2 * y * y : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
      push_cast
      exact (hX.mul hX).add ((Int.ModEq.refl 2).mul hY |>.mul hY)
    have hb : 2 * X * Y ≡ ((2 * x * y : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
      push_cast
      exact ((Int.ModEq.refl 2).mul hX).mul hY
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h]
    · simp only [↓reduceIte, mul_zero, pow_zero, mul_one, Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor
      · exact ha.trans (by simp [Int.ModEq, Int.natCast_emod])
      · have h2 : X * Y + Y * X = 2 * X * Y := by ring
        rw [h2]
        exact hb.trans (by simp [Int.ModEq, Int.natCast_emod])
    · simp only [one_ne_zero, ↓reduceIte, mul_one]
      have hu2 : u ^ 2 = ⟨17, 12⟩ := by ext <;> norm_num [u, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
      rw [hu2]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      have h1 : (X * X + 2 * Y * Y) * 17 + 2 * (X * Y + Y * X) * 12 =
          17 * (X * X + 2 * Y * Y) + 24 * (2 * X * Y) := by ring
      have h2 : (X * X + 2 * Y * Y) * 12 + (X * Y + Y * X) * 17 =
          12 * (X * X + 2 * Y * Y) + 17 * (2 * X * Y) := by ring
      rw [h1, h2]
      have ha' : (X * X + 2 * Y * Y) ≡ (((x * x + 2 * y * y) % q : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
        ha.trans (by simp [Int.ModEq, Int.natCast_emod])
      have hb' : (2 * X * Y) ≡ (((2 * x * y) % q : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
        hb.trans (by simp [Int.ModEq, Int.natCast_emod])
      constructor
      · have hc := ((Int.ModEq.refl 17).mul ha').add ((Int.ModEq.refl 24).mul hb')
        exact hc.trans (by push_cast; simp [Int.ModEq, Int.natCast_emod])
      · have hc := ((Int.ModEq.refl 12).mul ha').add ((Int.ModEq.refl 17).mul hb')
        exact hc.trans (by push_cast; simp [Int.ModEq, Int.natCast_emod])

private def test (q d p : ℕ) : Prop := ¬ (q : ℤ) ∣ (u ^ (2 * (d / p))).im

private theorem order {q d p : ℕ} (h : d / p < 16384 ∧ (pellMod q 14 (d / p)).2 % q ≠ 0) :
    test q d p := by
  unfold test
  intro hd
  have hmod : (u ^ (2 * (d / p))).im % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd
  have him := (pellMod_spec q 14 (d / p) h.1).2
  rw [hmod] at him
  have h0 : ((pellMod q 14 (d / p)).2 % q : ℕ) = 0 := by
    have : (((pellMod q 14 (d / p)).2 % q : ℕ) : ℤ) = 0 := by
      rw [Int.natCast_emod]; exact him.symm
    exact Int.ofNat.inj this
  exact h.2 h0

private def every (f : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → f p

private theorem atom {f : ℕ → Prop} (m : ℕ) (h : m.Prime) (e : f m) : every f m := by
  intro p hp hd
  rwa [((Nat.dvd_prime h).mp hd).resolve_left hp.ne_one]

private theorem combine {f : ℕ → Prop} {a b : ℕ} (ha : every f a) (hb : every f b) :
    every f (a * b) := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

private def row (t : ℕ) : Prop :=
  ∃ q d P : ℕ, q.Prime ∧ t ^ 2 * q ^ 6 = 8 * t ^ 2 - 1 + 54 * P ∧
    ((q % 8 = 5 ∧ 2 * d = q + 1) ∨ (q % 8 = 7 ∧ 2 * d = q - 1)) ∧
    (IsSquare (P : ZMod q) ∧ (P : ZMod q) ≠ 0) ∧
    (∀ p ∈ d.primeFactors, ¬ (q : ℤ) ∣ ((⟨3, 2⟩ : Zsqrtd 2) ^ (2 * (d / p))).im) ∧
    (∀ p ∈ P.primeFactors, p % 8 = 3 ∨ p % 8 = 5 → Even (padicValNat p P))

private theorem certify (t q d P r z : ℕ) (hq : q.Prime)
    (h : t ^ 2 * q ^ 6 = 8 * t ^ 2 - 1 + 54 * P ∧
        ((q % 8 = 5 ∧ 2 * d = q + 1) ∨ (q % 8 = 7 ∧ 2 * d = q - 1)) ∧
        P % q = (r * r) % q ∧ ¬ q ∣ P ∧ 2 % P = (z * z) % P)
    (checks : every (test q d) d) : row t := by
  obtain ⟨he, hd, hr, hn, hz⟩ := h
  refine ⟨q, d, P, hq, he, hd, ⟨⟨r, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  · exact fun h0 => hn ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  · intro p hp
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp
    exact checks p pp dv
  · intro p hp hbad
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp
    have : Fact p.Prime := ⟨pp⟩
    have sq : IsSquare (2 : ZMod p) := by
      refine ⟨z, ?_⟩
      rw [← Nat.cast_mul, ← Nat.cast_ofNat (R := ZMod p) (n := 2)]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd dv hz)
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp sq
    omega

private theorem row1213 : row 1213 :=
  certify 1213 6301 3151 1705236891084651436212992567 5716 1691212137882381024186802571 (by norm_num) (by decide +kernel)
    (combine (atom 23 (by norm_num) (order (by decide +kernel))) (atom 137 (by norm_num) (order (by decide +kernel))))

private theorem row1217 : row 1217 :=
  certify 1217 919 459 16522678977769576372687 90 14300555277441357468457 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))))

private theorem row1231 : row 1231 :=
  certify 1231 1559 779 402901641852686849496991 176 126435505438887217728923 (by norm_num) (by decide +kernel)
    (combine (atom 19 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel))))

private theorem row1235 : row 1235 :=
  certify 1235 2957 1479 18882004748961866884723319 526 16416558866361698035385108 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 29 (by norm_num) (order (by decide +kernel)))))

private theorem row1249 : row 1249 :=
  certify 1249 383 191 91185075228489148903 219 41511034839175934275 (by norm_num) (by decide +kernel)
    (atom 191 (by norm_num) (order (by decide +kernel)))

private theorem row1253 : row 1253 :=
  certify 1253 4021 2011 122888946401928371488428167 2232 115667127609696358246779797 (by norm_num) (by decide +kernel)
    (atom 2011 (by norm_num) (order (by decide +kernel)))

private theorem row1267 : row 1267 :=
  certify 1267 2269 1135 4056639781475838653608487 1363 429754959180308733015099 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 227 (by norm_num) (order (by decide +kernel))))

private theorem row1271 : row 1271 :=
  certify 1271 503 251 484512796390259721703 469 98500031087821827148 (by norm_num) (by decide +kernel)
    (atom 251 (by norm_num) (order (by decide +kernel)))

private theorem row1285 : row 1285 :=
  certify 1285 101 51 32459418715980119 36 18681707264764378 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row1289 : row 1289 :=
  certify 1289 167 83 667437957843468983 99 198489228116131224 (by norm_num) (by decide +kernel)
    (atom 83 (by norm_num) (order (by decide +kernel)))

private theorem row1303 : row 1303 :=
  certify 1303 4271 2135 190841358829380430433718767 2182 31617598880934939493422377 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel)))))

private theorem row1307 : row 1307 :=
  certify 1307 101 51 33580383995006327 25 10238056534653184 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row1321 : row 1321 :=
  certify 1321 719 359 4464627373808051034511 400 1711627774417961314720 (by norm_num) (by decide +kernel)
    (atom 359 (by norm_num) (order (by decide +kernel)))

private theorem row1325 : row 1325 :=
  certify 1325 701 351 3857856813471040834919 629 2761612518028074877479 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

private theorem row1339 : row 1339 :=
  certify 1339 1861 931 1379258385374581354265591 1201 1196099032860651321485031 (by norm_num) (by decide +kernel)
    (combine (atom 7 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel)))))

private theorem row1343 : row 1343 :=
  certify 1343 11831 5915 91598211022283011027829615407 4413 31960357661245403560809332430 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

private theorem row1357 : row 1357 :=
  certify 1357 1741 871 949639044123408498063767 969 219360210890556256953080 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 67 (by norm_num) (order (by decide +kernel))))

private theorem row1361 : row 1361 :=
  certify 1361 1847 923 1361833029511735702086623 177 187957559666589374577193 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 71 (by norm_num) (order (by decide +kernel))))

private theorem row1375 : row 1375 :=
  certify 1375 4519 2259 298171194053861563001629919 3837 186068910763772822149202442 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 251 (by norm_num) (order (by decide +kernel)))))

private theorem row1379 : row 1379 :=
  certify 1379 37 19 90353528128223 8 83268710782490 (by norm_num) (by decide +kernel)
    (atom 19 (by norm_num) (order (by decide +kernel)))

private theorem row1393 : row 1393 :=
  certify 1393 151 75 425961312736770527 10 88578705416162568 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row1397 : row 1397 :=
  certify 1397 509 255 628500672074051161087 238 152570596307235169875 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel)))))

private theorem row1411 : row 1411 :=
  certify 1411 1597 799 611631387812551649136023 233 94624201514352036442252 (by norm_num) (by decide +kernel)
    (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 47 (by norm_num) (order (by decide +kernel))))

private theorem row1415 : row 1415 :=
  certify 1415 191 95 1800194055994863119 6 1493506242589520102 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row1429 : row 1429 :=
  certify 1429 397 199 148051815841154896303 96 118898793845339384819 (by norm_num) (by decide +kernel)
    (atom 199 (by norm_num) (order (by decide +kernel)))

private theorem row1433 : row 1433 :=
  certify 1433 631 315 2400351131548785755287 501 1152588388240545925204 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))))

private theorem row1447 : row 1447 :=
  certify 1447 911 455 22164276749818226973407 155 2790903690737992222835 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel)))))

private theorem row1451 : row 1451 :=
  certify 1451 5333 2667 896954818253901251704654903 1794 247058449631513461984684752 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 127 (by norm_num) (order (by decide +kernel)))))

private theorem row1465 : row 1465 :=
  certify 1465 6863 3431 4153033964627171210414416319 6438 2625994334610194501281783527 (by norm_num) (by decide +kernel)
    (combine (atom 47 (by norm_num) (order (by decide +kernel))) (atom 73 (by norm_num) (order (by decide +kernel))))

private theorem row1469 : row 1469 :=
  certify 1469 349 175 72210839420286903031 173 43859207990678294733 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel)))))

private theorem row1483 : row 1483 :=
  certify 1483 2341 1171 6703429162750080448179047 1282 2763996878303386705429751 (by norm_num) (by decide +kernel)
    (atom 1171 (by norm_num) (order (by decide +kernel)))

private theorem row1487 : row 1487 :=
  certify 1487 991 495 38785563376313857657207 672 16418147501930225337813 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel))))))

private theorem row1501 : row 1501 :=
  certify 1501 461 231 400472940843808044551 289 42633792755044669915 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel)))))

private theorem row1505 : row 1505 :=
  certify 1505 887 443 20427769981990447613519 569 11817571741427170052433 (by norm_num) (by decide +kernel)
    (atom 443 (by norm_num) (order (by decide +kernel)))

private theorem row1519 : row 1519 :=
  certify 1519 1823 911 1568345708273851336516823 1505 780497336134015886777642 (by norm_num) (by decide +kernel)
    (atom 911 (by norm_num) (order (by decide +kernel)))

private theorem row1523 : row 1523 :=
  certify 1523 101 51 45596792099719087 37 11589902372431562 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row1537 : row 1537 :=
  certify 1537 1511 755 520643872140970646740927 952 224309637969313270614498 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 151 (by norm_num) (order (by decide +kernel))))

private theorem row1541 : row 1541 :=
  certify 1541 1621 811 797828611331311019823751 103 494456626310759980043339 (by norm_num) (by decide +kernel)
    (atom 811 (by norm_num) (order (by decide +kernel)))

private theorem row1555 : row 1555 :=
  certify 1555 2333 1167 7220303607593723025776519 742 204883136414290250897994 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 389 (by norm_num) (order (by decide +kernel))))

private theorem row1559 : row 1559 :=
  certify 1559 23 11 6662933260903 1 5247803615461 (by norm_num) (by decide +kernel)
    (atom 11 (by norm_num) (order (by decide +kernel)))

private theorem row1573 : row 1573 :=
  certify 1573 5 3 715585111 1 99868016 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row1577 : row 1577 :=
  certify 1577 1231 615 160257345354132520385167 1020 142125643823790196533352 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel)))))

private theorem row1591 : row 1591 :=
  certify 1591 359 179 100349055902188056631 8 42606873757084700407 (by norm_num) (by decide +kernel)
    (atom 179 (by norm_num) (order (by decide +kernel)))

private theorem row1595 : row 1595 :=
  certify 1595 3221 1611 52610443623121379804979719 2227 44974341563636268180125876 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 179 (by norm_num) (order (by decide +kernel)))))

private theorem row1609 : row 1609 :=
  certify 1609 2383 1191 8779354434801797634355823 1922 7872985750482826239104480 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 397 (by norm_num) (order (by decide +kernel))))

private theorem row1613 : row 1613 :=
  certify 1613 1669 835 1041389021674672874872847 506 214542933715568549576374 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 167 (by norm_num) (order (by decide +kernel))))

private theorem row1627 : row 1627 :=
  certify 1627 1229 615 168924500482218096979807 92 160578934684129676074902 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel)))))

private theorem row1631 : row 1631 :=
  certify 1631 1087 543 81262733467454279814503 324 55822943894520684281669 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 181 (by norm_num) (order (by decide +kernel))))

private theorem row1645 : row 1645 :=
  certify 1645 1637 819 964339866596626160317519 18 233253269259978917749416 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

private theorem row1649 : row 1649 :=
  certify 1649 647 323 3693798796655062284143 576 3594328779745279628357 (by norm_num) (by decide +kernel)
    (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row1663 : row 1663 :=
  certify 1663 1231 615 178212866685652433289847 364 67321077901843913037481 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel)))))

private theorem row1667 : row 1667 :=
  certify 1667 5 3 803664991 1 137348428 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row1681 : row 1681 :=
  certify 1681 5279 2639 1132535017419133745314077911 434 108490124623243710870482950 (by norm_num) (by decide +kernel)
    (combine (atom 7 (by norm_num) (order (by decide +kernel))) (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 29 (by norm_num) (order (by decide +kernel)))))

private theorem row1685 : row 1685 :=
  certify 1685 1069 535 78464332014077890983119 80 9224603333641483840811 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 107 (by norm_num) (order (by decide +kernel))))

private theorem row1699 : row 1699 :=
  certify 1699 7669 3835 10874903817083399998035104431 6590 9060890142436201668090138595 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 59 (by norm_num) (order (by decide +kernel)))))

private theorem row1703 : row 1703 :=
  certify 1703 4519 2259 457393074002383227647679527 3710 324139760615164265559482251 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 251 (by norm_num) (order (by decide +kernel)))))

private theorem row1717 : row 1717 :=
  certify 1717 61 31 2812715720480767 21 84153662501351 (by norm_num) (by decide +kernel)
    (atom 31 (by norm_num) (order (by decide +kernel)))

private theorem row1721 : row 1721 :=
  certify 1721 31 15 48678606784111 2 18150970001459 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))

private theorem row1735 : row 1735 :=
  certify 1735 23 11 8252246479319 8 7260899792338 (by norm_num) (by decide +kernel)
    (atom 11 (by norm_num) (order (by decide +kernel)))

private theorem row1739 : row 1739 :=
  certify 1739 349 175 101194746299176606751 146 523263990606640574 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel)))))

private theorem row1753 : row 1753 :=
  certify 1753 271 135 22541655985639059167 63 14070698758777374628 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))))

private theorem row1757 : row 1757 :=
  certify 1757 829 415 18555683082133170011447 793 7616571289698980556190 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 83 (by norm_num) (order (by decide +kernel))))

private theorem row1771 : row 1771 :=
  certify 1771 61 31 2992418786224031 29 591637513787661 (by norm_num) (by decide +kernel)
    (atom 31 (by norm_num) (order (by decide +kernel)))

private theorem row1775 : row 1775 :=
  certify 1775 167 83 1265615490824719919 75 1170244680406100440 (by norm_num) (by decide +kernel)
    (atom 83 (by norm_num) (order (by decide +kernel)))

private theorem row1789 : row 1789 :=
  certify 1789 149 75 648551595063874351 115 331547644163546595 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row1793 : row 1793 :=
  certify 1793 439 219 426141608437346879087 292 206298870446787082323 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 73 (by norm_num) (order (by decide +kernel))))

private theorem row1807 : row 1807 :=
  certify 1807 71 35 7745913406419247 29 1482036744727885 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))

private theorem row1811 : row 1811 :=
  certify 1811 829 415 19713798995032758625831 717 5548176714705323760157 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 83 (by norm_num) (order (by decide +kernel))))

private theorem row1825 : row 1825 :=
  certify 1825 3863 1931 204965245292979344525239919 1659 94345619753790561757977917 (by norm_num) (by decide +kernel)
    (atom 1931 (by norm_num) (order (by decide +kernel)))

private theorem row1829 : row 1829 :=
  certify 1829 373 187 166834798820513108743 94 135259648406046355125 (by norm_num) (by decide +kernel)
    (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row1843 : row 1843 :=
  certify 1843 149 75 688294851626380127 75 628503415696617167 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row1847 : row 1847 :=
  certify 1847 479 239 763050201803852751967 61 687662226702548913995 (by norm_num) (by decide +kernel)
    (atom 239 (by norm_num) (order (by decide +kernel)))

private theorem row1861 : row 1861 :=
  certify 1861 37 19 164554335645143 19 57845683789044 (by norm_num) (by decide +kernel)
    (atom 19 (by norm_num) (order (by decide +kernel)))

private theorem row1865 : row 1865 :=
  certify 1865 503 251 1043210195373592177319 143 106084382652780885814 (by norm_num) (by decide +kernel)
    (atom 251 (by norm_num) (order (by decide +kernel)))

private theorem row1879 : row 1879 :=
  certify 1879 7 3 7691632183 2 4834893512 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row1883 : row 1883 :=
  certify 1883 661 331 5476658197578454646567 418 2775172321673566238412 (by norm_num) (by decide +kernel)
    (atom 331 (by norm_num) (order (by decide +kernel)))

private theorem row1897 : row 1897 :=
  certify 1897 4271 2135 404499817974600135458496367 1825 314872581869361778116738095 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel)))))

private theorem row1901 : row 1901 :=
  certify 1901 997 499 65726638853110405531343 113 20367362664972752826020 (by norm_num) (by decide +kernel)
    (atom 499 (by norm_num) (order (by decide +kernel)))

private theorem row1915 : row 1915 :=
  certify 1915 757 379 12779653353151231681319 82 7979288942162016598208 (by norm_num) (by decide +kernel)
    (atom 379 (by norm_num) (order (by decide +kernel)))

private theorem row1919 : row 1919 :=
  certify 1919 1367 683 445007445247644462276943 64 44161085174435742675454 (by norm_num) (by decide +kernel)
    (atom 683 (by norm_num) (order (by decide +kernel)))

private theorem row1933 : row 1933 :=
  certify 1933 3301 1651 89524745322323763088786607 714 39203413731555855284203248 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 127 (by norm_num) (order (by decide +kernel))))

private theorem row1937 : row 1937 :=
  certify 1937 12479 6239 262388133330060947812606959287 7206 259150314495900158573470779289 (by norm_num) (by decide +kernel)
    (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 367 (by norm_num) (order (by decide +kernel))))

private theorem row1951 : row 1951 :=
  certify 1951 311 155 63779794136517108751 63 39394400280155188241 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 31 (by norm_num) (order (by decide +kernel))))

private theorem row1955 : row 1955 :=
  certify 1955 317 159 71821643177629742519 23 12083817450966437173 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 53 (by norm_num) (order (by decide +kernel))))

private theorem row1969 : row 1969 :=
  certify 1969 71 35 9197033422585711 48 3919828856979553 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))

private theorem row1973 : row 1973 :=
  certify 1973 181 91 2534730904107750967 3 472327878940567936 (by norm_num) (by decide +kernel)
    (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))

private theorem row1987 : row 1987 :=
  certify 1987 2621 1311 23703042765322903038627287 608 9956457461112362287215973 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 19 (by norm_num) (order (by decide +kernel))) (atom 23 (by norm_num) (order (by decide +kernel)))))

private theorem row1991 : row 1991 :=
  certify 1991 1759 879 2174421817425066355459631 172 875779513279863369145478 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 293 (by norm_num) (order (by decide +kernel))))

private theorem row2005 : row 2005 :=
  certify 2005 733 367 11546725512508353739519 182 10332902349407701202647 (by norm_num) (by decide +kernel)
    (atom 367 (by norm_num) (order (by decide +kernel)))

private theorem row2009 : row 2009 :=
  certify 2009 2927 1463 47000496776163833593163903 2284 18073029794897742240191324 (by norm_num) (by decide +kernel)
    (combine (atom 7 (by norm_num) (order (by decide +kernel))) (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel)))))

private theorem row2023 : row 2023 :=
  certify 2023 271 135 30020211730343592607 176 28185400690917894288 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))))

private theorem row2027 : row 2027 :=
  certify 2027 1621 811 1380421855569942318639607 358 271181179783410160451409 (by norm_num) (by decide +kernel)
    (atom 811 (by norm_num) (order (by decide +kernel)))

private theorem row2041 : row 2041 :=
  certify 2041 263 131 25528584834115068583 103 23512342263920667931 (by norm_num) (by decide +kernel)
    (atom 131 (by norm_num) (order (by decide +kernel)))

private theorem row2045 : row 2045 :=
  certify 2045 1093 547 132042529856341844255519 648 35085543677778721378161 (by norm_num) (by decide +kernel)
    (atom 547 (by norm_num) (order (by decide +kernel)))

private theorem row2059 : row 2059 :=
  certify 2059 157 79 1175755036741283743 112 258984530113718704 (by norm_num) (by decide +kernel)
    (atom 79 (by norm_num) (order (by decide +kernel)))

private theorem row2063 : row 2063 :=
  certify 2063 1231 615 274254027296107781384647 620 35415088473483823792248 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel)))))

private theorem row2077 : row 2077 :=
  certify 2077 109 55 133979459333809127 62 28657342155394394 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel))))

private theorem row2081 : row 2081 :=
  certify 2081 1223 611 268354660970900619983423 100 266856845021012556016738 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 47 (by norm_num) (order (by decide +kernel))))

private theorem row2095 : row 2095 :=
  certify 2095 1487 743 878698946907129327964519 1338 438367982778677991009585 (by norm_num) (by decide +kernel)
    (atom 743 (by norm_num) (order (by decide +kernel)))

private theorem row2099 : row 2099 :=
  certify 2099 877 439 37121770165722072438583 442 27102962449334883934551 (by norm_num) (by decide +kernel)
    (atom 439 (by norm_num) (order (by decide +kernel)))

private theorem row2113 : row 2113 :=
  certify 2113 4271 2135 501860093107819569225468887 1224 234983388749885877377013767 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel)))))

private theorem row2117 : row 2117 :=
  certify 2117 61 31 4275894352105967 10 3731173877597149 (by norm_num) (by decide +kernel)
    (atom 31 (by norm_num) (order (by decide +kernel)))

private theorem row2131 : row 2131 :=
  certify 2131 37 19 215766234609103 22 194199557542863 (by norm_num) (by decide +kernel)
    (atom 19 (by norm_num) (order (by decide +kernel)))

private theorem row2135 : row 2135 :=
  certify 2135 271 135 33436263888306087119 174 20182839303743473641 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))))

private theorem row2149 : row 2149 :=
  certify 2149 173 87 2292744656425366783 87 247884786852006243 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 29 (by norm_num) (order (by decide +kernel))))

private theorem row2153 : row 2153 :=
  certify 2153 6079 3039 4331987154247646392672054367 4590 3342377873147582900935996248 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 1013 (by norm_num) (order (by decide +kernel))))

private theorem row2167 : row 2167 :=
  certify 2167 311 155 78683994068921059367 90 32470795523266116968 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 31 (by norm_num) (order (by decide +kernel))))

private theorem row2171 : row 2171 :=
  certify 2171 1789 895 2861461654784856162757231 280 2402211002178573153094260 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 179 (by norm_num) (order (by decide +kernel))))

private theorem row2185 : row 2185 :=
  certify 2185 719 359 12214690442069121843119 350 6485479877137816556082 (by norm_num) (by decide +kernel)
    (atom 359 (by norm_num) (order (by decide +kernel)))

private theorem row2189 : row 2189 :=
  certify 2189 3581 1791 187121499649128203279596871 1771 41408495698949643914019513 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 199 (by norm_num) (order (by decide +kernel)))))

private theorem row2203 : row 2203 :=
  certify 2203 9029 4515 48693742255212068703623271767 3460 20068501888619647145800204153 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 43 (by norm_num) (order (by decide +kernel))))))

private theorem row2207 : row 2207 :=
  certify 2207 31 15 80053636632007 1 18301500001271 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))

private theorem row2221 : row 2221 :=
  certify 2221 157 79 1368047799056986183 16 72220689319944192 (by norm_num) (by decide +kernel)
    (atom 79 (by norm_num) (order (by decide +kernel)))

private theorem row2225 : row 2225 :=
  certify 2225 1847 923 3639717220571670115569919 566 10724925375785013443507 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 71 (by norm_num) (order (by decide +kernel))))

private theorem row2239 : row 2239 :=
  certify 2239 1871 935 3982512543375867779909431 1475 836929332862295650064321 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel)))))

private theorem row2243 : row 2243 :=
  certify 2243 2341 1171 15334628866794963958229567 95 9581656386017649069272122 (by norm_num) (by decide +kernel)
    (atom 1171 (by norm_num) (order (by decide +kernel)))

private theorem row2257 : row 2257 :=
  certify 2257 191 95 4580043067460738167 160 3212181509038428073 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row2261 : row 2261 :=
  certify 2261 13 7 456947976943 9 24426249189 (by norm_num) (by decide +kernel)
    (atom 7 (by norm_num) (order (by decide +kernel)))

private theorem row2275 : row 2275 :=
  certify 2275 1741 871 2669080478330497400574919 1106 2067049518178536085693819 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 67 (by norm_num) (order (by decide +kernel))))

private theorem row2279 : row 2279 :=
  certify 2279 1951 975 5304427365403131231090191 560 1252583840260131765429998 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

private theorem row2293 : row 2293 :=
  certify 2293 3061 1531 80092956867764016094156087 343 381638653601244633717001 (by norm_num) (by decide +kernel)
    (atom 1531 (by norm_num) (order (by decide +kernel)))

private theorem row2297 : row 2297 :=
  certify 2297 991 495 92548664781469694354287 601 8843205183216188871607 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel))))))

private theorem row2311 : row 2311 :=
  certify 2311 2711 1355 39262977994581581513917591 367 1070182803572112566634286 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 271 (by norm_num) (order (by decide +kernel))))

private theorem row2315 : row 2315 :=
  certify 2315 5 3 1549907719 3 278800015 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row2329 : row 2329 :=
  certify 2329 23 11 14870042503543 6 3423843935814 (by norm_num) (by decide +kernel)
    (atom 11 (by norm_num) (order (by decide +kernel)))

private theorem row2333 : row 2333 :=
  certify 2333 101 51 106995117610018207 44 100252588071199683 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row2347 : row 2347 :=
  certify 2347 541 271 2557502164919698599487 383 563171599521369266789 (by norm_num) (by decide +kernel)
    (atom 271 (by norm_num) (order (by decide +kernel)))

private theorem row2351 : row 2351 :=
  certify 2351 919 459 61660148558666616453631 162 57380364077915319751530 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))))

private theorem row2365 : row 2365 :=
  certify 2365 421 211 576714811500112317119 320 59721364973423212101 (by norm_num) (by decide +kernel)
    (atom 211 (by norm_num) (order (by decide +kernel)))

private theorem row2369 : row 2369 :=
  certify 2369 23 11 15385207369423 16 13000679543299 (by norm_num) (by decide +kernel)
    (atom 11 (by norm_num) (order (by decide +kernel)))

private theorem row2383 : row 2383 :=
  certify 2383 21839 10919 11409084972109636515250243442567 16733 9958737286971565209023449671127 (by norm_num) (by decide +kernel)
    (combine (atom 61 (by norm_num) (order (by decide +kernel))) (atom 179 (by norm_num) (order (by decide +kernel))))

private theorem row2387 : row 2387 :=
  certify 2387 3701 1851 271159977225397392962124767 2073 76684403816414966039157165 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 617 (by norm_num) (order (by decide +kernel))))

end OMA.FourCube_1200_2400

open OMA.FourCube_1200_2400 in
theorem OMA.solution : OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t hlo hhi hr ho
  change row t
  by_cases h : t ≤ 1793
  ·
    by_cases h : t ≤ 1501
    ·
      by_cases h : t ≤ 1343
      ·
        by_cases h : t ≤ 1271
        ·
          by_cases h : t ≤ 1235
          ·
            by_cases h : t ≤ 1217
            ·
              by_cases h : t ≤ 1213
              ·
                have ht : t = 1213 := by omega
                subst ht; exact row1213
              ·
                have ht : t = 1217 := by omega
                subst ht; exact row1217
            ·
              by_cases h : t ≤ 1231
              ·
                have ht : t = 1231 := by omega
                subst ht; exact row1231
              ·
                have ht : t = 1235 := by omega
                subst ht; exact row1235
          ·
            by_cases h : t ≤ 1253
            ·
              by_cases h : t ≤ 1249
              ·
                have ht : t = 1249 := by omega
                subst ht; exact row1249
              ·
                have ht : t = 1253 := by omega
                subst ht; exact row1253
            ·
              by_cases h : t ≤ 1267
              ·
                have ht : t = 1267 := by omega
                subst ht; exact row1267
              ·
                have ht : t = 1271 := by omega
                subst ht; exact row1271
        ·
          by_cases h : t ≤ 1307
          ·
            by_cases h : t ≤ 1289
            ·
              by_cases h : t ≤ 1285
              ·
                have ht : t = 1285 := by omega
                subst ht; exact row1285
              ·
                have ht : t = 1289 := by omega
                subst ht; exact row1289
            ·
              by_cases h : t ≤ 1303
              ·
                have ht : t = 1303 := by omega
                subst ht; exact row1303
              ·
                have ht : t = 1307 := by omega
                subst ht; exact row1307
          ·
            by_cases h : t ≤ 1325
            ·
              by_cases h : t ≤ 1321
              ·
                have ht : t = 1321 := by omega
                subst ht; exact row1321
              ·
                have ht : t = 1325 := by omega
                subst ht; exact row1325
            ·
              by_cases h : t ≤ 1339
              ·
                have ht : t = 1339 := by omega
                subst ht; exact row1339
              ·
                have ht : t = 1343 := by omega
                subst ht; exact row1343
      ·
        by_cases h : t ≤ 1415
        ·
          by_cases h : t ≤ 1379
          ·
            by_cases h : t ≤ 1361
            ·
              by_cases h : t ≤ 1357
              ·
                have ht : t = 1357 := by omega
                subst ht; exact row1357
              ·
                have ht : t = 1361 := by omega
                subst ht; exact row1361
            ·
              by_cases h : t ≤ 1375
              ·
                have ht : t = 1375 := by omega
                subst ht; exact row1375
              ·
                have ht : t = 1379 := by omega
                subst ht; exact row1379
          ·
            by_cases h : t ≤ 1397
            ·
              by_cases h : t ≤ 1393
              ·
                have ht : t = 1393 := by omega
                subst ht; exact row1393
              ·
                have ht : t = 1397 := by omega
                subst ht; exact row1397
            ·
              by_cases h : t ≤ 1411
              ·
                have ht : t = 1411 := by omega
                subst ht; exact row1411
              ·
                have ht : t = 1415 := by omega
                subst ht; exact row1415
        ·
          by_cases h : t ≤ 1451
          ·
            by_cases h : t ≤ 1433
            ·
              by_cases h : t ≤ 1429
              ·
                have ht : t = 1429 := by omega
                subst ht; exact row1429
              ·
                have ht : t = 1433 := by omega
                subst ht; exact row1433
            ·
              by_cases h : t ≤ 1447
              ·
                have ht : t = 1447 := by omega
                subst ht; exact row1447
              ·
                have ht : t = 1451 := by omega
                subst ht; exact row1451
          ·
            by_cases h : t ≤ 1469
            ·
              by_cases h : t ≤ 1465
              ·
                have ht : t = 1465 := by omega
                subst ht; exact row1465
              ·
                have ht : t = 1469 := by omega
                subst ht; exact row1469
            ·
              by_cases h : t ≤ 1483
              ·
                have ht : t = 1483 := by omega
                subst ht; exact row1483
              ·
                by_cases h : t ≤ 1487
                ·
                  have ht : t = 1487 := by omega
                  subst ht; exact row1487
                ·
                  have ht : t = 1501 := by omega
                  subst ht; exact row1501
    ·
      by_cases h : t ≤ 1645
      ·
        by_cases h : t ≤ 1573
        ·
          by_cases h : t ≤ 1537
          ·
            by_cases h : t ≤ 1519
            ·
              by_cases h : t ≤ 1505
              ·
                have ht : t = 1505 := by omega
                subst ht; exact row1505
              ·
                have ht : t = 1519 := by omega
                subst ht; exact row1519
            ·
              by_cases h : t ≤ 1523
              ·
                have ht : t = 1523 := by omega
                subst ht; exact row1523
              ·
                have ht : t = 1537 := by omega
                subst ht; exact row1537
          ·
            by_cases h : t ≤ 1555
            ·
              by_cases h : t ≤ 1541
              ·
                have ht : t = 1541 := by omega
                subst ht; exact row1541
              ·
                have ht : t = 1555 := by omega
                subst ht; exact row1555
            ·
              by_cases h : t ≤ 1559
              ·
                have ht : t = 1559 := by omega
                subst ht; exact row1559
              ·
                have ht : t = 1573 := by omega
                subst ht; exact row1573
        ·
          by_cases h : t ≤ 1609
          ·
            by_cases h : t ≤ 1591
            ·
              by_cases h : t ≤ 1577
              ·
                have ht : t = 1577 := by omega
                subst ht; exact row1577
              ·
                have ht : t = 1591 := by omega
                subst ht; exact row1591
            ·
              by_cases h : t ≤ 1595
              ·
                have ht : t = 1595 := by omega
                subst ht; exact row1595
              ·
                have ht : t = 1609 := by omega
                subst ht; exact row1609
          ·
            by_cases h : t ≤ 1627
            ·
              by_cases h : t ≤ 1613
              ·
                have ht : t = 1613 := by omega
                subst ht; exact row1613
              ·
                have ht : t = 1627 := by omega
                subst ht; exact row1627
            ·
              by_cases h : t ≤ 1631
              ·
                have ht : t = 1631 := by omega
                subst ht; exact row1631
              ·
                have ht : t = 1645 := by omega
                subst ht; exact row1645
      ·
        by_cases h : t ≤ 1717
        ·
          by_cases h : t ≤ 1681
          ·
            by_cases h : t ≤ 1663
            ·
              by_cases h : t ≤ 1649
              ·
                have ht : t = 1649 := by omega
                subst ht; exact row1649
              ·
                have ht : t = 1663 := by omega
                subst ht; exact row1663
            ·
              by_cases h : t ≤ 1667
              ·
                have ht : t = 1667 := by omega
                subst ht; exact row1667
              ·
                have ht : t = 1681 := by omega
                subst ht; exact row1681
          ·
            by_cases h : t ≤ 1699
            ·
              by_cases h : t ≤ 1685
              ·
                have ht : t = 1685 := by omega
                subst ht; exact row1685
              ·
                have ht : t = 1699 := by omega
                subst ht; exact row1699
            ·
              by_cases h : t ≤ 1703
              ·
                have ht : t = 1703 := by omega
                subst ht; exact row1703
              ·
                have ht : t = 1717 := by omega
                subst ht; exact row1717
        ·
          by_cases h : t ≤ 1753
          ·
            by_cases h : t ≤ 1735
            ·
              by_cases h : t ≤ 1721
              ·
                have ht : t = 1721 := by omega
                subst ht; exact row1721
              ·
                have ht : t = 1735 := by omega
                subst ht; exact row1735
            ·
              by_cases h : t ≤ 1739
              ·
                have ht : t = 1739 := by omega
                subst ht; exact row1739
              ·
                have ht : t = 1753 := by omega
                subst ht; exact row1753
          ·
            by_cases h : t ≤ 1771
            ·
              by_cases h : t ≤ 1757
              ·
                have ht : t = 1757 := by omega
                subst ht; exact row1757
              ·
                have ht : t = 1771 := by omega
                subst ht; exact row1771
            ·
              by_cases h : t ≤ 1775
              ·
                have ht : t = 1775 := by omega
                subst ht; exact row1775
              ·
                by_cases h : t ≤ 1789
                ·
                  have ht : t = 1789 := by omega
                  subst ht; exact row1789
                ·
                  have ht : t = 1793 := by omega
                  subst ht; exact row1793
  ·
    by_cases h : t ≤ 2095
    ·
      by_cases h : t ≤ 1937
      ·
        by_cases h : t ≤ 1865
        ·
          by_cases h : t ≤ 1829
          ·
            by_cases h : t ≤ 1811
            ·
              by_cases h : t ≤ 1807
              ·
                have ht : t = 1807 := by omega
                subst ht; exact row1807
              ·
                have ht : t = 1811 := by omega
                subst ht; exact row1811
            ·
              by_cases h : t ≤ 1825
              ·
                have ht : t = 1825 := by omega
                subst ht; exact row1825
              ·
                have ht : t = 1829 := by omega
                subst ht; exact row1829
          ·
            by_cases h : t ≤ 1847
            ·
              by_cases h : t ≤ 1843
              ·
                have ht : t = 1843 := by omega
                subst ht; exact row1843
              ·
                have ht : t = 1847 := by omega
                subst ht; exact row1847
            ·
              by_cases h : t ≤ 1861
              ·
                have ht : t = 1861 := by omega
                subst ht; exact row1861
              ·
                have ht : t = 1865 := by omega
                subst ht; exact row1865
        ·
          by_cases h : t ≤ 1901
          ·
            by_cases h : t ≤ 1883
            ·
              by_cases h : t ≤ 1879
              ·
                have ht : t = 1879 := by omega
                subst ht; exact row1879
              ·
                have ht : t = 1883 := by omega
                subst ht; exact row1883
            ·
              by_cases h : t ≤ 1897
              ·
                have ht : t = 1897 := by omega
                subst ht; exact row1897
              ·
                have ht : t = 1901 := by omega
                subst ht; exact row1901
          ·
            by_cases h : t ≤ 1919
            ·
              by_cases h : t ≤ 1915
              ·
                have ht : t = 1915 := by omega
                subst ht; exact row1915
              ·
                have ht : t = 1919 := by omega
                subst ht; exact row1919
            ·
              by_cases h : t ≤ 1933
              ·
                have ht : t = 1933 := by omega
                subst ht; exact row1933
              ·
                have ht : t = 1937 := by omega
                subst ht; exact row1937
      ·
        by_cases h : t ≤ 2009
        ·
          by_cases h : t ≤ 1973
          ·
            by_cases h : t ≤ 1955
            ·
              by_cases h : t ≤ 1951
              ·
                have ht : t = 1951 := by omega
                subst ht; exact row1951
              ·
                have ht : t = 1955 := by omega
                subst ht; exact row1955
            ·
              by_cases h : t ≤ 1969
              ·
                have ht : t = 1969 := by omega
                subst ht; exact row1969
              ·
                have ht : t = 1973 := by omega
                subst ht; exact row1973
          ·
            by_cases h : t ≤ 1991
            ·
              by_cases h : t ≤ 1987
              ·
                have ht : t = 1987 := by omega
                subst ht; exact row1987
              ·
                have ht : t = 1991 := by omega
                subst ht; exact row1991
            ·
              by_cases h : t ≤ 2005
              ·
                have ht : t = 2005 := by omega
                subst ht; exact row2005
              ·
                have ht : t = 2009 := by omega
                subst ht; exact row2009
        ·
          by_cases h : t ≤ 2045
          ·
            by_cases h : t ≤ 2027
            ·
              by_cases h : t ≤ 2023
              ·
                have ht : t = 2023 := by omega
                subst ht; exact row2023
              ·
                have ht : t = 2027 := by omega
                subst ht; exact row2027
            ·
              by_cases h : t ≤ 2041
              ·
                have ht : t = 2041 := by omega
                subst ht; exact row2041
              ·
                have ht : t = 2045 := by omega
                subst ht; exact row2045
          ·
            by_cases h : t ≤ 2063
            ·
              by_cases h : t ≤ 2059
              ·
                have ht : t = 2059 := by omega
                subst ht; exact row2059
              ·
                have ht : t = 2063 := by omega
                subst ht; exact row2063
            ·
              by_cases h : t ≤ 2077
              ·
                have ht : t = 2077 := by omega
                subst ht; exact row2077
              ·
                by_cases h : t ≤ 2081
                ·
                  have ht : t = 2081 := by omega
                  subst ht; exact row2081
                ·
                  have ht : t = 2095 := by omega
                  subst ht; exact row2095
    ·
      by_cases h : t ≤ 2239
      ·
        by_cases h : t ≤ 2167
        ·
          by_cases h : t ≤ 2131
          ·
            by_cases h : t ≤ 2113
            ·
              by_cases h : t ≤ 2099
              ·
                have ht : t = 2099 := by omega
                subst ht; exact row2099
              ·
                have ht : t = 2113 := by omega
                subst ht; exact row2113
            ·
              by_cases h : t ≤ 2117
              ·
                have ht : t = 2117 := by omega
                subst ht; exact row2117
              ·
                have ht : t = 2131 := by omega
                subst ht; exact row2131
          ·
            by_cases h : t ≤ 2149
            ·
              by_cases h : t ≤ 2135
              ·
                have ht : t = 2135 := by omega
                subst ht; exact row2135
              ·
                have ht : t = 2149 := by omega
                subst ht; exact row2149
            ·
              by_cases h : t ≤ 2153
              ·
                have ht : t = 2153 := by omega
                subst ht; exact row2153
              ·
                have ht : t = 2167 := by omega
                subst ht; exact row2167
        ·
          by_cases h : t ≤ 2203
          ·
            by_cases h : t ≤ 2185
            ·
              by_cases h : t ≤ 2171
              ·
                have ht : t = 2171 := by omega
                subst ht; exact row2171
              ·
                have ht : t = 2185 := by omega
                subst ht; exact row2185
            ·
              by_cases h : t ≤ 2189
              ·
                have ht : t = 2189 := by omega
                subst ht; exact row2189
              ·
                have ht : t = 2203 := by omega
                subst ht; exact row2203
          ·
            by_cases h : t ≤ 2221
            ·
              by_cases h : t ≤ 2207
              ·
                have ht : t = 2207 := by omega
                subst ht; exact row2207
              ·
                have ht : t = 2221 := by omega
                subst ht; exact row2221
            ·
              by_cases h : t ≤ 2225
              ·
                have ht : t = 2225 := by omega
                subst ht; exact row2225
              ·
                have ht : t = 2239 := by omega
                subst ht; exact row2239
      ·
        by_cases h : t ≤ 2311
        ·
          by_cases h : t ≤ 2275
          ·
            by_cases h : t ≤ 2257
            ·
              by_cases h : t ≤ 2243
              ·
                have ht : t = 2243 := by omega
                subst ht; exact row2243
              ·
                have ht : t = 2257 := by omega
                subst ht; exact row2257
            ·
              by_cases h : t ≤ 2261
              ·
                have ht : t = 2261 := by omega
                subst ht; exact row2261
              ·
                have ht : t = 2275 := by omega
                subst ht; exact row2275
          ·
            by_cases h : t ≤ 2293
            ·
              by_cases h : t ≤ 2279
              ·
                have ht : t = 2279 := by omega
                subst ht; exact row2279
              ·
                have ht : t = 2293 := by omega
                subst ht; exact row2293
            ·
              by_cases h : t ≤ 2297
              ·
                have ht : t = 2297 := by omega
                subst ht; exact row2297
              ·
                have ht : t = 2311 := by omega
                subst ht; exact row2311
        ·
          by_cases h : t ≤ 2347
          ·
            by_cases h : t ≤ 2329
            ·
              by_cases h : t ≤ 2315
              ·
                have ht : t = 2315 := by omega
                subst ht; exact row2315
              ·
                have ht : t = 2329 := by omega
                subst ht; exact row2329
            ·
              by_cases h : t ≤ 2333
              ·
                have ht : t = 2333 := by omega
                subst ht; exact row2333
              ·
                have ht : t = 2347 := by omega
                subst ht; exact row2347
          ·
            by_cases h : t ≤ 2365
            ·
              by_cases h : t ≤ 2351
              ·
                have ht : t = 2351 := by omega
                subst ht; exact row2351
              ·
                have ht : t = 2365 := by omega
                subst ht; exact row2365
            ·
              by_cases h : t ≤ 2369
              ·
                have ht : t = 2369 := by omega
                subst ht; exact row2369
              ·
                by_cases h : t ≤ 2383
                ·
                  have ht : t = 2383 := by omega
                  subst ht; exact row2383
                ·
                  have ht : t = 2387 := by omega
                  subst ht; exact row2387
