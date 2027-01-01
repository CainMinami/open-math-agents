import OMAReductions.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Four-cube sieve certificates for MSE 2751881 on (900, 1200]

Adapts the square-root-of-2 modulo P certificate method from
proofs/mse-2751881.R3.H2.R1.H2.R1.H1.lean to (900, 1200], using modular
Pell exponentiation so arbitrary prime witnesses q < 32768 verify in milliseconds.
-/

namespace OMA.FourCube_900_1200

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

private theorem row907 : row 907 :=
  certify 907 7621 3811 2984644322559072682819083847 1152 482593135883698646792417842 (by norm_num) (by decide +kernel)
    (combine (atom 37 (by norm_num) (order (by decide +kernel))) (atom 103 (by norm_num) (order (by decide +kernel))))

private theorem row911 : row 911 :=
  certify 911 2039 1019 1104450735613179601732991 430 1074132165668015821557619 (by norm_num) (by decide +kernel)
    (atom 1019 (by norm_num) (order (by decide +kernel)))

private theorem row925 : row 925 :=
  certify 925 5 3 247449919 3 168110837 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row929 : row 929 :=
  certify 929 2351 1175 2698692753642245417091191 482 2650698918806112341586516 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 47 (by norm_num) (order (by decide +kernel)))))

private theorem row943 : row 943 :=
  certify 943 271 135 6522969846028289447 11 795011445820946800 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel))))))

private theorem row947 : row 947 :=
  certify 947 3061 1531 13661115896561993223727807 1888 8008711963285752211568375 (by norm_num) (by decide +kernel)
    (atom 1531 (by norm_num) (order (by decide +kernel)))

private theorem row961 : row 961 :=
  certify 961 911 455 9776046921313681807991 25 7862165090863384729808 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel)))))

private theorem row965 : row 965 :=
  certify 965 653 327 1337026313458475704319 623 597947302548465609286 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 109 (by norm_num) (order (by decide +kernel))))

private theorem row979 : row 979 :=
  certify 979 653 327 1376102270554865808503 493 342650733757932947928 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 109 (by norm_num) (order (by decide +kernel))))

private theorem row983 : row 983 :=
  certify 983 191 95 868787331180671647 138 532378558527288460 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row997 : row 997 :=
  certify 997 8389 4195 6415902022228476333868498007 6731 6032912280583205999846615660 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 839 (by norm_num) (order (by decide +kernel))))

private theorem row1001 : row 1001 :=
  certify 1001 431 215 118942761166746907631 36 76384714179626284205 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 43 (by norm_num) (order (by decide +kernel))))

private theorem row1015 : row 1015 :=
  certify 1015 983 491 17213113470297544941319 437 6260505805588616287056 (by norm_num) (by decide +kernel)
    (atom 491 (by norm_num) (order (by decide +kernel)))

private theorem row1019 : row 1019 :=
  certify 1019 941 471 13350340691971494352991 260 9484300243829437680128 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 157 (by norm_num) (order (by decide +kernel))))

private theorem row1033 : row 1033 :=
  certify 1033 2039 1019 1420071586349462428392167 784 629433388116323345940412 (by norm_num) (by decide +kernel)
    (atom 1019 (by norm_num) (order (by decide +kernel)))

private theorem row1037 : row 1037 :=
  certify 1037 2221 1111 2390314820684302429439287 1626 1295327184579587811587278 (by norm_num) (by decide +kernel)
    (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 101 (by norm_num) (order (by decide +kernel))))

private theorem row1051 : row 1051 :=
  certify 1051 1637 819 393644101951201431366263 1578 137376400920957240306725 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

private theorem row1055 : row 1055 :=
  certify 1055 431 215 132121890844039553719 171 99245589510549806995 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 43 (by norm_num) (order (by decide +kernel))))

private theorem row1069 : row 1069 :=
  certify 1069 1613 807 372707262084369744853303 188 94563674031582470351649 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 269 (by norm_num) (order (by decide +kernel))))

private theorem row1073 : row 1073 :=
  certify 1073 2399 1199 4064313239189661339229687 54 1083204468039070099226612 (by norm_num) (by decide +kernel)
    (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 109 (by norm_num) (order (by decide +kernel))))

private theorem row1087 : row 1087 :=
  certify 1087 1319 659 115221653050480692186047 726 45692948078115794638387 (by norm_num) (by decide +kernel)
    (atom 659 (by norm_num) (order (by decide +kernel)))

private theorem row1091 : row 1091 :=
  certify 1091 349 175 39829816273796660471 158 36574710600378031373 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel)))))

private theorem row1105 : row 1105 :=
  certify 1105 1439 719 200768493331844746877719 656 138106622867134198508576 (by norm_num) (by decide +kernel)
    (atom 719 (by norm_num) (order (by decide +kernel)))

private theorem row1109 : row 1109 :=
  certify 1109 3709 1855 59293943123488885456982431 3412 56244008622405165834346266 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 53 (by norm_num) (order (by decide +kernel)))))

private theorem row1123 : row 1123 :=
  certify 1123 709 355 2966491879258471004927 479 195796354260918285030 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 71 (by norm_num) (order (by decide +kernel))))

private theorem row1127 : row 1127 :=
  certify 1127 1039 519 29590163006538272764447 809 18028317027467369833880 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 173 (by norm_num) (order (by decide +kernel))))

private theorem row1141 : row 1141 :=
  certify 1141 13 7 116368898383 7 26757623385 (by norm_num) (by decide +kernel)
    (atom 7 (by norm_num) (order (by decide +kernel)))

private theorem row1145 : row 1145 :=
  certify 1145 191 95 1178738359705160719 92 8632319025622027 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row1159 : row 1159 :=
  certify 1159 127 63 104374747494548303 17 31395186743024349 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel)))))

private theorem row1163 : row 1163 :=
  certify 1163 2861 1431 13736396444832304617458927 2798 9369492515609353884811933 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 53 (by norm_num) (order (by decide +kernel))))))

private theorem row1177 : row 1177 :=
  certify 1177 151 75 304103101608090487 137 113947804115036482 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row1181 : row 1181 :=
  certify 1181 6781 3391 2511125982337459211561908151 3845 2208741313013713092341903471 (by norm_num) (by decide +kernel)
    (atom 3391 (by norm_num) (order (by decide +kernel)))

private theorem row1195 : row 1195 :=
  certify 1195 661 331 2205722166438447561719 457 1166364552133223706827 (by norm_num) (by decide +kernel)
    (atom 331 (by norm_num) (order (by decide +kernel)))

private theorem row1199 : row 1199 :=
  certify 1199 367 183 65049055023356543303 137 30485670846455343317 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel))))

end OMA.FourCube_900_1200

open OMA.FourCube_900_1200 in
theorem OMA.solution : OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro t hlo hhi hr ho
  change row t
  by_cases h : t ≤ 1051
  ·
    by_cases h : t ≤ 965
    ·
      by_cases h : t ≤ 929
      ·
        by_cases h : t ≤ 911
        ·
          by_cases h : t ≤ 907
          ·
            have ht : t = 907 := by omega
            subst ht; exact row907
          ·
            have ht : t = 911 := by omega
            subst ht; exact row911
        ·
          by_cases h : t ≤ 925
          ·
            have ht : t = 925 := by omega
            subst ht; exact row925
          ·
            have ht : t = 929 := by omega
            subst ht; exact row929
      ·
        by_cases h : t ≤ 947
        ·
          by_cases h : t ≤ 943
          ·
            have ht : t = 943 := by omega
            subst ht; exact row943
          ·
            have ht : t = 947 := by omega
            subst ht; exact row947
        ·
          by_cases h : t ≤ 961
          ·
            have ht : t = 961 := by omega
            subst ht; exact row961
          ·
            have ht : t = 965 := by omega
            subst ht; exact row965
    ·
      by_cases h : t ≤ 1001
      ·
        by_cases h : t ≤ 983
        ·
          by_cases h : t ≤ 979
          ·
            have ht : t = 979 := by omega
            subst ht; exact row979
          ·
            have ht : t = 983 := by omega
            subst ht; exact row983
        ·
          by_cases h : t ≤ 997
          ·
            have ht : t = 997 := by omega
            subst ht; exact row997
          ·
            have ht : t = 1001 := by omega
            subst ht; exact row1001
      ·
        by_cases h : t ≤ 1019
        ·
          by_cases h : t ≤ 1015
          ·
            have ht : t = 1015 := by omega
            subst ht; exact row1015
          ·
            have ht : t = 1019 := by omega
            subst ht; exact row1019
        ·
          by_cases h : t ≤ 1033
          ·
            have ht : t = 1033 := by omega
            subst ht; exact row1033
          ·
            by_cases h : t ≤ 1037
            ·
              have ht : t = 1037 := by omega
              subst ht; exact row1037
            ·
              have ht : t = 1051 := by omega
              subst ht; exact row1051
  ·
    by_cases h : t ≤ 1123
    ·
      by_cases h : t ≤ 1087
      ·
        by_cases h : t ≤ 1069
        ·
          by_cases h : t ≤ 1055
          ·
            have ht : t = 1055 := by omega
            subst ht; exact row1055
          ·
            have ht : t = 1069 := by omega
            subst ht; exact row1069
        ·
          by_cases h : t ≤ 1073
          ·
            have ht : t = 1073 := by omega
            subst ht; exact row1073
          ·
            have ht : t = 1087 := by omega
            subst ht; exact row1087
      ·
        by_cases h : t ≤ 1105
        ·
          by_cases h : t ≤ 1091
          ·
            have ht : t = 1091 := by omega
            subst ht; exact row1091
          ·
            have ht : t = 1105 := by omega
            subst ht; exact row1105
        ·
          by_cases h : t ≤ 1109
          ·
            have ht : t = 1109 := by omega
            subst ht; exact row1109
          ·
            have ht : t = 1123 := by omega
            subst ht; exact row1123
    ·
      by_cases h : t ≤ 1159
      ·
        by_cases h : t ≤ 1141
        ·
          by_cases h : t ≤ 1127
          ·
            have ht : t = 1127 := by omega
            subst ht; exact row1127
          ·
            have ht : t = 1141 := by omega
            subst ht; exact row1141
        ·
          by_cases h : t ≤ 1145
          ·
            have ht : t = 1145 := by omega
            subst ht; exact row1145
          ·
            have ht : t = 1159 := by omega
            subst ht; exact row1159
      ·
        by_cases h : t ≤ 1177
        ·
          by_cases h : t ≤ 1163
          ·
            have ht : t = 1163 := by omega
            subst ht; exact row1163
          ·
            have ht : t = 1177 := by omega
            subst ht; exact row1177
        ·
          by_cases h : t ≤ 1181
          ·
            have ht : t = 1181 := by omega
            subst ht; exact row1181
          ·
            by_cases h : t ≤ 1195
            ·
              have ht : t = 1195 := by omega
              subst ht; exact row1195
            ·
              have ht : t = 1199 := by omega
              subst ht; exact row1199
