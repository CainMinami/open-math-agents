import OMAReductions.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Four-cube sieve certificates for MSE 2751881 on (600, 900]

Adapts the square-root-of-2 modulo P certificate method from
proofs/mse-2751881.R3.H2.R1.H2.R1.H1.lean to (600, 900], using modular
Pell exponentiation so arbitrary prime witnesses q < 32768 verify in milliseconds.
-/

namespace OMA.FourCube_600_900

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

private theorem row601 : row 601 :=
  certify 601 383 191 21112896951736254703 114 6444238166785689730 (by norm_num) (by decide +kernel)
    (atom 191 (by norm_num) (order (by decide +kernel)))

private theorem row605 : row 605 :=
  certify 605 173 87 181716184043980519 169 128911166034442517 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 29 (by norm_num) (order (by decide +kernel))))

private theorem row619 : row 619 :=
  certify 619 109 55 11899988066053391 95 6013217180242418 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel))))

private theorem row623 : row 623 :=
  certify 623 7919 3959 1772574067249719201647532167 4517 1751770179206012026138705900 (by norm_num) (by decide +kernel)
    (combine (atom 37 (by norm_num) (order (by decide +kernel))) (atom 107 (by norm_num) (order (by decide +kernel))))

private theorem row637 : row 637 :=
  certify 637 5101 2551 132378375120894233130908167 4265 111498957665713426956706014 (by norm_num) (by decide +kernel)
    (atom 2551 (by norm_num) (order (by decide +kernel)))

private theorem row641 : row 641 :=
  certify 641 20047 10023 493876818121748366359987228663 17607 276600188759033160194336248321 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 13 (by norm_num) (order (by decide +kernel))) (atom 257 (by norm_num) (order (by decide +kernel)))))

private theorem row655 : row 655 :=
  certify 655 4271 2135 48224337349946277329679719 170 48170551846382356014642245 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel)))))

private theorem row659 : row 659 :=
  certify 659 2837 1419 4193079379474766746654783 2634 1374892275640241613548849 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 11 (by norm_num) (order (by decide +kernel))) (atom 43 (by norm_num) (order (by decide +kernel)))))

private theorem row673 : row 673 :=
  certify 673 631 315 529434848524272583567 156 428410325997322492322 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))))

private theorem row677 : row 677 :=
  certify 677 3221 1611 9478244913214924729370407 2882 7887810991709976008869400 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 179 (by norm_num) (order (by decide +kernel)))))

private theorem row691 : row 691 :=
  certify 691 461 231 84872674387202805911 340 26560952194941537571 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 11 (by norm_num) (order (by decide +kernel)))))

private theorem row695 : row 695 :=
  certify 695 23 11 1324167248519 1 27021442879 (by norm_num) (by decide +kernel)
    (atom 11 (by norm_num) (order (by decide +kernel)))

private theorem row709 : row 709 :=
  certify 709 5261 2631 197382443635555977355680511 3446 51971890322308614443959428 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 877 (by norm_num) (order (by decide +kernel))))

private theorem row713 : row 713 :=
  certify 713 151 75 111595577412588167 16 31367866467497025 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row727 : row 727 :=
  certify 727 71 35 1253791017708407 27 822650401050188 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))

private theorem row731 : row 731 :=
  certify 731 53 27 219329077277383 27 117139781376269 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 3 (by norm_num) (order (by decide +kernel)))))

private theorem row745 : row 745 :=
  certify 745 1303 651 50302003134937221820519 901 23753996991755087480142 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 31 (by norm_num) (order (by decide +kernel)))))

private theorem row749 : row 749 :=
  certify 749 877 439 4726802273806794351383 754 2463184662471187638076 (by norm_num) (by decide +kernel)
    (atom 439 (by norm_num) (order (by decide +kernel)))

private theorem row763 : row 763 :=
  certify 763 2029 1015 752224714725567745545887 19 27039818415072486185298 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 29 (by norm_num) (order (by decide +kernel)))))

private theorem row767 : row 767 :=
  certify 767 1231 615 37909258141682881290487 487 23966018865894781492227 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 41 (by norm_num) (order (by decide +kernel)))))

private theorem row781 : row 781 :=
  certify 781 829 415 3666363251267158543111 815 3146625374403835188484 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 83 (by norm_num) (order (by decide +kernel))))

private theorem row785 : row 785 :=
  certify 785 71 35 1461825878783119 37 26243194617074 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 7 (by norm_num) (order (by decide +kernel))))

private theorem row799 : row 799 :=
  certify 799 47 23 127434478521143 36 112211975156394 (by norm_num) (by decide +kernel)
    (atom 23 (by norm_num) (order (by decide +kernel)))

private theorem row803 : row 803 :=
  certify 803 5 3 186481151 1 112664331 (by norm_num) (by decide +kernel)
    (atom 3 (by norm_num) (order (by decide +kernel)))

private theorem row817 : row 817 :=
  certify 817 1831 915 465779552237606757193487 1266 207765350815870536961513 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (atom 61 (by norm_num) (order (by decide +kernel)))))

private theorem row821 : row 821 :=
  certify 821 317 159 12666252101724276863 264 3388349176307563589 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 53 (by norm_num) (order (by decide +kernel))))

private theorem row835 : row 835 :=
  certify 835 181 91 453994551024879119 144 197196300278757656 (by norm_num) (by decide +kernel)
    (combine (atom 7 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))

private theorem row839 : row 839 :=
  certify 839 647 323 956215646706598040423 96 828607253473119302396 (by norm_num) (by decide +kernel)
    (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 19 (by norm_num) (order (by decide +kernel))))

private theorem row853 : row 853 :=
  certify 853 8669 4335 5718976608528676606630412927 930 1029402666346044074394583665 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 5 (by norm_num) (order (by decide +kernel))) (combine (atom 17 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))))

private theorem row857 : row 857 :=
  certify 857 1319 659 71620385996308716541607 462 38877286922193442108490 (by norm_num) (by decide +kernel)
    (atom 659 (by norm_num) (order (by decide +kernel)))

private theorem row871 : row 871 :=
  certify 871 823 411 4365576082856582550743 380 3782508292240346915525 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 137 (by norm_num) (order (by decide +kernel))))

private theorem row875 : row 875 :=
  certify 875 101 51 15050488246254919 40 6274154741061283 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 17 (by norm_num) (order (by decide +kernel))))

private theorem row889 : row 889 :=
  certify 889 503 251 237037835337809584823 201 27760494598846085875 (by norm_num) (by decide +kernel)
    (atom 251 (by norm_num) (order (by decide +kernel)))

private theorem row893 : row 893 :=
  certify 893 701 351 1752335526120708034327 112 1184753475692130478557 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (combine (atom 3 (by norm_num) (order (by decide +kernel))) (atom 13 (by norm_num) (order (by decide +kernel))))))

end OMA.FourCube_600_900

open OMA.FourCube_600_900 in
theorem OMA.solution : OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro t hlo hhi hr ho
  change row t
  by_cases h : t ≤ 745
  ·
    by_cases h : t ≤ 659
    ·
      by_cases h : t ≤ 623
      ·
        by_cases h : t ≤ 605
        ·
          by_cases h : t ≤ 601
          ·
            have ht : t = 601 := by omega
            subst ht; exact row601
          ·
            have ht : t = 605 := by omega
            subst ht; exact row605
        ·
          by_cases h : t ≤ 619
          ·
            have ht : t = 619 := by omega
            subst ht; exact row619
          ·
            have ht : t = 623 := by omega
            subst ht; exact row623
      ·
        by_cases h : t ≤ 641
        ·
          by_cases h : t ≤ 637
          ·
            have ht : t = 637 := by omega
            subst ht; exact row637
          ·
            have ht : t = 641 := by omega
            subst ht; exact row641
        ·
          by_cases h : t ≤ 655
          ·
            have ht : t = 655 := by omega
            subst ht; exact row655
          ·
            have ht : t = 659 := by omega
            subst ht; exact row659
    ·
      by_cases h : t ≤ 695
      ·
        by_cases h : t ≤ 677
        ·
          by_cases h : t ≤ 673
          ·
            have ht : t = 673 := by omega
            subst ht; exact row673
          ·
            have ht : t = 677 := by omega
            subst ht; exact row677
        ·
          by_cases h : t ≤ 691
          ·
            have ht : t = 691 := by omega
            subst ht; exact row691
          ·
            have ht : t = 695 := by omega
            subst ht; exact row695
      ·
        by_cases h : t ≤ 713
        ·
          by_cases h : t ≤ 709
          ·
            have ht : t = 709 := by omega
            subst ht; exact row709
          ·
            have ht : t = 713 := by omega
            subst ht; exact row713
        ·
          by_cases h : t ≤ 727
          ·
            have ht : t = 727 := by omega
            subst ht; exact row727
          ·
            by_cases h : t ≤ 731
            ·
              have ht : t = 731 := by omega
              subst ht; exact row731
            ·
              have ht : t = 745 := by omega
              subst ht; exact row745
  ·
    by_cases h : t ≤ 817
    ·
      by_cases h : t ≤ 781
      ·
        by_cases h : t ≤ 763
        ·
          by_cases h : t ≤ 749
          ·
            have ht : t = 749 := by omega
            subst ht; exact row749
          ·
            have ht : t = 763 := by omega
            subst ht; exact row763
        ·
          by_cases h : t ≤ 767
          ·
            have ht : t = 767 := by omega
            subst ht; exact row767
          ·
            have ht : t = 781 := by omega
            subst ht; exact row781
      ·
        by_cases h : t ≤ 799
        ·
          by_cases h : t ≤ 785
          ·
            have ht : t = 785 := by omega
            subst ht; exact row785
          ·
            have ht : t = 799 := by omega
            subst ht; exact row799
        ·
          by_cases h : t ≤ 803
          ·
            have ht : t = 803 := by omega
            subst ht; exact row803
          ·
            have ht : t = 817 := by omega
            subst ht; exact row817
    ·
      by_cases h : t ≤ 853
      ·
        by_cases h : t ≤ 835
        ·
          by_cases h : t ≤ 821
          ·
            have ht : t = 821 := by omega
            subst ht; exact row821
          ·
            have ht : t = 835 := by omega
            subst ht; exact row835
        ·
          by_cases h : t ≤ 839
          ·
            have ht : t = 839 := by omega
            subst ht; exact row839
          ·
            have ht : t = 853 := by omega
            subst ht; exact row853
      ·
        by_cases h : t ≤ 871
        ·
          by_cases h : t ≤ 857
          ·
            have ht : t = 857 := by omega
            subst ht; exact row857
          ·
            have ht : t = 871 := by omega
            subst ht; exact row871
        ·
          by_cases h : t ≤ 875
          ·
            have ht : t = 875 := by omega
            subst ht; exact row875
          ·
            by_cases h : t ≤ 889
            ·
              have ht : t = 889 := by omega
              subst ht; exact row889
            ·
              have ht : t = 893 := by omega
              subst ht; exact row893
