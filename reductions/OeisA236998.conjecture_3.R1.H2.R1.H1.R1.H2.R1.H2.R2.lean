import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R1_H2_R1

/-
Source: https://oeis.org/A236998, Zhi-Wei Sun, part (iii).
Credit: @djinyus.

Look for even witnesses in two families based on an odd c. Multiplying
an even argument by four multiplies its totient by four. Thus every
seed b = 2c or 4c with φ(b) = d v² produces a family 4^j b + d u².

For each even b below ten million, remove the largest square factor
of φ(b) to get d. Mark b + d u² for all odd positive u while in range.
The odd unmarked m above 709 are exactly the list in H1 in this
computation. This search is only motivation. The table of odd witnesses
is proved below. H2 is the stronger open prediction that the two seed
families cover every other odd m above 709, without a cutoff.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R2

theorem scale (b j : ℕ) (hb : 2 ∣ b) :
    (4^j*b).totient = 4^j*b.totient := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : 4^(j+1)*b = 2*(2*(4^j*b)) := by ring
    rw [step, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right _ _),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right hb _),ih]
    ring

theorem seed (m b d u v j : ℕ) (hb : 2 ∣ b) (pb : 0 < b) (pd : 0 < d) (pu : 0 < u)
    (phi : b.totient = d*v^2) (hm : m = 4^j*b+d*u^2) :
    ∃ B : ℕ, 0 < B ∧ B < m ∧ 2 ∣ B ∧ IsSquare ((m-B)*B.totient) := by
  subst m
  refine ⟨4^j*b,by positivity, Nat.lt_add_of_pos_right (by positivity),
    dvd_mul_of_dvd_right hb _,d*u*2^j*v,?_⟩
  rw [Nat.add_sub_cancel_left,scale b j hb,phi,show (4:ℕ)^j=(2^j)^2 by
    rw [← pow_mul, mul_comm j, pow_mul]; rfl]
  ring

def H1 : Prop :=
  ∀ m ∈ ([791,797,813,887,891,1031,1055,1157,1319,1397,1513,2591,2597,2787,2963,3067,3291,3637,3751,3907,4155,4253,4359,4987,5607,6727,7317,7553,7883,7897,9959,13441,16055,16511,20547,30113,34387,36911,132997] : List ℕ),
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((m-b)*b.totient)

def H2 : Prop :=
  ∀ m : ℕ, 709 < m → Odd m → m ∉ ([791,797,813,887,891,1031,1055,1157,1319,1397,1513,2591,2597,2787,2963,3067,3291,3637,3751,3907,4155,4253,4359,4987,5607,6727,7317,7553,7883,7897,9959,13441,16055,16511,20547,30113,34387,36911,132997] : List ℕ) →
    ∃ c d u v j : ℕ, Odd c ∧ 0 < d ∧ 0 < u ∧
      ((c.totient = d*v^2 ∧ m=4^j*(2*c)+d*u^2) ∨
       (2*c.totient = d*v^2 ∧ m=4^j*(4*c)+d*u^2))

theorem phi591 : Nat.totient 591 = 392 := by
  rw [show (591:ℕ) = 3*197 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 197),
    show (197:ℕ) = 197*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 197) (by decide : ¬ 197 ∣ 1)]
  decide

theorem phi297 : Nat.totient 297 = 180 := by
  rw [show (297:ℕ) = 3*99 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 99),
    show (99:ℕ) = 3*33 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 33),
    show (33:ℕ) = 3*11 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 11),
    show (11:ℕ) = 11*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) (by decide : ¬ 11 ∣ 1)]
  decide

theorem phi91 : Nat.totient 91 = 72 := by
  rw [show (91:ℕ) = 7*13 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 13),
    show (13:ℕ) = 13*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 1)]
  decide

theorem phi215 : Nat.totient 215 = 168 := by
  rw [show (215:ℕ) = 5*43 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 43),
    show (43:ℕ) = 43*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) (by decide : ¬ 43 ∣ 1)]
  decide

theorem phi981 : Nat.totient 981 = 648 := by
  rw [show (981:ℕ) = 3*327 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 327),
    show (327:ℕ) = 3*109 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 109),
    show (109:ℕ) = 109*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 109) (by decide : ¬ 109 ∣ 1)]
  decide

theorem phi55 : Nat.totient 55 = 40 := by
  rw [show (55:ℕ) = 5*11 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 11),
    show (11:ℕ) = 11*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) (by decide : ¬ 11 ∣ 1)]
  decide

theorem phi1 : Nat.totient 1 = 1 := by
  decide

theorem phi101 : Nat.totient 101 = 100 := by
  rw [show (101:ℕ) = 101*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) (by decide : ¬ 101 ∣ 1)]
  decide

theorem phi455 : Nat.totient 455 = 288 := by
  rw [show (455:ℕ) = 5*91 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 91),
    show (91:ℕ) = 7*13 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 13),
    show (13:ℕ) = 13*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 1)]
  decide

theorem phi71 : Nat.totient 71 = 70 := by
  rw [show (71:ℕ) = 71*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 71) (by decide : ¬ 71 ∣ 1)]
  decide

theorem phi903 : Nat.totient 903 = 504 := by
  rw [show (903:ℕ) = 3*301 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 301),
    show (301:ℕ) = 7*43 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 43),
    show (43:ℕ) = 43*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) (by decide : ¬ 43 ∣ 1)]
  decide

theorem phi1773 : Nat.totient 1773 = 1176 := by
  rw [show (1773:ℕ) = 3*591 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 591),
    show (591:ℕ) = 3*197 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 197),
    show (197:ℕ) = 197*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 197) (by decide : ¬ 197 ∣ 1)]
  decide

theorem phi403 : Nat.totient 403 = 360 := by
  rw [show (403:ℕ) = 13*31 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 31),
    show (31:ℕ) = 31*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 31) (by decide : ¬ 31 ∣ 1)]
  decide

theorem phi379 : Nat.totient 379 = 378 := by
  rw [show (379:ℕ) = 379*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 379) (by decide : ¬ 379 ∣ 1)]
  decide

theorem phi37 : Nat.totient 37 = 36 := by
  rw [show (37:ℕ) = 37*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) (by decide : ¬ 37 ∣ 1)]
  decide

theorem phi751 : Nat.totient 751 = 750 := by
  rw [show (751:ℕ) = 751*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 751) (by decide : ¬ 751 ∣ 1)]
  decide

theorem phi63 : Nat.totient 63 = 36 := by
  rw [show (63:ℕ) = 3*21 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 21),
    show (21:ℕ) = 3*7 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 7),
    show (7:ℕ) = 7*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 1)]
  decide

theorem phi405 : Nat.totient 405 = 216 := by
  rw [show (405:ℕ) = 3*135 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 135),
    show (135:ℕ) = 3*45 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 45),
    show (45:ℕ) = 3*15 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 15),
    show (15:ℕ) = 3*5 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 5),
    show (5:ℕ) = 5*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 1)]
  decide

theorem phi473 : Nat.totient 473 = 420 := by
  rw [show (473:ℕ) = 11*43 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) (by decide : ¬ 11 ∣ 43),
    show (43:ℕ) = 43*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) (by decide : ¬ 43 ∣ 1)]
  decide

theorem phi1191 : Nat.totient 1191 = 792 := by
  rw [show (1191:ℕ) = 3*397 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 397),
    show (397:ℕ) = 397*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 397) (by decide : ¬ 397 ∣ 1)]
  decide

theorem phi1387 : Nat.totient 1387 = 1296 := by
  rw [show (1387:ℕ) = 19*73 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 19) (by decide : ¬ 19 ∣ 73),
    show (73:ℕ) = 73*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 73) (by decide : ¬ 73 ∣ 1)]
  decide

theorem phi999 : Nat.totient 999 = 648 := by
  rw [show (999:ℕ) = 3*333 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 333),
    show (333:ℕ) = 3*111 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 111),
    show (111:ℕ) = 3*37 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 37),
    show (37:ℕ) = 37*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) (by decide : ¬ 37 ∣ 1)]
  decide

theorem phi117 : Nat.totient 117 = 72 := by
  rw [show (117:ℕ) = 3*39 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 39),
    show (39:ℕ) = 3*13 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 13),
    show (13:ℕ) = 13*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 1)]
  decide

theorem phi111 : Nat.totient 111 = 72 := by
  rw [show (111:ℕ) = 3*37 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 37),
    show (37:ℕ) = 37*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) (by decide : ¬ 37 ∣ 1)]
  decide

theorem phi1565 : Nat.totient 1565 = 1248 := by
  rw [show (1565:ℕ) = 5*313 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 313),
    show (313:ℕ) = 313*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 313) (by decide : ¬ 313 ∣ 1)]
  decide

theorem phi279 : Nat.totient 279 = 180 := by
  rw [show (279:ℕ) = 3*93 by decide,
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by decide : 3 ∣ 93),
    show (93:ℕ) = 3*31 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 31),
    show (31:ℕ) = 31*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 31) (by decide : ¬ 31 ∣ 1)]
  decide

theorem phi2689 : Nat.totient 2689 = 2688 := by
  rw [show (2689:ℕ) = 2689*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2689) (by decide : ¬ 2689 ∣ 1)]
  decide

theorem phi3935 : Nat.totient 3935 = 3144 := by
  rw [show (3935:ℕ) = 5*787 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 787),
    show (787:ℕ) = 787*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 787) (by decide : ¬ 787 ∣ 1)]
  decide

theorem phi2627 : Nat.totient 2627 = 2520 := by
  rw [show (2627:ℕ) = 37*71 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) (by decide : ¬ 37 ∣ 71),
    show (71:ℕ) = 71*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 71) (by decide : ¬ 71 ∣ 1)]
  decide

theorem phi2613 : Nat.totient 2613 = 1584 := by
  rw [show (2613:ℕ) = 3*871 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 871),
    show (871:ℕ) = 13*67 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 67),
    show (67:ℕ) = 67*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 67) (by decide : ¬ 67 ∣ 1)]
  decide

theorem phi4147 : Nat.totient 4147 = 3360 := by
  rw [show (4147:ℕ) = 11*377 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) (by decide : ¬ 11 ∣ 377),
    show (377:ℕ) = 13*29 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 29),
    show (29:ℕ) = 29*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 29) (by decide : ¬ 29 ∣ 1)]
  decide

theorem phi9093 : Nat.totient 9093 = 5184 := by
  rw [show (9093:ℕ) = 3*3031 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 3031),
    show (3031:ℕ) = 7*433 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 433),
    show (433:ℕ) = 433*1 by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 433) (by decide : ¬ 433 ∣ 1)]
  decide

set_option maxHeartbeats 1300000 in
theorem table : H1 := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨591,by decide,by decide,by decide,280,by rw [phi591]⟩
  · exact ⟨297,by decide,by decide,by decide,300,by rw [phi297]⟩
  · exact ⟨91,by decide,by decide,by decide,228,by rw [phi91]⟩
  · exact ⟨215,by decide,by decide,by decide,336,by rw [phi215]⟩
  · exact ⟨91,by decide,by decide,by decide,240,by rw [phi91]⟩
  · exact ⟨981,by decide,by decide,by decide,180,by rw [phi981]⟩
  · exact ⟨55,by decide,by decide,by decide,200,by rw [phi55]⟩
  · exact ⟨1,by decide,by decide,by decide,34,by rw [phi1]⟩
  · exact ⟨981,by decide,by decide,by decide,468,by rw [phi981]⟩
  · exact ⟨101,by decide,by decide,by decide,360,by rw [phi101]⟩
  · exact ⟨455,by decide,by decide,by decide,552,by rw [phi455]⟩
  · exact ⟨71,by decide,by decide,by decide,420,by rw [phi71]⟩
  · exact ⟨903,by decide,by decide,by decide,924,by rw [phi903]⟩
  · exact ⟨1773,by decide,by decide,by decide,1092,by rw [phi1773]⟩
  · exact ⟨403,by decide,by decide,by decide,960,by rw [phi403]⟩
  · exact ⟨379,by decide,by decide,by decide,1008,by rw [phi379]⟩
  · exact ⟨91,by decide,by decide,by decide,480,by rw [phi91]⟩
  · exact ⟨37,by decide,by decide,by decide,360,by rw [phi37]⟩
  · exact ⟨751,by decide,by decide,by decide,1500,by rw [phi751]⟩
  · exact ⟨63,by decide,by decide,by decide,372,by rw [phi63]⟩
  · exact ⟨405,by decide,by decide,by decide,900,by rw [phi405]⟩
  · exact ⟨473,by decide,by decide,by decide,1260,by rw [phi473]⟩
  · exact ⟨1191,by decide,by decide,by decide,1584,by rw [phi1191]⟩
  · exact ⟨1387,by decide,by decide,by decide,2160,by rw [phi1387]⟩
  · exact ⟨999,by decide,by decide,by decide,1728,by rw [phi999]⟩
  · exact ⟨455,by decide,by decide,by decide,1344,by rw [phi455]⟩
  · exact ⟨117,by decide,by decide,by decide,720,by rw [phi117]⟩
  · exact ⟨111,by decide,by decide,by decide,732,by rw [phi111]⟩
  · exact ⟨1565,by decide,by decide,by decide,2808,by rw [phi1565]⟩
  · exact ⟨455,by decide,by decide,by decide,1464,by rw [phi455]⟩
  · exact ⟨279,by decide,by decide,by decide,1320,by rw [phi279]⟩
  · exact ⟨2689,by decide,by decide,by decide,5376,by rw [phi2689]⟩
  · exact ⟨55,by decide,by decide,by decide,800,by rw [phi55]⟩
  · exact ⟨3935,by decide,by decide,by decide,6288,by rw [phi3935]⟩
  · exact ⟨2627,by decide,by decide,by decide,6720,by rw [phi2627]⟩
  · exact ⟨2613,by decide,by decide,by decide,6600,by rw [phi2613]⟩
  · exact ⟨4147,by decide,by decide,by decide,10080,by rw [phi4147]⟩
  · exact ⟨999,by decide,by decide,by decide,4824,by rw [phi999]⟩
  · exact ⟨9093,by decide,by decide,by decide,25344,by rw [phi9093]⟩

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro small cover m lo odd miss
  by_cases h : m ∈ ([791,797,813,887,891,1031,1055,1157,1319,1397,1513,2591,2597,2787,2963,3067,3291,3637,3751,3907,4155,4253,4359,4987,5607,6727,7317,7553,7883,7897,9959,13441,16055,16511,20547,30113,34387,36911,132997] : List ℕ)
  · exact small m h
  obtain ⟨c,d,u,v,j,hc,pd,pu,hb⟩ := cover m lo odd h
  have pos := hc.pos
  exfalso
  apply miss
  rcases hb with ⟨hv,hm⟩ | ⟨hv,hm⟩
  · exact seed m (2*c) d u v j (dvd_mul_right _ _) (by positivity) pd pu
      (by rw [Nat.totient_two_mul_of_odd hc,hv]) hm
  · exact seed m (4*c) d u v j (dvd_mul_of_dvd_left (by decide) _) (by positivity) pd pu
      (by rw [show 4*c=2*(2*c) by ring, Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_right _ _), Nat.totient_two_mul_of_odd hc,hv]) hm

end OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R2
