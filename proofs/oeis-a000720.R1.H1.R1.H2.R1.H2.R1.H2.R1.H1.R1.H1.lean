import OMAReductions.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a000720.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Adapted from the proof of oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2 (aligned sieve blocks)
-- Source: https://oeis.org/A000720
-- Credit: @Andyi955 (statement)
-- Credit: @charlesbreeze
-- Credit: @EmadY (initial reduction), @mushfique-dgist (180000 threshold)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/21387
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/185128
-- Credit: @walterreade (bounded interval)
-- Source: https://lefttosolve.com/r/169106
-- Credit: GPT-6 (overlapping sieve windows, adapted from the 424-450 argument)
-- Source: https://lefttosolve.com/p/oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1

/-!
Band 600 < x <= 900 of the second Hardy-Littlewood inequality pi(x + y) <= pi(x) + pi(y).

Blocks of 180 numbers from 179100 on. For y with 179100 < y <= 810000 put
j = (y - 179100) / 180; since x <= 900 every prime in (y, y + x] lies in
(B j, B j + 1080], the six blocks j, ..., j + 5. A block certificate bounds the number
of n in (B j, B j + 180] with no prime factor at most 997; as B j + 180 < 1009^2 such n
are exactly the primes there. All 3512 certificates are checked in the kernel by gcd with
997!, and a kernel scan of the bound list shows that any six consecutive bounds add up to
at most 110 <= pi(601) <= pi(x).
-/

namespace Sieve720d

private def L : ℕ := 403597244616453902342926527652907402110903352461393891430307973735196631901068423726375883385358710213700663198466197719394411318126551961682447808198924968051643330792790545975658652366984953410102994729193397927862707860663312211428139657339199210288839829245965893084586772188847949801354437616450752245066665598898009417557796737695167521343249479413631414534202184726421479392615730781173164526393982880263279118925406206180689438683308644696334133955184235540077242451165903811018277198321800315958279899941381566151490917379981054549852483223292752438981198080270888254399197574536460570473430371595872403169486757166154294941258045311241382930836862005052391967478429035362983199050663230586866257612402804942403442331663944341683350732204123565349869446216232111598995678724462182568501131746383857706790400107507266739002631612931124112227909672935742104968533278074796000335855930432060517447195226436187301231195091058916141500005034486568847599649004940677693185232218378659444854645703908824934015144550035704605317977378620311855095356769488892217130200011250491151641531090120083765159221969755314437880209281708574493693840125338722070514029362985801732618715060934298236579096167095859504053310608725711198457200226544350445941157734863407428532431126485686678788466148681975019174010453297639004006819520704463840773528691224455265229985489764356909675383800245969276679872407757924211918488179598530382266647547907226165479802976547896939656888813256826539067915695278878516257396920983511389029563101112325372395464739783143361362879872578550147571168136083391354242735142803988735616917749898060073075542403509536490539404444972668319521415425667918323473675966566332390993259591959049424070380861864682206986463729281557338747466546627859206287571996491606797979064142819469589200812679026561288124087136359830959867034513441434850212864818601504529520195828528045600869420646442863720485414968365312690523835026508545772659712105161137693595262919371358840019473383802028344531181679417716563013501242477291139042422814166369601152223293596957527530934652046662174154235850073391729650007182794396630407081318880947107940245036774649857429379220776637356890211596540009349092255988047909417594778375705723841918167663026277009033939654785671715045122185315730249393616044737902170116980736000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem L_eq : L = Nat.factorial 997 := by decide +kernel

private theorem coprime_L {p : ℕ} (hp : p.Prime) (hp1 : 997 < p) : Nat.gcd p L = 1 := by
  rw [L_eq]
  exact hp.coprime_factorial_of_lt hp1

private def B (j : ℕ) : ℕ := 179100 + 180 * j

private def cntw (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntw b k + (if Nat.gcd (b + 6 * k + 1) L = 1 then 1 else 0)
                       + (if Nat.gcd (b + 6 * k + 5) L = 1 then 1 else 0)

private def cnt (j : ℕ) : ℕ := cntw (B j) 30

private theorem not_prime_of_dvd {d n : ℕ} (hd : 1 < d) (hn : d < n) (hdvd : d ∣ n) :
    ¬ Nat.Prime n := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

private theorem count6 (q : ℕ → Prop) [DecidablePred q] (n : ℕ) :
    Nat.count q (n + 6) = Nat.count q n + (if q n then 1 else 0) + (if q (n + 1) then 1 else 0)
      + (if q (n + 2) then 1 else 0) + (if q (n + 3) then 1 else 0)
      + (if q (n + 4) then 1 else 0) + (if q (n + 5) then 1 else 0) := by
  have h5 : Nat.count q (n + 6) = Nat.count q (n + 5) + (if q (n + 5) then 1 else 0) :=
    Nat.count_succ (p := q) (n := n + 5)
  have h4 : Nat.count q (n + 5) = Nat.count q (n + 4) + (if q (n + 4) then 1 else 0) :=
    Nat.count_succ (p := q) (n := n + 4)
  have h3 : Nat.count q (n + 4) = Nat.count q (n + 3) + (if q (n + 3) then 1 else 0) :=
    Nat.count_succ (p := q) (n := n + 3)
  have h2 : Nat.count q (n + 3) = Nat.count q (n + 2) + (if q (n + 2) then 1 else 0) :=
    Nat.count_succ (p := q) (n := n + 2)
  have h1 : Nat.count q (n + 2) = Nat.count q (n + 1) + (if q (n + 1) then 1 else 0) :=
    Nat.count_succ (p := q) (n := n + 1)
  have h0 : Nat.count q (n + 1) = Nat.count q n + (if q n then 1 else 0) :=
    Nat.count_succ (p := q) (n := n)
  omega

private theorem count_step (b : ℕ) (hb : b % 6 = 0) (hb2 : 997 < b) (k : ℕ) :
    Nat.count (fun i => Nat.Prime (b + 1 + i)) (6 * k + 6) ≤
      Nat.count (fun i => Nat.Prime (b + 1 + i)) (6 * k)
      + (if Nat.gcd (b + 6 * k + 1) L = 1 then 1 else 0)
      + (if Nat.gcd (b + 6 * k + 5) L = 1 then 1 else 0) := by
  rw [count6 (fun i => Nat.Prime (b + 1 + i)) (6 * k)]
  have e0 : b + 1 + 6 * k = b + 6 * k + 1 := by omega
  have e1 : b + 1 + (6 * k + 1) = b + 6 * k + 2 := by omega
  have e2 : b + 1 + (6 * k + 2) = b + 6 * k + 3 := by omega
  have e3 : b + 1 + (6 * k + 3) = b + 6 * k + 4 := by omega
  have e4 : b + 1 + (6 * k + 4) = b + 6 * k + 5 := by omega
  have e5 : b + 1 + (6 * k + 5) = b + 6 * k + 6 := by omega
  rw [e0, e1, e2, e3, e4, e5]
  have hb6 := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨t, ht⟩ := hb6
  have p1 : ¬ Nat.Prime (b + 6 * k + 2) :=
    not_prime_of_dvd (d := 2) (by norm_num) (by omega) ⟨3 * t + 3 * k + 1, by omega⟩
  have p2 : ¬ Nat.Prime (b + 6 * k + 3) :=
    not_prime_of_dvd (d := 3) (by norm_num) (by omega) ⟨2 * t + 2 * k + 1, by omega⟩
  have p3 : ¬ Nat.Prime (b + 6 * k + 4) :=
    not_prime_of_dvd (d := 2) (by norm_num) (by omega) ⟨3 * t + 3 * k + 2, by omega⟩
  have p5 : ¬ Nat.Prime (b + 6 * k + 6) :=
    not_prime_of_dvd (d := 2) (by norm_num) (by omega) ⟨3 * t + 3 * k + 3, by omega⟩
  rw [if_neg p1, if_neg p2, if_neg p3, if_neg p5]
  have q0 : (if Nat.Prime (b + 6 * k + 1) then (1 : ℕ) else 0) ≤
      (if Nat.gcd (b + 6 * k + 1) L = 1 then 1 else 0) := by
    by_cases hp : Nat.Prime (b + 6 * k + 1)
    · rw [if_pos hp, if_pos (coprime_L hp (by omega))]
    · rw [if_neg hp]
      exact Nat.zero_le _
  have q4 : (if Nat.Prime (b + 6 * k + 5) then (1 : ℕ) else 0) ≤
      (if Nat.gcd (b + 6 * k + 5) L = 1 then 1 else 0) := by
    by_cases hp : Nat.Prime (b + 6 * k + 5)
    · rw [if_pos hp, if_pos (coprime_L hp (by omega))]
    · rw [if_neg hp]
      exact Nat.zero_le _
  omega

private theorem cntw_bound (b : ℕ) (hb : b % 6 = 0) (hb2 : 997 < b) :
    ∀ k : ℕ, k ≤ 30 → Nat.count (fun i => Nat.Prime (b + 1 + i)) (6 * k) ≤ cntw b k := by
  intro k
  induction k with
  | zero => intro _; simp [cntw]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    rw [show 6 * (k + 1) = 6 * k + 6 by omega]
    show Nat.count (fun i => Nat.Prime (b + 1 + i)) (6 * k + 6) ≤
      cntw b k + (if Nat.gcd (b + 6 * k + 1) L = 1 then 1 else 0)
        + (if Nat.gcd (b + 6 * k + 5) L = 1 then 1 else 0)
    have := count_step b hb hb2 k
    omega

private theorem block_le (j : ℕ) :
    Nat.primeCounting (B j + 180) ≤ Nat.primeCounting (B j) + cnt j := by
  have hb : B j % 6 = 0 := by unfold B; omega
  have hb2 : 997 < B j := by unfold B; omega
  change Nat.count Nat.Prime (B j + 180 + 1) ≤ Nat.count Nat.Prime (B j + 1) + cntw (B j) 30
  rw [show B j + 180 + 1 = (B j + 1) + 180 by omega, Nat.count_add]
  rw [show (180 : ℕ) = 6 * 30 by norm_num]
  exact Nat.add_le_add_left (cntw_bound (B j) hb hb2 30 (le_refl 30)) _

private theorem block_le' (j : ℕ) :
    Nat.primeCounting (B (j + 1)) ≤ Nat.primeCounting (B j) + cnt j := by
  have h := block_le j
  have eb : B j + 180 = B (j + 1) := by unfold B; omega
  rw [eb] at h
  exact h

/-! The 3512 block bounds, in twenty strips of 176. -/
private def Cs0 : List ℕ :=
[
  14, 17, 18, 17, 19, 12, 18, 15, 11, 12, 10, 14, 13, 13, 16, 14, 20, 14, 16, 17, 14, 17, 8, 19, 20,
  11, 13, 16, 15, 13, 16, 15, 13, 18, 14, 17, 17, 16, 20, 16, 13, 12, 15, 12, 21, 15, 16, 13, 13, 11,
  12, 19, 12, 15, 18, 12, 15, 20, 16, 14, 15, 10, 16, 13, 17, 14, 15, 12, 16, 17, 14, 15, 15, 16, 14,
  15, 17, 16, 12, 17, 15, 16, 16, 15, 9, 11, 16, 16, 14, 17, 16, 10, 16, 17, 17, 11, 13, 16, 14, 13,
  17, 17, 12, 17, 15, 14, 16, 16, 15, 14, 16, 10, 15, 14, 17, 15, 14, 14, 15, 12, 12, 16, 14, 12, 16,
  15, 21, 17, 10, 14, 14, 14, 17, 9, 20, 12, 10, 16, 16, 10, 18, 15, 13, 13, 16, 13, 22, 12, 10, 20,
  17, 15, 16, 10, 14, 13, 17, 19, 17, 12, 17, 14, 16, 18, 14, 12, 12, 19, 16, 16, 17, 16, 18, 17, 13,
  13]

private def Cs1 : List ℕ :=
[
  16, 13, 19, 13, 14, 15, 16, 13, 9, 15, 10, 16, 13, 18, 14, 16, 10, 17, 16, 12, 18, 15, 17, 9, 14,
  15, 12, 13, 16, 15, 10, 12, 15, 16, 14, 15, 20, 12, 15, 11, 16, 8, 17, 17, 17, 17, 12, 14, 15, 19,
  20, 11, 13, 15, 14, 15, 15, 17, 12, 15, 18, 10, 19, 13, 15, 14, 12, 18, 11, 22, 15, 10, 14, 13, 17,
  14, 16, 13, 15, 16, 16, 15, 13, 15, 14, 15, 13, 13, 17, 12, 13, 14, 18, 20, 10, 9, 15, 15, 19, 15,
  19, 12, 17, 14, 16, 23, 11, 16, 21, 13, 10, 17, 15, 11, 16, 17, 12, 15, 14, 9, 15, 14, 17, 8, 15,
  15, 11, 12, 14, 13, 20, 13, 13, 18, 18, 13, 9, 16, 13, 13, 13, 13, 14, 11, 16, 14, 16, 15, 7, 14,
  12, 17, 19, 17, 11, 17, 14, 11, 16, 16, 14, 14, 18, 14, 12, 14, 13, 15, 15, 17, 15, 17, 17, 15, 15,
  13]

private def Cs2 : List ℕ :=
[
  16, 16, 10, 14, 11, 18, 16, 12, 11, 16, 19, 17, 16, 14, 12, 15, 13, 16, 14, 14, 15, 15, 13, 16, 20,
  10, 12, 14, 16, 17, 14, 19, 14, 15, 17, 18, 11, 14, 16, 15, 13, 16, 15, 8, 10, 12, 17, 17, 18, 14,
  19, 10, 17, 14, 15, 13, 12, 16, 12, 10, 15, 16, 17, 16, 15, 13, 12, 9, 18, 18, 19, 12, 15, 16, 14,
  17, 13, 14, 13, 10, 12, 13, 17, 14, 13, 13, 16, 14, 16, 18, 16, 15, 11, 11, 15, 17, 12, 15, 13, 12,
  15, 14, 15, 14, 12, 13, 16, 12, 12, 16, 15, 13, 17, 11, 13, 17, 15, 15, 14, 17, 14, 14, 11, 15, 16,
  14, 16, 14, 13, 16, 14, 17, 14, 11, 17, 15, 12, 17, 18, 22, 20, 15, 11, 10, 13, 10, 20, 17, 16, 16,
  13, 14, 11, 15, 17, 13, 19, 12, 16, 13, 13, 15, 12, 16, 11, 19, 17, 13, 12, 17, 14, 12, 9, 13, 14,
  16]

private def Cs3 : List ℕ :=
[
  16, 12, 10, 18, 15, 15, 14, 16, 15, 14, 18, 14, 15, 15, 15, 14, 12, 15, 11, 14, 17, 10, 17, 10, 19,
  15, 13, 15, 10, 11, 19, 11, 14, 16, 11, 18, 14, 20, 11, 17, 9, 20, 18, 16, 13, 16, 12, 14, 14, 17,
  11, 8, 16, 15, 10, 17, 15, 17, 21, 15, 13, 14, 11, 16, 17, 12, 10, 7, 21, 14, 11, 12, 18, 13, 10,
  11, 12, 10, 16, 15, 13, 13, 19, 19, 15, 13, 13, 14, 17, 11, 17, 18, 15, 13, 14, 15, 14, 13, 12, 14,
  14, 15, 14, 16, 10, 16, 11, 10, 15, 10, 14, 19, 17, 11, 15, 15, 13, 14, 12, 9, 19, 15, 15, 9, 17,
  19, 14, 13, 9, 16, 14, 13, 14, 15, 14, 10, 16, 10, 15, 13, 16, 13, 12, 15, 15, 13, 16, 18, 14, 14,
  15, 17, 14, 13, 16, 10, 11, 13, 13, 16, 20, 12, 17, 18, 15, 12, 16, 13, 20, 12, 18, 15, 13, 17, 18,
  11]

private def Cs4 : List ℕ :=
[
  13, 14, 14, 18, 12, 17, 13, 15, 16, 12, 12, 12, 15, 13, 13, 13, 12, 17, 13, 16, 18, 12, 12, 14, 12,
  14, 13, 17, 15, 12, 13, 13, 14, 9, 16, 17, 15, 14, 14, 16, 12, 17, 11, 20, 12, 17, 19, 12, 15, 14,
  11, 12, 11, 18, 17, 13, 13, 16, 14, 12, 18, 16, 13, 15, 15, 14, 17, 14, 15, 18, 12, 15, 17, 15, 12,
  20, 13, 16, 15, 18, 14, 13, 14, 14, 12, 12, 20, 12, 16, 13, 15, 13, 15, 14, 14, 15, 12, 13, 14, 14,
  10, 15, 13, 19, 14, 16, 19, 14, 12, 14, 19, 14, 18, 8, 10, 19, 11, 16, 10, 17, 20, 13, 17, 16, 10,
  14, 14, 13, 11, 15, 16, 11, 18, 11, 18, 16, 15, 11, 17, 12, 13, 18, 15, 13, 14, 15, 16, 10, 15, 11,
  13, 14, 16, 18, 13, 12, 14, 12, 16, 12, 19, 9, 19, 12, 14, 15, 13, 11, 17, 12, 16, 16, 14, 15, 14,
  14]

private def Cs5 : List ℕ :=
[
  15, 13, 17, 13, 19, 16, 11, 12, 10, 15, 9, 15, 15, 8, 17, 11, 14, 16, 17, 16, 11, 15, 15, 13, 15,
  13, 18, 14, 13, 15, 9, 14, 18, 14, 13, 15, 9, 23, 11, 13, 14, 17, 11, 8, 16, 19, 14, 13, 13, 20,
  17, 9, 12, 20, 12, 13, 13, 13, 18, 14, 17, 13, 13, 12, 15, 13, 17, 11, 17, 15, 11, 15, 10, 17, 14,
  17, 15, 15, 10, 17, 14, 13, 19, 16, 10, 16, 14, 12, 13, 16, 14, 17, 11, 20, 14, 15, 12, 23, 6, 14,
  18, 14, 12, 13, 11, 14, 9, 11, 15, 15, 11, 17, 21, 8, 11, 18, 12, 18, 17, 13, 16, 15, 14, 12, 8,
  11, 17, 9, 8, 13, 15, 12, 15, 15, 16, 15, 14, 15, 16, 9, 12, 17, 12, 17, 18, 13, 15, 11, 14, 16,
  14, 12, 17, 13, 13, 20, 13, 11, 12, 20, 17, 9, 13, 20, 13, 16, 12, 17, 16, 10, 16, 12, 13, 14, 9,
  14]

private def Cs6 : List ℕ :=
[
  14, 8, 10, 13, 16, 15, 9, 18, 10, 11, 12, 18, 14, 11, 11, 15, 11, 18, 9, 19, 16, 11, 17, 15, 12,
  10, 14, 18, 13, 9, 16, 17, 19, 18, 14, 16, 13, 14, 14, 9, 13, 17, 17, 13, 12, 13, 17, 13, 10, 15,
  12, 13, 15, 13, 15, 14, 16, 14, 15, 15, 12, 18, 12, 10, 14, 14, 13, 16, 14, 14, 11, 13, 10, 11, 17,
  15, 14, 16, 12, 13, 16, 15, 16, 17, 13, 14, 14, 12, 17, 12, 14, 15, 14, 13, 17, 17, 13, 13, 11, 14,
  13, 11, 12, 11, 12, 18, 11, 12, 15, 14, 15, 14, 12, 17, 13, 16, 18, 16, 15, 13, 13, 16, 14, 15, 11,
  14, 15, 17, 20, 13, 12, 17, 17, 16, 13, 17, 14, 17, 11, 14, 11, 17, 12, 15, 17, 15, 11, 11, 11, 13,
  16, 13, 18, 6, 16, 13, 14, 14, 14, 12, 17, 14, 17, 15, 11, 13, 17, 13, 15, 16, 13, 13, 16, 12, 11,
  13]

private def Cs7 : List ℕ :=
[
  11, 13, 14, 11, 11, 13, 16, 12, 14, 16, 13, 13, 14, 14, 11, 15, 12, 15, 16, 14, 12, 8, 12, 13, 16,
  14, 17, 14, 14, 10, 13, 16, 11, 10, 10, 18, 14, 14, 17, 14, 15, 14, 13, 17, 13, 13, 12, 17, 11, 16,
  18, 11, 17, 14, 16, 10, 16, 13, 13, 15, 18, 12, 19, 13, 9, 16, 9, 15, 16, 7, 12, 13, 11, 16, 15,
  16, 18, 17, 14, 16, 9, 15, 17, 15, 12, 11, 20, 11, 9, 11, 16, 13, 15, 16, 14, 15, 13, 17, 11, 17,
  15, 14, 11, 20, 13, 14, 11, 11, 19, 11, 15, 13, 16, 10, 15, 17, 9, 14, 14, 15, 11, 12, 15, 17, 17,
  14, 13, 16, 13, 17, 13, 13, 13, 17, 13, 15, 14, 10, 15, 10, 14, 11, 10, 18, 13, 14, 13, 17, 10, 13,
  19, 12, 12, 16, 12, 11, 10, 16, 15, 17, 16, 22, 9, 10, 12, 13, 21, 16, 14, 15, 11, 14, 16, 19, 15,
  16]

private def Cs8 : List ℕ :=
[
  12, 14, 15, 16, 17, 10, 17, 12, 12, 16, 17, 12, 16, 16, 14, 16, 16, 17, 13, 12, 15, 11, 14, 14, 12,
  14, 13, 14, 13, 10, 10, 14, 13, 14, 13, 17, 10, 10, 14, 16, 17, 12, 14, 15, 14, 16, 14, 16, 13, 11,
  14, 12, 15, 17, 11, 17, 13, 15, 18, 16, 16, 14, 16, 16, 14, 13, 18, 11, 18, 13, 13, 10, 13, 13, 11,
  12, 16, 12, 10, 13, 12, 14, 14, 11, 14, 13, 17, 12, 6, 12, 15, 12, 18, 17, 11, 15, 13, 15, 17, 18,
  14, 20, 13, 11, 14, 11, 18, 16, 11, 13, 8, 15, 12, 8, 15, 13, 9, 15, 13, 13, 16, 11, 14, 13, 14,
  12, 16, 19, 13, 12, 17, 9, 12, 20, 12, 13, 14, 15, 16, 14, 11, 12, 10, 12, 15, 13, 17, 13, 15, 14,
  12, 9, 11, 15, 13, 10, 14, 16, 14, 16, 12, 14, 7, 11, 14, 12, 16, 16, 13, 6, 17, 13, 15, 14, 17,
  15]

private def Cs9 : List ℕ :=
[
  14, 14, 13, 18, 20, 16, 12, 11, 12, 12, 15, 14, 9, 14, 12, 10, 13, 12, 20, 16, 15, 18, 13, 12, 20,
  17, 9, 13, 15, 10, 15, 14, 12, 18, 17, 17, 12, 14, 14, 14, 14, 16, 17, 13, 14, 12, 11, 16, 11, 13,
  13, 18, 11, 14, 16, 12, 15, 16, 13, 14, 13, 17, 14, 16, 19, 17, 13, 12, 14, 13, 13, 12, 11, 11, 11,
  18, 11, 16, 14, 14, 15, 19, 11, 15, 14, 10, 14, 17, 13, 14, 18, 9, 12, 17, 16, 11, 13, 16, 13, 11,
  15, 15, 19, 13, 9, 15, 13, 15, 17, 11, 15, 13, 12, 12, 8, 11, 12, 12, 10, 11, 11, 14, 15, 16, 17,
  11, 17, 11, 14, 14, 17, 13, 12, 22, 13, 13, 16, 13, 13, 13, 14, 12, 18, 14, 16, 11, 17, 10, 15, 13,
  15, 13, 16, 13, 17, 7, 11, 15, 13, 10, 18, 15, 12, 15, 13, 15, 13, 15, 14, 19, 11, 14, 15, 15, 19,
  16]

private def Cs10 : List ℕ :=
[
  15, 9, 13, 13, 10, 14, 15, 15, 13, 15, 16, 11, 12, 13, 14, 14, 13, 16, 14, 14, 18, 13, 12, 15, 16,
  14, 12, 16, 14, 19, 11, 11, 13, 12, 13, 9, 14, 13, 12, 9, 13, 17, 12, 13, 16, 13, 16, 11, 13, 13,
  18, 15, 16, 16, 15, 13, 8, 14, 14, 17, 12, 13, 15, 12, 13, 12, 14, 14, 13, 14, 14, 10, 16, 10, 14,
  14, 17, 14, 15, 16, 12, 12, 13, 11, 15, 15, 17, 13, 13, 12, 8, 9, 17, 16, 14, 19, 13, 15, 10, 14,
  15, 15, 14, 10, 18, 15, 7, 10, 11, 15, 15, 12, 15, 15, 17, 15, 15, 14, 17, 17, 17, 10, 13, 18, 12,
  13, 14, 14, 14, 13, 13, 16, 13, 14, 12, 15, 12, 15, 11, 15, 14, 15, 15, 18, 13, 13, 15, 14, 15, 16,
  10, 9, 12, 15, 16, 11, 14, 14, 15, 8, 13, 20, 12, 15, 16, 14, 14, 15, 15, 13, 17, 16, 11, 17, 13,
  11]

private def Cs11 : List ℕ :=
[
  14, 12, 13, 13, 12, 11, 15, 13, 16, 14, 12, 14, 10, 18, 15, 14, 13, 16, 14, 13, 15, 5, 15, 13, 13,
  12, 17, 15, 16, 10, 15, 17, 10, 9, 14, 20, 12, 13, 10, 14, 14, 10, 13, 11, 15, 12, 13, 16, 15, 17,
  14, 18, 16, 14, 9, 9, 14, 12, 15, 14, 14, 14, 13, 12, 17, 13, 11, 13, 11, 12, 14, 14, 17, 12, 9,
  13, 14, 17, 15, 9, 21, 14, 10, 13, 13, 14, 16, 17, 9, 15, 18, 16, 9, 9, 11, 13, 16, 13, 8, 15,
  14, 14, 14, 14, 12, 12, 10, 14, 11, 15, 16, 14, 16, 10, 12, 15, 14, 13, 16, 17, 12, 13, 18, 12, 13,
  13, 11, 14, 16, 16, 15, 12, 12, 14, 15, 16, 11, 13, 12, 11, 14, 16, 13, 12, 17, 14, 14, 14, 11, 11,
  16, 18, 15, 10, 11, 8, 14, 8, 13, 18, 11, 18, 19, 18, 7, 12, 14, 15, 10, 14, 12, 16, 11, 14, 11,
  16]

private def Cs12 : List ℕ :=
[
  10, 17, 15, 14, 17, 19, 14, 13, 15, 13, 14, 13, 8, 7, 11, 11, 15, 16, 17, 15, 17, 15, 8, 14, 9,
  13, 13, 15, 19, 9, 12, 14, 12, 16, 19, 13, 12, 11, 14, 13, 12, 14, 13, 12, 8, 16, 12, 16, 13, 17,
  11, 11, 12, 12, 18, 15, 10, 13, 19, 15, 17, 11, 17, 15, 15, 13, 13, 12, 11, 16, 12, 15, 14, 15, 18,
  17, 11, 11, 13, 13, 14, 15, 14, 12, 13, 15, 9, 13, 17, 10, 14, 14, 15, 15, 13, 16, 16, 14, 11, 13,
  13, 17, 10, 16, 10, 14, 16, 15, 15, 11, 10, 13, 18, 17, 11, 11, 12, 13, 13, 17, 12, 16, 16, 14, 14,
  13, 13, 15, 11, 11, 16, 15, 12, 14, 17, 13, 14, 13, 8, 13, 13, 15, 15, 17, 11, 11, 14, 21, 13, 11,
  14, 16, 12, 19, 17, 12, 15, 18, 14, 16, 16, 12, 12, 15, 13, 9, 15, 12, 11, 14, 11, 14, 16, 8, 14,
  12]

private def Cs13 : List ℕ :=
[
  12, 12, 13, 13, 11, 11, 13, 16, 14, 16, 14, 14, 17, 14, 17, 9, 12, 13, 14, 16, 13, 13, 16, 18, 16,
  12, 8, 15, 16, 13, 10, 15, 16, 14, 9, 16, 15, 14, 13, 11, 12, 14, 10, 14, 17, 9, 15, 12, 16, 12,
  13, 13, 18, 11, 11, 15, 14, 18, 10, 9, 17, 15, 15, 14, 15, 14, 15, 12, 10, 12, 13, 18, 19, 7, 15,
  13, 13, 16, 12, 15, 12, 15, 11, 17, 10, 12, 14, 12, 13, 19, 17, 11, 9, 13, 16, 13, 14, 12, 16, 13,
  15, 16, 15, 17, 12, 12, 9, 11, 14, 15, 19, 12, 12, 12, 12, 10, 18, 18, 14, 10, 12, 16, 11, 17, 12,
  17, 12, 13, 14, 12, 8, 18, 14, 12, 10, 15, 15, 16, 13, 13, 17, 15, 15, 16, 14, 14, 17, 14, 15, 13,
  12, 11, 15, 13, 8, 16, 14, 13, 7, 15, 15, 11, 14, 16, 14, 14, 14, 13, 14, 11, 13, 13, 13, 16, 11,
  16]

private def Cs14 : List ℕ :=
[
  12, 10, 11, 13, 12, 16, 14, 16, 14, 14, 15, 14, 11, 15, 14, 10, 15, 9, 14, 12, 12, 6, 20, 12, 15,
  13, 11, 13, 13, 11, 14, 14, 10, 11, 15, 13, 9, 13, 14, 16, 16, 12, 12, 10, 15, 11, 11, 14, 12, 20,
  12, 16, 16, 15, 15, 13, 11, 14, 10, 14, 14, 10, 15, 11, 20, 12, 15, 16, 14, 9, 19, 14, 12, 15, 15,
  13, 13, 12, 15, 13, 10, 17, 14, 16, 12, 9, 12, 11, 10, 9, 11, 13, 12, 12, 19, 8, 17, 16, 10, 11,
  14, 16, 11, 12, 14, 9, 17, 12, 16, 10, 11, 9, 16, 16, 10, 11, 13, 12, 13, 19, 14, 15, 16, 17, 15,
  7, 13, 18, 14, 13, 15, 12, 12, 11, 15, 15, 12, 16, 14, 16, 13, 15, 17, 10, 13, 10, 15, 10, 15, 17,
  19, 14, 9, 12, 10, 12, 13, 11, 16, 13, 10, 13, 16, 11, 13, 17, 17, 15, 15, 11, 9, 13, 15, 14, 16,
  15]

private def Cs15 : List ℕ :=
[
  11, 16, 17, 12, 11, 18, 13, 15, 9, 8, 12, 16, 11, 17, 11, 13, 13, 16, 13, 8, 13, 14, 16, 14, 10,
  17, 12, 13, 11, 18, 12, 14, 16, 16, 13, 14, 17, 16, 10, 13, 12, 7, 17, 11, 15, 14, 12, 13, 14, 14,
  10, 18, 11, 18, 15, 11, 12, 21, 11, 14, 18, 12, 15, 13, 10, 16, 10, 12, 14, 14, 10, 13, 14, 14, 14,
  13, 15, 8, 6, 17, 15, 11, 11, 17, 9, 15, 17, 12, 14, 14, 15, 12, 14, 13, 14, 12, 13, 14, 16, 18,
  10, 11, 14, 14, 14, 13, 20, 12, 11, 12, 15, 10, 8, 19, 15, 15, 14, 10, 14, 15, 16, 12, 14, 8, 12,
  16, 15, 12, 10, 14, 9, 9, 15, 13, 16, 20, 13, 11, 15, 14, 12, 17, 19, 14, 15, 15, 11, 12, 16, 13,
  13, 15, 14, 14, 10, 17, 14, 12, 7, 11, 10, 14, 12, 18, 17, 12, 13, 12, 13, 16, 14, 13, 14, 13, 16,
  8]

private def Cs16 : List ℕ :=
[
  19, 12, 13, 8, 13, 18, 15, 15, 17, 14, 12, 14, 11, 14, 14, 12, 13, 14, 16, 9, 12, 20, 12, 11, 12,
  12, 10, 10, 16, 11, 10, 18, 16, 15, 11, 21, 10, 15, 12, 15, 8, 15, 14, 17, 10, 10, 19, 17, 10, 11,
  17, 14, 14, 15, 14, 8, 11, 16, 12, 15, 14, 17, 11, 15, 14, 13, 15, 7, 16, 16, 8, 10, 12, 16, 14,
  14, 11, 8, 13, 16, 11, 14, 15, 11, 11, 16, 17, 13, 8, 13, 18, 16, 13, 17, 7, 16, 12, 11, 15, 12,
  17, 17, 11, 16, 20, 14, 15, 10, 10, 10, 14, 16, 18, 11, 13, 16, 14, 13, 9, 12, 14, 17, 19, 15, 13,
  14, 8, 14, 10, 14, 14, 15, 17, 14, 8, 16, 18, 9, 20, 14, 11, 13, 14, 15, 13, 11, 14, 14, 11, 17,
  11, 16, 16, 10, 12, 11, 12, 7, 15, 9, 19, 11, 17, 13, 14, 14, 18, 9, 10, 15, 16, 12, 13, 12, 11,
  14]

private def Cs17 : List ℕ :=
[
  10, 11, 12, 11, 16, 10, 12, 12, 16, 11, 11, 17, 12, 13, 16, 12, 13, 14, 17, 19, 16, 11, 12, 10, 16,
  14, 14, 11, 11, 14, 19, 16, 15, 9, 18, 14, 11, 12, 18, 15, 10, 15, 14, 10, 12, 12, 15, 11, 15, 16,
  12, 15, 12, 16, 11, 14, 14, 11, 10, 11, 13, 15, 21, 9, 13, 14, 19, 10, 15, 9, 9, 15, 14, 15, 10,
  18, 10, 13, 17, 13, 18, 10, 11, 13, 13, 12, 14, 16, 9, 14, 16, 13, 11, 16, 13, 13, 16, 15, 20, 9,
  12, 14, 15, 12, 12, 9, 11, 16, 13, 13, 16, 16, 12, 12, 12, 15, 9, 14, 15, 16, 19, 12, 14, 13, 12,
  12, 11, 16, 7, 15, 16, 10, 15, 9, 15, 12, 16, 10, 15, 12, 12, 18, 12, 8, 10, 15, 9, 11, 12, 12,
  15, 10, 12, 13, 8, 14, 10, 15, 18, 10, 12, 15, 14, 9, 11, 16, 12, 16, 12, 11, 11, 16, 14, 17, 14,
  15]

private def Cs18 : List ℕ :=
[
  14, 7, 14, 13, 18, 8, 10, 13, 13, 14, 19, 14, 14, 15, 15, 15, 12, 12, 12, 17, 9, 10, 14, 14, 17,
  10, 18, 18, 12, 13, 10, 18, 13, 16, 12, 13, 9, 12, 13, 10, 16, 10, 9, 11, 16, 12, 12, 11, 14, 15,
  14, 12, 16, 16, 12, 11, 17, 17, 12, 10, 18, 13, 15, 11, 15, 14, 16, 17, 13, 13, 13, 10, 12, 14, 10,
  15, 13, 11, 16, 14, 16, 17, 12, 12, 13, 9, 16, 16, 18, 14, 10, 16, 13, 15, 16, 14, 11, 16, 12, 12,
  10, 15, 16, 9, 15, 18, 11, 12, 14, 13, 15, 12, 14, 11, 13, 17, 11, 15, 11, 17, 15, 13, 12, 17, 9,
  16, 11, 12, 12, 15, 12, 15, 11, 12, 14, 12, 17, 16, 13, 8, 15, 14, 12, 13, 10, 12, 13, 12, 13, 14,
  12, 11, 13, 13, 16, 14, 13, 13, 12, 16, 13, 11, 16, 16, 16, 10, 13, 11, 15, 14, 11, 12, 13, 9, 15,
  16]

private def Cs19 : List ℕ :=
[
  14, 16, 17, 12, 13, 16, 17, 11, 9, 12, 11, 14, 14, 11, 17, 17, 5, 17, 15, 17, 11, 11, 14, 16, 14,
  14, 14, 13, 11, 12, 10, 13, 14, 14, 10, 14, 14, 15, 13, 15, 17, 15, 8, 15, 16, 9, 12, 14, 13, 11,
  14, 14, 14, 15, 13, 16, 12, 14, 11, 10, 15, 16, 15, 12, 21, 9, 11, 12, 10, 15, 17, 13, 19, 12, 14,
  15, 7, 11, 18, 9, 14, 16, 16, 10, 14, 14, 13, 17, 18, 12, 11, 14, 14, 11, 13, 18, 10, 13, 13, 9,
  10, 14, 13, 14, 12, 14, 15, 14, 18, 18, 13, 13, 12, 12, 14, 10, 11, 15, 8, 14, 16, 10, 10, 12, 17,
  11, 10, 15, 15, 12, 14, 14, 15, 17, 16, 14, 12, 14, 15, 13, 15, 10, 7, 12, 14, 14, 12, 14, 10, 12,
  10, 15, 12, 15, 10, 12, 16, 16, 12, 14, 14, 12, 14, 20, 12, 11, 12, 16, 10, 13, 17, 10, 12, 15, 19,
  12]

private def Cs : List ℕ :=
  Cs0 ++ Cs1 ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9
    ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17 ++ Cs18 ++ Cs19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem Cs_length : Cs.length = 3520 := by decide

private def chk (b : ℕ) : List ℕ → Bool
  | [] => true
  | c :: t => Nat.ble (cntw b 30) c && chk (b + 180) t

set_option maxRecDepth 10000 in
private theorem part0 : chk 179100 Cs0 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part1 : chk 210780 Cs1 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part2 : chk 242460 Cs2 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part3 : chk 274140 Cs3 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part4 : chk 305820 Cs4 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part5 : chk 337500 Cs5 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part6 : chk 369180 Cs6 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part7 : chk 400860 Cs7 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part8 : chk 432540 Cs8 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part9 : chk 464220 Cs9 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part10 : chk 495900 Cs10 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part11 : chk 527580 Cs11 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part12 : chk 559260 Cs12 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part13 : chk 590940 Cs13 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part14 : chk 622620 Cs14 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part15 : chk 654300 Cs15 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part16 : chk 685980 Cs16 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part17 : chk 717660 Cs17 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part18 : chk 749340 Cs18 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem part19 : chk 781020 Cs19 = true := by decide +kernel

private theorem chk_append (b : ℕ) (l₁ l₂ : List ℕ)
    (h1 : chk b l₁ = true) (h2 : chk (b + 180 * l₁.length) l₂ = true) :
    chk b (l₁ ++ l₂) = true := by
  induction l₁ generalizing b with
  | nil => simpa [chk] using h2
  | cons c t ih =>
    simp only [chk, List.cons_append, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    refine ih (b + 180) h1.2 ?_
    have e : b + 180 * (c :: t).length = b + 180 + 180 * t.length := by simp; omega
    rw [e] at h2
    exact h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem chk_all : chk 179100 Cs = true := by
  have h1 : chk 179100 (Cs0 ++ Cs1) = true :=
    chk_append 179100 (Cs0) Cs1 part0 (by
      have e : 179100 + 180 * (Cs0).length = 210780 := by decide
      rw [e]
      exact part1)
  have h2 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2) = true :=
    chk_append 179100 ((Cs0 ++ Cs1)) Cs2 h1 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1)).length = 242460 := by decide
      rw [e]
      exact part2)
  have h3 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2) Cs3 h2 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2).length = 274140 := by decide
      rw [e]
      exact part3)
  have h4 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3) Cs4 h3 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3).length = 305820 := by decide
      rw [e]
      exact part4)
  have h5 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4) Cs5 h4 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4).length = 337500 := by decide
      rw [e]
      exact part5)
  have h6 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5) Cs6 h5 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5).length = 369180 := by decide
      rw [e]
      exact part6)
  have h7 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6) Cs7 h6 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6).length = 400860 := by decide
      rw [e]
      exact part7)
  have h8 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7) Cs8 h7 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7).length = 432540 := by decide
      rw [e]
      exact part8)
  have h9 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8) Cs9 h8 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8).length = 464220 := by decide
      rw [e]
      exact part9)
  have h10 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9) Cs10 h9 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9).length = 495900 := by decide
      rw [e]
      exact part10)
  have h11 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10) Cs11 h10 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10).length = 527580 := by decide
      rw [e]
      exact part11)
  have h12 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11) Cs12 h11 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11).length = 559260 := by decide
      rw [e]
      exact part12)
  have h13 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12) Cs13 h12 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12).length = 590940 := by decide
      rw [e]
      exact part13)
  have h14 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13) Cs14 h13 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13).length = 622620 := by decide
      rw [e]
      exact part14)
  have h15 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14) Cs15 h14 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14).length = 654300 := by decide
      rw [e]
      exact part15)
  have h16 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15) Cs16 h15 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15).length = 685980 := by decide
      rw [e]
      exact part16)
  have h17 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16) Cs17 h16 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16).length = 717660 := by decide
      rw [e]
      exact part17)
  have h18 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17 ++ Cs18) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17) Cs18 h17 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17).length = 749340 := by decide
      rw [e]
      exact part18)
  have h19 : chk 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17 ++ Cs18 ++ Cs19) = true :=
    chk_append 179100 ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17 ++ Cs18) Cs19 h18 (by
      have e : 179100 + 180 * ((Cs0 ++ Cs1) ++ Cs2 ++ Cs3 ++ Cs4 ++ Cs5 ++ Cs6 ++ Cs7 ++ Cs8 ++ Cs9 ++ Cs10 ++ Cs11 ++ Cs12 ++ Cs13 ++ Cs14 ++ Cs15 ++ Cs16 ++ Cs17 ++ Cs18).length = 781020 := by decide
      rw [e]
      exact part19)
  exact h19

private theorem chk_getD (b : ℕ) (l : List ℕ) (j : ℕ) (hj : j < l.length)
    (h : chk b l = true) : cntw (b + 180 * j) 30 ≤ l.getD j 0 := by
  induction l generalizing b j with
  | nil => simp at hj
  | cons c t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      have e0 : b + 180 * 0 = b := by omega
      rw [e0]
      exact Nat.le_of_ble_eq_true h.1
    | succ j' =>
      simp only [List.getD_cons_succ]
      have e : b + 180 * (j' + 1) = (b + 180) + 180 * j' := by omega
      rw [e]
      exact ih (b + 180) j' (by simpa using hj) h.2

private theorem cnt_le (j : ℕ) (hj : j < 3520) : cnt j ≤ Cs.getD j 0 := by
  have hj' : j < Cs.length := by rw [Cs_length]; exact hj
  have h := chk_getD 179100 Cs j hj' chk_all
  have e : 179100 + 180 * j = B j := by unfold B; omega
  rw [e] at h
  exact h

private def okW : List ℕ → Bool
  | [] => true
  | a :: t => (if 5 ≤ t.length then decide (a + (t.take 5).sum ≤ 110) else true) && okW t

set_option maxRecDepth 10000 in
private theorem winOk : okW Cs = true := by decide +kernel

private theorem sum5_getD (u : List ℕ) (hu : 5 ≤ u.length) :
    u.getD 0 0 + u.getD 1 0 + u.getD 2 0 + u.getD 3 0 + u.getD 4 0 = (u.take 5).sum := by
  cases u with
  | nil => simp at hu
  | cons x0 u1 =>
    cases u1 with
    | nil => simp at hu
    | cons x1 u2 =>
      cases u2 with
      | nil => simp at hu
      | cons x2 u3 =>
        cases u3 with
        | nil => simp at hu
        | cons x3 u4 =>
          cases u4 with
          | nil => simp at hu
          | cons x4 u5 => simp [List.getD, List.take] <;> omega

private theorem okW_le (l : List ℕ) (k : ℕ) (h : okW l = true) (hk : k + 6 ≤ l.length) :
    l.getD k 0 + l.getD (k + 1) 0 + l.getD (k + 2) 0 + l.getD (k + 3) 0
      + l.getD (k + 4) 0 + l.getD (k + 5) 0 ≤ 110 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons a t =>
      simp only [okW] at h
      have h5 : 5 ≤ t.length := by simp at hk; omega
      rw [if_pos h5] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have e0 : (a :: t).getD 0 0 = a := List.getD_cons_zero
      have e1 : (a :: t).getD 1 0 = t.getD 0 0 := List.getD_cons_succ
      have e2 : (a :: t).getD 2 0 = t.getD 1 0 := List.getD_cons_succ
      have e3 : (a :: t).getD 3 0 = t.getD 2 0 := List.getD_cons_succ
      have e4 : (a :: t).getD 4 0 = t.getD 3 0 := List.getD_cons_succ
      have e5 : (a :: t).getD 5 0 = t.getD 4 0 := List.getD_cons_succ
      rw [e0, e1, e2, e3, e4, e5]
      have hs := sum5_getD t h5
      omega
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons a t =>
      simp only [okW, Bool.and_eq_true] at h
      have ht : okW t = true := h.2
      have hk' : k + 6 ≤ t.length := by simp at hk; omega
      have hh := ih t ht hk'
      have e1 : (a :: t).getD (k + 1) 0 = t.getD k 0 := List.getD_cons_succ
      have e2 : (a :: t).getD (k + 2) 0 = t.getD (k + 1) 0 := List.getD_cons_succ
      have e3 : (a :: t).getD (k + 3) 0 = t.getD (k + 2) 0 := List.getD_cons_succ
      have e4 : (a :: t).getD (k + 4) 0 = t.getD (k + 3) 0 := List.getD_cons_succ
      have e5 : (a :: t).getD (k + 5) 0 = t.getD (k + 4) 0 := List.getD_cons_succ
      rw [e1, e2, e3, e4, e5]
      exact hh

set_option maxRecDepth 10000 in
private theorem small : 110 ≤ Nat.primeCounting 601 := by decide +kernel

end Sieve720d

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro x y hx1 hx2 hx3 hy1 hy2 hsum hxe hyo hpx hpxy
  have hx900 : x ≤ 900 := hx2
  have hy810 : y ≤ 810000 := by
    have := Nat.pow_le_pow_left hx900 2
    omega
  have hπx : 110 ≤ Nat.primeCounting x :=
    le_trans Sieve720d.small (Nat.monotone_primeCounting (by omega : 601 ≤ x))
  let j := (y - 179100) / 180
  have hyge : 179100 ≤ y := by omega
  have hdec : y = 179100 + 180 * j + (y - 179100) % 180 := by
    have := Nat.div_add_mod (y - 179100) 180
    dsimp [j]
    omega
  have hmodlt : (y - 179100) % 180 < 180 := Nat.mod_lt _ (by norm_num)
  have hj : j < 3506 := by dsimp [j]; omega
  have hB1 : Sieve720d.B j ≤ y := by unfold Sieve720d.B; omega
  have hB6 : x + y ≤ Sieve720d.B (j + 6) := by unfold Sieve720d.B; omega
  have hpi : Nat.primeCounting (x + y) ≤ Nat.primeCounting (Sieve720d.B (j + 6)) :=
    Nat.monotone_primeCounting hB6
  have hchain : Nat.primeCounting (Sieve720d.B (j + 6)) ≤ Nat.primeCounting (Sieve720d.B j)
      + (Sieve720d.cnt j + Sieve720d.cnt (j + 1) + Sieve720d.cnt (j + 2)
        + Sieve720d.cnt (j + 3) + Sieve720d.cnt (j + 4) + Sieve720d.cnt (j + 5)) := by
    have a0 : Nat.primeCounting (Sieve720d.B (j + 1)) ≤ Nat.primeCounting (Sieve720d.B j) + Sieve720d.cnt j :=
      Sieve720d.block_le' j
    have a1 : Nat.primeCounting (Sieve720d.B (j + 2)) ≤ Nat.primeCounting (Sieve720d.B (j + 1)) + Sieve720d.cnt (j + 1) :=
      Sieve720d.block_le' (j + 1)
    have a2 : Nat.primeCounting (Sieve720d.B (j + 3)) ≤ Nat.primeCounting (Sieve720d.B (j + 2)) + Sieve720d.cnt (j + 2) :=
      Sieve720d.block_le' (j + 2)
    have a3 : Nat.primeCounting (Sieve720d.B (j + 4)) ≤ Nat.primeCounting (Sieve720d.B (j + 3)) + Sieve720d.cnt (j + 3) :=
      Sieve720d.block_le' (j + 3)
    have a4 : Nat.primeCounting (Sieve720d.B (j + 5)) ≤ Nat.primeCounting (Sieve720d.B (j + 4)) + Sieve720d.cnt (j + 4) :=
      Sieve720d.block_le' (j + 4)
    have a5 : Nat.primeCounting (Sieve720d.B (j + 6)) ≤ Nat.primeCounting (Sieve720d.B (j + 5)) + Sieve720d.cnt (j + 5) :=
      Sieve720d.block_le' (j + 5)
    omega
  have hcnts : Sieve720d.cnt j + Sieve720d.cnt (j + 1) + Sieve720d.cnt (j + 2)
      + Sieve720d.cnt (j + 3) + Sieve720d.cnt (j + 4) + Sieve720d.cnt (j + 5) ≤ 110 := by
    have b0 := Sieve720d.cnt_le j (by omega)
    have b1 := Sieve720d.cnt_le (j + 1) (by omega)
    have b2 := Sieve720d.cnt_le (j + 2) (by omega)
    have b3 := Sieve720d.cnt_le (j + 3) (by omega)
    have b4 := Sieve720d.cnt_le (j + 4) (by omega)
    have b5 := Sieve720d.cnt_le (j + 5) (by omega)
    have hlen : j + 6 ≤ Sieve720d.Cs.length := by rw [Sieve720d.Cs_length]; omega
    have w := Sieve720d.okW_le Sieve720d.Cs j Sieve720d.winOk hlen
    omega
  have hBy : Nat.primeCounting (Sieve720d.B j) ≤ Nat.primeCounting y :=
    Nat.monotone_primeCounting hB1
  omega
