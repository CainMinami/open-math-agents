import OMAReductions.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
For every n in (8004, 16008] with n % 3 = 2 and n + 1, 2n + 1 composite we take the first k with
6k + 1 prime and 6kn + 1 prime (searched by `wit`). A prime N is coprime to (sqrt N)!: a common
prime divisor q would be N itself and then N ≤ sqrt N. Primality of x up to 5022081 is certified by gcd(x, L) = 1 where L = lcm(1, ..., 2241)
(every m ≤ 2241 divides L, and a composite x ≤ 2241^2 has a divisor m in [2, sqrt x]);
the small values 6k + 1 ≤ 331 are checked against a literal list goodK of the primes ≡ 1 mod 6.
-/

namespace Aux

def goodK : List ℕ := [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331]

set_option maxHeartbeats 8000000 in
theorem goodK_prime : ∀ x ∈ goodK, x.Prime := by
  have h : goodK.all (fun p => decide p.Prime) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

def bigFac : ℕ := 3159049733681916181475536152893706524468113359501163997816419119048222377339492775893670915288209588264544644425735671954872965326655597346879849106641554901675404211760613316831137600035614795139899967524346444874816021437826778665817877243309809277627927376777020902422656105977946068244166627971560135999979290327805513555660746985282912426596941879062020411643446947124877429253602125461835209410410476282555628355648350991611932353847626390052527538202385438824448437686665374825213586373679723370681857338952764483002968964331237384025300064719639047810225636344850434750158830399081145004614889073357962489653644946864216712170890355678277103365764135291547106391739071458307372245810953505891974776319246259266137513310781105368658789311986116353393795261738970089308501699924565812184770634009486718054374259358488193090974336273741717437286881475253225663714051198744975339579586759462988609367333270331295871736437246199994050057886090186678344708665045760000

theorem bigFac_dvd {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ 2241) : m ∣ bigFac := by
  have hall : (List.range' 1 2241).all (fun d => decide (bigFac % d == 0)) = true := by
    decide +kernel
  have hmem : m ∈ List.range' 1 2241 := List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩
  have h := List.all_eq_true.mp hall m hmem
  simp only [decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

def isPrimeB (x : ℕ) : Bool :=
  decide (1 < x) && decide (x ≤ 5022081) &&
    (if x ≤ 331 then goodK.contains x else decide (2241 < x) && (Nat.gcd x bigFac == 1))

theorem prime_of_isPrimeB {x : ℕ} (h : isPrimeB x = true) : x.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hle⟩, hrest⟩ := h
  split_ifs at hrest with hsmall
  · rw [List.contains_iff_mem] at hrest
    exact goodK_prime x hrest
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨hbig, hcop⟩ := hrest
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm2 hmle hmd
    have hmm : m * m ≤ x := (Nat.le_sqrt).mp hmle
    have hmle' : m ≤ 2241 := by nlinarith
    have hmfac : m ∣ bigFac := bigFac_dvd (by omega) hmle'
    have hg : m ∣ Nat.gcd x bigFac := Nat.dvd_gcd hmd hmfac
    rw [hcop] at hg
    have hone : m ≤ 1 := Nat.le_of_dvd (by norm_num) hg
    omega

theorem coprime_sqrt_factorial {N : ℕ} (hp : N.Prime) : N.Coprime N.sqrt.factorial := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
  have hqN : q ∣ N := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  have hqf : q ∣ N.sqrt.factorial := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  have hqeq : q = N := by
    rcases (Nat.dvd_prime hp).mp hqN with h | h
    · have := hq.two_le
      omega
    · exact h
  subst hqeq
  have hle : q ≤ q.sqrt := (Nat.Prime.dvd_factorial hq).mp hqf
  have hlt : q.sqrt < q := Nat.sqrt_lt_self (by have := hp.two_le; omega)
  omega

def good (n k : ℕ) : Bool :=
  decide (0 < k) && decide (6 * k + 1 ≤ n) && isPrimeB (6 * k + 1) && isPrimeB (6 * k * n + 1)

def firstK (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if good n k then k else firstK n fuel (k + 1)

def wit (n : ℕ) : ℕ := firstK n 200 1

def admB (n : ℕ) : Bool :=
  decide (n % 3 = 2) && !isPrimeB (n + 1) && !isPrimeB (2 * n + 1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem checkAll_ok : ∀ j : Fin 8004,
    !(admB (8005 + j.val)) || good (8005 + j.val) (wit (8005 + j.val)) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h3 h1np h2np
  have b1 : decide (n % 3 = 2) = true := decide_eq_true h3
  have b2 : Aux.isPrimeB (n + 1) = false := by
    cases h : Aux.isPrimeB (n + 1) with
    | false => rfl
    | true => exact absurd (Aux.prime_of_isPrimeB h) h1np
  have b3 : Aux.isPrimeB (2 * n + 1) = false := by
    cases h : Aux.isPrimeB (2 * n + 1) with
    | false => rfl
    | true => exact absurd (Aux.prime_of_isPrimeB h) h2np
  have hadm : Aux.admB n = true := by
    simp [Aux.admB, b1, b2, b3]
  have hstep := Aux.checkAll_ok ⟨n - 8005, by omega⟩
  rw [show 8005 + (n - 8005) = n by omega] at hstep
  rw [show (!(Aux.admB n)) = false by rw [hadm]; rfl] at hstep
  have hgood : Aux.good n (Aux.wit n) = true := by simpa using hstep
  simp only [Aux.good, Bool.and_eq_true, decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨hk0, hkle⟩, hp6⟩, hpN⟩ := hgood
  refine ⟨Aux.wit n, hk0, hkle, Aux.prime_of_isPrimeB hp6, ?_⟩
  exact Aux.coprime_sqrt_factorial (Aux.prime_of_isPrimeB hpN)
