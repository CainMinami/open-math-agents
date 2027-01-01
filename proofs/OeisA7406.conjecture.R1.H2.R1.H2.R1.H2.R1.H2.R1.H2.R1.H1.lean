import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- by @benfavre: https://github.com/lefttosolve2/open-math-agents/commit/90220747929c2a271171395181a8ce29d8352d95

-- Step OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Adapted from the proof of OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (the band 600 < p <= 1200)
-- Credit: @huurou
-- Source: proofs/OeisA7406.conjecture.R1.H2.R1.H2.R1.H1.lean
-- Credit: @billylubanski (simultaneous sweep method, `num_div`, and `exclude_square`)
-- H1 := ∀ p q : ℕ, 1200 < p → p ≤ 2400 → p.Prime → 31 < p → 0 < q → q < p → ¬ p^3 ∣ OeisA7406.a q
/-!
# A007406. Modular simultaneous certificate for 1200 < p ≤ 2400 (adapted from the 600..1200 proof)

Let `A(q) = (q!)^2 * ∑_{k=1}^q 1/k^2` and `P` be the product of all 161 primes in `(1200, 2400]`.
Reducing `A(q)` and `(q!)^2` modulo `M = P^2` at each step keeps every intermediate integer
below `M`, while preserving `gcd(A(q), M) = gcd(A(q) % M, M)`. A 2399-step sweep verifies
`gcd(A(q), P^2) ∣ P * (q!)^2` for all `0 < q ≤ 2399`, so no prime `p ∈ (1200, 2400]` satisfies
`p^2 ∣ OeisA7406.a q` (and hence `¬ p^3 ∣ OeisA7406.a q`) for `0 < q < p`.
-/

namespace HarmonicProof2400

def A : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) ^ 2 * A n + (n.factorial) ^ 2

def P : ℕ :=
  4561056761624786203052755289636349055457120788085715562594657796766667447884029096584561421877179286907170625408232528693529148133940581355237903640560024219123262307318530160188867320034219431952171785409289964106382398356329826544122260085943707586531966841201467508830260598159904905047048146293772479237089118804376325172495076636743395250036251102550007707497632231834685269732829487801203461401967812701007705189536862328795635159579674131146356519175130603076895853915448487938875470048738397614993826455127549024323

def M : ℕ :=
  20803238782763181792616934506473844944700232107051999359647424011578904301872833426510768572781884904541613361408617913604270572307236982346160861604097823490408791982224252473096716219840420030327667223530167721686650335467969946387841330055586299807197084787634234852505696831116319554544715799281897883692105407668507751570757273743789029400677239650372621673198274746119986895255220837427174832330432391547801054920748232442126290426359980931006247344475999392498578865304471221451591535617641864034724315960390346527167822141332628755332759504220103366175520528892207236140940478965095624098310098558069839053936608535415324463423428751454555041403328356495297254968117052374161315504145012174205616624814241131898015353159081060237842478034955057778552745855199672814634613888327597319157644609055833992640907744233819117822584254619944558526749299782763648369566076437251577070203141962422850166919900889897365273607326453071838902631209725375598444363890939223346148499981348985293080097492009776221031508375652545023540483535749245608329

theorem M_eq : M = P ^ 2 := by decide +kernel

theorem num_div (q : ℕ) : OeisA7406.a q ∣ A q := by
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2) * (n.factorial : ℚ) ^ 2 =
        (A n : ℚ) := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have hn : ((↑(n + 1) : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
        Nat.factorial_succ, Nat.cast_mul, mul_pow, add_mul, ← mul_assoc (1 / _),
        div_mul_cancel₀ _ hn, one_mul, mul_left_comm, ih, A]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hq : (∑ k ∈ Finset.Icc 1 q, (1 : ℚ) / (k : ℚ) ^ 2) =
      Rat.divInt (A q : ℤ) ((q.factorial : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
      eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)))]
    exact hsum q
  unfold OeisA7406.a
  rw [hq]
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natAbs_dvd]
  exact Rat.num_dvd _ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero q)))

theorem exclude_square {p q P n : ℕ} (hp : p.Prime) (hq : q < p) (hP : p ∣ P)
    (hs : ¬ p ^ 2 ∣ P) (hc : Nat.gcd n (P ^ 2) ∣ P * (q.factorial) ^ 2) : ¬ p ^ 2 ∣ n := by
  intro hn
  have hcop : Nat.Coprime p q.factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hq) (hp.dvd_factorial.mp h))
  have hsq : p ^ 2 ∣ P ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_dvd_mul hP hP
  have hprod := dvd_trans (Nat.dvd_gcd hn hsq) hc
  exact hs (((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hprod)

theorem mem_product (p : ℕ) (hp : p.Prime) (hlo : 1200 < p) (hhi : p ≤ 2400) :
    p ∣ P ∧ ¬ p ^ 2 ∣ P := by
  have cop : Nat.Coprime p (Nat.factorial 48) :=
    hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt (by omega : 48 < p)) (hp.dvd_factorial.mp h))
  have check : ∀ i : Fin 2401, 1200 < i.val → i.val.gcd (Nat.factorial 48) = 1 →
      i.val ∣ P ∧ ¬ i.val ^ 2 ∣ P := by
    decide +kernel
  exact check ⟨p, Nat.lt_succ_of_le hhi⟩ hlo cop

/-- Modular sweep modulo `M = P ^ 2`: tracks `(A i % M, (i!)^2 % M)`. -/
def sweep : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, a, f =>
    let j := i + 1
    let j2 := j * j
    let b := (j2 * a + f) % M
    let g := (j2 * f) % M
    (P * g % Nat.gcd b M == 0) && sweep k j b g

theorem sweep_ok {k i q : ℕ} (lo : i < q) (hi : q ≤ i + k)
    (hs : sweep k i (A i % M) (i.factorial ^ 2 % M) = true) :
    Nat.gcd (A q) M ∣ P * (q.factorial) ^ 2 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hb : ((i + 1) * (i + 1) * (A i % M) + i.factorial ^ 2 % M) % M = A (i + 1) % M := by
      rw [A, pow_two (i + 1), Nat.add_mod, Nat.mul_mod ((i + 1) * (i + 1)),
        Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hg : ((i + 1) * (i + 1) * (i.factorial ^ 2 % M)) % M = (i + 1).factorial ^ 2 % M := by
      rw [Nat.factorial_succ, Nat.mul_pow, pow_two (i + 1),
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [sweep, Bool.and_eq_true, beq_iff_eq, hb, hg] at hs
    rcases Nat.eq_or_lt_of_le lo with he | he
    · rw [← he]
      have hgcd : Nat.gcd (A (i + 1) % M) M = Nat.gcd (A (i + 1)) M := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      have hd : Nat.gcd (A (i + 1)) M ∣ P * ((i + 1).factorial ^ 2 % M) := by
        rw [← hgcd]
        exact Nat.dvd_of_mod_eq_zero hs.1
      have hdecomp : P * (i + 1).factorial ^ 2 =
          M * (P * ((i + 1).factorial ^ 2 / M)) + P * ((i + 1).factorial ^ 2 % M) := by
        calc P * (i + 1).factorial ^ 2
            = P * (M * ((i + 1).factorial ^ 2 / M) + (i + 1).factorial ^ 2 % M) :=
              congrArg (P * ·) (Nat.div_add_mod ((i + 1).factorial ^ 2) M).symm
          _ = M * (P * ((i + 1).factorial ^ 2 / M)) + P * ((i + 1).factorial ^ 2 % M) := by
              rw [mul_add, mul_left_comm]
      rw [hdecomp]
      exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) hd
    · exact ih he (by omega) hs.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sweep_all : sweep 2399 0 0 1 = true := by decide +kernel

theorem checked_gcd (q : ℕ) (lo : 0 < q) (hi : q ≤ 2399) :
    Nat.gcd (A q) (P ^ 2) ∣ P * (q.factorial) ^ 2 := by
  rw [← M_eq]
  have h0a : A 0 % M = 0 := by simp [A]
  have h0f : Nat.factorial 0 ^ 2 % M = 1 := by decide +kernel
  exact sweep_ok (k := 2399) lo hi (by rw [h0a, h0f]; exact sweep_all)

theorem short_square {p q : ℕ} (hp : p.Prime) (hlo : 1200 < p) (hhi : p ≤ 2400)
    (hpos : 0 < q) (hq : q < p) : ¬ p ^ 2 ∣ OeisA7406.a q := by
  obtain ⟨hP, hs⟩ := mem_product p hp hlo hhi
  intro h
  exact exclude_square hp hq hP hs (checked_gcd q hpos (by omega)) (h.trans (num_div q))

end HarmonicProof2400

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi hp _h31 hpos hq h
  exact HarmonicProof2400.short_square hp hlo hhi hpos hq
    (dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) h)
