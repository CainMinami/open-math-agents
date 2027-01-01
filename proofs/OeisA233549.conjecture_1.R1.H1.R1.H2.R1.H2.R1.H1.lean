import OMAReductions.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA233549.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new witness search, shared primality certificates and interval proof)
-- Credit: The Formal Conjectures Authors, Zhi-Wei Sun (conjecture)
-- Source: https://oeis.org/A233549
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/233549.lean
-- Credit: @johnbeard and @dreadloop for the finite-range reductions
-- Credit: @walterreade for the cuts at 11000 and 22000
-- Source: https://lefttosolve.com/r/132280
-- Source: https://lefttosolve.com/r/163699
-- Credit: @NickPlaysCrypto for the totient and Lucas verifiers and their soundness proofs
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422
-- Credit: @mattdax for the indexed witness proof through 11000, adapted here
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/359212

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for the totient and Lucas verifiers and their soundness proofs.

/-!
For each n from 11001 through 22000 we search a fixed list of primes.
We use the Lucas criterion from Mathlib for each shared certificate.
The 643 candidate products are stored with their Lucas bases. The quotient and offset in
place recover an index, and xVal reconstructs the corresponding product. The proof independently
checks every witness, totient and primality certificate used.
-/
namespace Interval233549

open Nat (beq ble)

def trial (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | k+1,t =>
    let q := t.land 255
    bif beq (x.mod q) 0 then q else trial x k (t.shiftRight 8)

def factor (x : ℕ) : ℕ :=
  bif beq (x.gcd 2333412669589611285729651319674436033366355974195700909970) 1 then x else trial x 35 0xe98b89837f716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b07050302

def lpfTab (x : ℕ) : ℕ :=
  let q := factor x
  bif beq q x then 0 else q

def phiRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, x =>
    let q := lpfTab x
    bif beq x 1 then 1 else
    bif beq q 0 then x-1 else
    let m := x.div q
    Nat.mul (bif beq (m.mod q) 0 then q else q-1) (phiRec k m)

def phiTab (x : ℕ) := phiRec 15 x

def lucasPage (j : ℕ) : ℕ :=
  bif ble j 0 then
    0x744003495761950323a229c5f699d460982590526a8f368920a70cdd805b20ee308ddd3a2c66222c8909008893161a8bbd8a89890330f465c8ac2af51504278e12c82806212402d5800b1714e464d448e19a5239380d6521300c127e49ed953885166b2284944d31b3703886b081eeb415056a6d50519075506422c01a080cfa3b424b99b59301351ca4151458c61200ee53cd90804f200a4590400c196713442b542618183250eca48800908146404cca0598a1464c60f8559441310dc6c184ac03cb116e060a80e2008305260e9c88818834d6451849c882a449662128ee0820120e60c08e3116514541169022480b239aa50a08a0a1fa0f864f285200c4d104473c4022b5133984eb680d11ff5112a4684681981513e26699c5290b163c28608831aec83e40996c1dc368800443e482310a086f6edcc96cc03f117210b05e28b989021e7eccaa5871e01a26a9e1ea89410802b2d8fe891b211083f80ca380b21f62a291341abd162b0e51d8fab9712bc00970ae10ec61fe4af9538121f35a64638478101f141081488ce193c5196ea288b588f311e402d597d2122328e279ce144170419685e1936c138314c6858c309b972006000b4339891332c476c8121949779e20b4504d27696bc420cd171040158c6710dfa28cc436821558281036
  else
    bif ble j 1 then
      0x52dc268c91e212ba41401714620be024d6c1ae064925e02cec0c00cf0b1344924289572081510064849c44ba67660c63184514b3337ea06a9402b26c2410816cc1cc989224f61944018894708040bc520901f807ae2aa0de1ac812b48f184c99023222ae059c02a91b5488ac38163a8a0009c6275d502254574e03bc8818818307040cc822504810d105a4800b08032f463b6cb1b41b14e42b4882ab863202409841e032e7947a28a883430ceb778629916d9091800a21f446c888061e462ac836917b20ac62e44c9404211b43168827136d337c4c64c0912276004ce55045a905614822d44ee180c4260228a411b10970062320dd6080b10a6232bc12295f2072a53050488f51020e68642a880f21d62019ca5937084f8606462a89df140221bc8b2c82f355cc10492691e73428c2b4a12a3df20dc61484458b23302665cd5500917779e20b7cb09a061406805d8fe0008101d008cde688af1008886481a005f369623a0969882a154ee07d4381160035ce2f48550a6f22bcc285117001f11ff2795c4a895312c42654d4b815c171b8f081ba494821030170d3821ff243c491048890cf515840de8fb594c25ac610c8c5a9567307010851b3149244a4cc587a0abd160ca7a100e193891502248c02aab62770205c90b9a384254201843a080c
    else
      0x714d13410dd325860f9a0b0a0650202120444e0a2770ce329515019b519263149bf2c6023b2679fd3c0842484aa232000da1a20f62e4045a9965210a239488499b931f643188144097324aaea8d3093c7a1ec219040230d545764c9dd6e0c1ab43a31105539224a30eaeec92dd83b23ea4888c429143537e67a90cb1b9b100e44d5470b1b352b408494c80018803620584e119ece3a8250c4cea1dd102310e453598e57110e9d440680f31004205ccd36bb5323c2435c33204b7510000047f0bf744daa57d01e10ec22fe659181c083451c66314875b81f406da2c18ce1ba13024ec41039389301cd21d85570a2e0056405d80e9000

def row (i : ℕ) :=
  (lucasPage (i.div 256)).shiftRight (Nat.mul 15 (i.mod 256))

def offset (q : ℕ) :=
  Nat.land (Nat.shiftRight 0x49591260a4697e419204d32fd9c74142001a203cae4ac000c4031c4b71ac013183811c03008082640c69cbb0042f100ec074320451704014005b803c000f07b0009e0284e05003000270000e0400971c3c0b0c401437000070ac340102405c011a81713c5d04c251d00e00c2d02c990282305c020140009c0c0c413014320a419158310a0190100a2702003c040340505c41304e4000040807415c0504c020742b09404000391e4000000102c050440b06401044020040b014050100203800068000240503c1108c300040d05003020010540000c1806c050140101803014090980400400040000000000001020010000c (Nat.mul 10 (q.mod 193))) 1023

def xVal (i : ℕ) : ℕ :=
  let q := (row i).land 2047
  let y := Nat.mul 8 (Nat.add (Nat.mul 643 q) (((i.add 643).sub (offset q)).mod 643))
  bif beq y 373856 then 373860 else y

def xBase (i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 0xef5beba657dd5d344d2c7143 (Nat.mul 6 (((row i).shiftRight 11).land 15))) 63

def place (x : ℕ) : ℕ :=
  let y := x.div 8
  (y.add (offset (y.div 643))).mod 643

def pick (n : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 =>
    let p := Nat.land (Nat.shiftRight 0x16a03c40878061007a030402c8043001a034c08c800b002603ec00f805300da06440148065018e019c0a5809d000a00ac01a8047004a01c404481010022025c09e80a3009e001c00e80a702a2070405f815b00fe020c001818d005e012404a81cd034a00ec099808b002e06c4077813903ce057406280ad01ca03a406f806b02f607240598175039e046c0f981a301c605840cc8115021a000809b8125036e074c083817f035e06ec0f5816703ee06140b781df869e095db7b8305047353de774cd6b (Nat.mul 15 k)) 32767
    let x := Nat.mul (p.sub 1) (phiTab (n.sub p))
    bif ble p (n-1) && beq (xVal (place x)) x then p else pick n k

def witP (n : ℕ) := pick n 104
def witIdx (n : ℕ) :=
  let p := witP n
  place ((p-1)*phiTab (n-p))

def sieve : ℕ := 0x55201f820b12e5d6042f736e732d526fbd3cf1bd0ff449e8fc3b285df780cb08979113e914c4909fc82ea8d7733797baf81b1f4c85fcf51a1e352a79393cf4163a06825b5148294f7bb8114ac7a2d38357d33fe02d5cafcacee000000000000000000000000000000000000


lemma sieve_eq : sieve = Nat.factorial 148 := by decide +kernel

def isPrimeSmall (n : ℕ) : Bool :=
  if n ≤ 148 then decide n.Prime
  else ble n 22000 && beq (Nat.gcd n sieve) 1

lemma isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  split at h
  · exact of_decide_eq_true h
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, sieve_eq] at h
    have hp : n.Coprime (Nat.factorial 148) := h.2
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)] at hp
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hn
    have low : 149 ≤ n.minFac := hp
    have := Nat.mul_le_mul low low
    rw [pow_two] at hsq
    omega

def checkPhiEntry (x : ℕ) : Bool :=
  if x > 22000 then true
  else if x == 0 then true
  else if x == 1 then decide (phiTab 1 = 1)
  else
    let q := lpfTab x
    if q == 0 then
      isPrimeSmall x && decide (phiTab x = x - 1)
    else
      decide (2 ≤ q) && decide (q < x) && decide (lpfTab q = 0) && decide (x % q = 0) &&
      (let m := x / q
       if m % q == 0 then decide (phiTab x = q * phiTab m)
       else decide (phiTab x = (q - 1) * phiTab m))

def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

lemma checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

lemma checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

set_option maxHeartbeats 5000000 in
lemma phi_all_ok : checkTree checkPhiEntry 15 0 = true := by
  iterate 4 (all_goals apply checkTree_merge)
  all_goals decide +kernel

lemma lpf_zero_prime (x : ℕ) (hx2 : 2 ≤ x) (hxN : x ≤ 22000) (h0 : lpfTab x = 0) :
    x.Prime := by
  have h := checkTree_sound checkPhiEntry 15 0 phi_all_ok x (Nat.zero_le _) (by omega)
  unfold checkPhiEntry at h
  have h1 : ¬ x > 22000 := by omega
  have h2 : (x == 0) = false := by simp; omega
  have h3 : (x == 1) = false := by simp; omega
  simp only [h1, ↓reduceIte, h2, h3, Bool.false_eq_true, h0, beq_self_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound x h.1

lemma phiTab_eq (x : ℕ) (hx1 : 1 ≤ x) (hxN : x ≤ 22000) :
    x.totient = phiTab x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have h := checkTree_sound checkPhiEntry 15 0 phi_all_ok x (Nat.zero_le _) (by omega)
    unfold checkPhiEntry at h
    have h1 : ¬ x > 22000 := by omega
    have h2 : (x == 0) = false := by simp; omega
    simp only [h1, ↓reduceIte, h2, Bool.false_eq_true] at h
    by_cases hx1' : x = 1
    · subst hx1'; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h; simpa using h.symm
    · have h3 : (x == 1) = false := by simp; omega
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hq0 : lpfTab x = 0
      · simp only [hq0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have hp : x.Prime := isPrimeSmall_sound x h.1
        rw [Nat.totient_prime hp, h.2]
      · have hq0b : (lpfTab x == 0) = false := by simp [hq0]
        simp only [hq0b, Bool.false_eq_true, ↓reduceIte] at h
        set q := lpfTab x
        set m := x / q
        rw [Bool.and_eq_true] at h
        have hmeta := h.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
        obtain ⟨⟨⟨hq2, hqx⟩, hqlpf⟩, hxdvd⟩ := hmeta
        have hqp : q.Prime := lpf_zero_prime q hq2 (by omega) hqlpf
        have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
        have hm_lt : m < x := Nat.div_lt_self (by omega) (by omega)
        have hxm : x = q * m := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hxdvd)).symm
        have ihm : m.totient = phiTab m := ih m hm_lt hm_pos (by omega)
        have hrem := h.2
        by_cases hmq : m % q = 0
        · simp only [hmq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hrem
          have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmq
          rw [hrem, ← ihm]
          conv_lhs => rw [hxm]
          rw [Nat.totient_mul_of_prime_of_dvd hqp hdvd]
        · have hmqb : (m % q == 0) = false := by simp [hmq]
          simp only [hmqb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrem
          have hndvd : ¬ q ∣ m := fun hd => hmq (Nat.mod_eq_zero_of_dvd hd)
          have hcop : q.Coprime m := hqp.coprime_iff_not_dvd.mpr hndvd
          rw [hrem, ← ihm]
          conv_lhs => rw [hxm]
          rw [Nat.totient_mul hcop, Nat.totient_prime hqp]

-- Part 2: 6-bit Windowed Strict Modular Exponentiation (depth <= 15 for 90-bit e!) & Lucas Primality

def powModFast6 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e == 0 then 1 % m
    else
      let r64 := (powModFast6 a m k (e / 64)) ^ 64 % m
      (r64 * (a ^ (e % 64) % m)) % m

lemma powModFast6_zmod (a m k e : ℕ) (he : e < 64 ^ k) :
    (powModFast6 a m k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    unfold powModFast6
    rw [ZMod.natCast_mod]
    simp
  | succ k ih =>
    unfold powModFast6
    by_cases h0 : e = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have h0b : (e == 0) = false := by simp [h0]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 64 < 64 ^ k := by rw [Nat.pow_succ] at he; omega
      have hrec := ih (e / 64) hdiv
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, hrec,
          ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, mul_comm (e / 64) 64, ← pow_add]
      congr 1
      omega

def powMod96 (a e m : ℕ) : ℕ × ℕ :=
  (powModFast6 (a % m) m 15 e, if e < 64 ^ 15 then 0 else 1)

lemma powMod96_zmod (a e m : ℕ) (h0 : (powMod96 a e m).2 = 0) :
    ((powMod96 a e m).1 : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod96 at h0 ⊢
  dsimp only at h0 ⊢
  have he : e < 64 ^ 15 := by
    by_contra hge
    simp at h0
    norm_num at hge
    omega
  rw [powModFast6_zmod (a % m) m 15 e he, ZMod.natCast_mod]

def strip24 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if decide (2 ≤ q) && decide (x % q = 0) then strip24 q k (x / q) else x

def residual (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let y := residual x k
    strip24 (factor y) 24 y

def xQ (i k : ℕ) : ℕ :=
  let y := residual (xVal i) k
  bif beq y 1 then 0 else factor y

lemma strip24_prime_dvd (q k x : ℕ) {p : ℕ} (hp : p.Prime) (hpx : p ∣ x) :
    (2 ≤ q ∧ p ∣ q) ∨ p ∣ strip24 q k x := by
  induction k generalizing x with
  | zero => exact Or.inr hpx
  | succ k ih =>
    unfold strip24
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hmul : q * (x / q) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2)
      rw [← hmul] at hpx
      rcases hp.dvd_mul.mp hpx with h1 | h2
      · exact Or.inl ⟨hc.1, h1⟩
      · exact ih (x / q) h2
    · exact Or.inr hpx

def checkFactor (X a P q : ℕ) : Bool :=
  if q == 0 then true
  else
    let r := powMod96 a (X ^ 4 / q) P
    decide (2 ≤ q) && decide (q ≤ 22000) && decide (lpfTab q = 0) &&
    decide (X % q = 0) && decide (r.2 = 0) && decide (r.1 % P != 1)

def checkXEntry (i : ℕ) : Bool :=
  if i ≥ 643 then true
  else
    let X := xVal i
    if X == 1 then true
    else
      let a := xBase i
      let P := X ^ 4 + 1
      let r0 := powMod96 a (X ^ 4) P
      let q0 := xQ i 0; let q1 := xQ i 1; let q2 := xQ i 2
      let q3 := xQ i 3; let q4 := xQ i 4; let q5 := xQ i 5
      let rem := strip24 q5 24 (strip24 q4 24 (strip24 q3 24 (strip24 q2 24 (strip24 q1 24 (strip24 q0 24 X)))))
      decide (2 ≤ X) && decide (r0.2 = 0) && decide (r0.1 % P = 1) && decide (rem = 1) &&
      checkFactor X a P q0 && checkFactor X a P q1 && checkFactor X a P q2 &&
      checkFactor X a P q3 && checkFactor X a P q4 && checkFactor X a P q5

set_option maxHeartbeats 5000000 in
lemma x_all_ok : checkTree checkXEntry 10 0 = true := by
  iterate 3 (all_goals apply checkTree_merge)
  all_goals decide +kernel

lemma zmod_pow_ne_one_of_checkFactor {X a P q : ℕ} (hP : 2 ≤ P)
    (hcf : checkFactor X a P q = true) (hq2 : 2 ≤ q) :
    q.Prime ∧ ((a : ZMod P) ^ (X ^ 4 / q) ≠ 1) := by
  unfold checkFactor at hcf
  have hq0 : (q == 0) = false := by simp; omega
  simp only [hq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hcf
  obtain ⟨⟨⟨⟨⟨_, hqN⟩, hqlpf⟩, _⟩, hr2⟩, hr1⟩ := hcf
  have hqp : q.Prime := lpf_zero_prime q hq2 hqN hqlpf
  refine ⟨hqp, ?_⟩
  intro heq
  have : NeZero P := ⟨by omega⟩
  have : Fact (1 < P) := ⟨by omega⟩
  have hz := powMod96_zmod a (X ^ 4 / q) P hr2
  rw [heq] at hz
  have h2 := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_one] at h2
  exact hr1 h2

lemma xVal_prime (i : ℕ) (hi : i < 643) : ((xVal i) ^ 4 + 1).Prime := by
  have h := checkTree_sound checkXEntry 10 0 x_all_ok i (Nat.zero_le _) (by omega)
  unfold checkXEntry at h
  have hnotge : ¬ i ≥ 643 := by omega
  simp only [hnotge, ↓reduceIte] at h
  set X := xVal i
  by_cases hX1 : X = 1
  · rw [hX1]; norm_num
  · have hX1b : (X == 1) = false := by simp [hX1]
    simp only [hX1b, Bool.false_eq_true, ↓reduceIte] at h
    set a := xBase i
    set P := X ^ 4 + 1
    set q0 := xQ i 0; set q1 := xQ i 1; set q2 := xQ i 2
    set q3 := xQ i 3; set q4 := xQ i 4; set q5 := xQ i 5
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hX2, hr02⟩, hr01⟩, hrem⟩, hcf0⟩, hcf1⟩, hcf2⟩, hcf3⟩, hcf4⟩, hcf5⟩ := h
    simp only [decide_eq_true_eq] at hX2 hr02 hr01 hrem
    have hP2 : 2 ≤ P := by
      have : 1 ≤ X ^ 4 := Nat.one_le_pow 4 X (by omega)
      omega
    have : NeZero P := ⟨by omega⟩
    have hfull : (a : ZMod P) ^ (P - 1) = 1 := by
      rw [show P - 1 = X ^ 4 by omega, ← powMod96_zmod a (X ^ 4) P hr02]
      rw [← ZMod.natCast_mod, hr01]
      simp
    apply lucas_primality P (a : ZMod P) hfull
    intro p hp hpP
    rw [show P - 1 = X ^ 4 by omega] at hpP ⊢
    have hpX : p ∣ X := hp.dvd_of_dvd_pow hpP
    intro eq
    have step {q x : ℕ} (hc : checkFactor X a P q = true) (hx : p ∣ x) :
        p ∣ strip24 q 24 x := by
      rcases strip24_prime_dvd q 24 x hp hx with ⟨hq,hd⟩ | h
      · obtain ⟨hqp,hne⟩ := zmod_pow_ne_one_of_checkFactor hP2 hc hq
        have pq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hd
        rw [pq] at eq
        exact (hne eq).elim
      · exact h
    have last := step hcf5 (step hcf4 (step hcf3 (step hcf2 (step hcf1 (step hcf0 hpX)))))
    rw [hrem] at last
    exact hp.not_dvd_one last

-- Part 3: Check witnesses for 11001 ≤ n ≤ 22000

def checkWitEntry (n : ℕ) : Bool :=
  if n < 11001 || n > 22000 then true
  else
    let p := witP n
    let xi := witIdx n
    decide (2 ≤ p) && decide (p < n) && decide (lpfTab p = 0) &&
    decide (xi < 643) && decide (phiTab p * phiTab (n - p) = xVal xi)

set_option maxHeartbeats 5000000 in
lemma wit_all_ok : checkTree checkWitEntry 15 0 = true := by
  iterate 6 (all_goals apply checkTree_merge)
  all_goals decide +kernel


end Interval233549

open Interval233549 Finset in
theorem OMA.solution : OMA.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn2 hnN _
  have h := checkTree_sound checkWitEntry 15 0 wit_all_ok n (Nat.zero_le _) (by omega)
  unfold checkWitEntry at h
  have hnotout : (decide (n < 11001) || decide (n > 22000)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hnotout, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp2, hpn⟩, hplpf⟩, hxi⟩, hprod⟩ := h
  set p := witP n
  set xi := witIdx n
  unfold OeisA233549.a
  refine card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpn, lpf_zero_prime p hp2 (by omega) hplpf, ?_⟩⟩
  change Nat.Prime ((p.totient * (n-p).totient)^4+1)
  rw [phiTab_eq p (by omega) (by omega), phiTab_eq (n-p) (by omega) (by omega), hprod]
  exact xVal_prime xi hxi
