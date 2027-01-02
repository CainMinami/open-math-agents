import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex
-- Source: @TheLittleOne1234's cycle argument and factor selection in #403865, split in #413871.

-- Source: Cycle setup adapted from my #427945, with a new obstruction for 255.
-- The fixed integer factors are from https://furano.uijin.com/math/pdf/20250718.pdf
-- (p. 5). The kernel checks both their product and their primality.

/-
Rotate the three exceptional multipliers to A, B, b unit steps, C, c
unit steps, with 3 dividing A. For 273, a long final run forces B ≡ 9
modulo 13, which is impossible. For 255, let T = B*C. If b ≥ 17 both
runs force endpoints at -1 modulo 40755, giving C ≡ 1. Otherwise only
seven nontrivial values of C remain, and the exact telescoped expression
for the endpoint plus one is checked modulo 1181895.
-/

namespace OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H3

theorem consecutive (s t a : ℕ) (ha : 3 ∣ 2*s+1)
    (h : 2*t+1 = s*a) (ht : ¬ 3 ∣ t) : a ≠ 1 := by
  intro e
  rw [e, mul_one] at h
  omega

theorem telescope (p : ℕ → ℕ) (d n : ℕ) (start : 2*p 1+1 = p 0*d)
    (step : ∀ j, j < n → 2*p (j+2)+1 = p (j+1)) :
    2^(n+1)*(p (n+1)+1) = p 0*d+1 := by
  induction n with
  | zero => norm_num; omega
  | succ n ih =>
    have h : 2*(p (n+2)+1) = p (n+1)+1 := by
      have := step n (by omega)
      omega
    rw [pow_succ, mul_assoc, h]
    exact ih (fun j hj => step j (by omega))

private def test (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime else p.gcd (Nat.factorial 100) == 1

private lemma test_iff {p : ℕ} (hp : p < 10000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 100 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

-- Square modulo p while the exponent is large. The fuel only affects efficiency.
private def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % p
  | f+1, a, e =>
    if e = 0 then 1
    else power p f (a*a % p) (e/2) * a^(e%2) % p

private lemma reduce (p a : ℕ) : ((a % p : ℕ) : ZMod p) = a :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

private lemma power_cast (p f a e : ℕ) :
    (power p f a e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing a e with
  | zero => rw [power, reduce, Nat.cast_pow]
  | succ f ih =>
    rw [power]
    split
    next he => rw [he, pow_zero, Nat.cast_one]
    next =>
      rw [reduce, Nat.cast_mul, ih, reduce, Nat.cast_mul, Nat.cast_pow,
        ← sq, ← pow_mul, ← pow_add, show 2*(e/2)+e%2 = e by omega]

private def one (p a e : ℕ) : Bool := power p 150 a e % p == 1 % p

private lemma one_iff (p a e : ℕ) : one p a e = true ↔ (a : ZMod p)^e = 1 := by
  unfold one
  rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', power_cast, Nat.cast_one]

private def valid (ps : List ℕ) : Prop := ∀ p ∈ ps, Nat.Prime p

private def known (ps : List ℕ) (p : ℕ) : Bool :=
  if p < 10000 then test p else ps.contains p

private lemma known_sound {ps p} (h : valid ps) (ok : known ps p = true) : Nat.Prime p := by
  unfold known at ok
  split at ok
  next hp => exact (test_iff hp).mp ok
  next => exact h p (by simpa using ok)

private lemma factor {q : ℕ} (hq : q.Prime) {fs : List ℕ} (h : valid fs)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (h f (by simp))).mp h1))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2))

-- The factors are listed with multiplicity. They have all been certified earlier.
private def check (p a : ℕ) (fs ps : List ℕ) : Bool :=
  fs.prod == p-1 && one p a (p-1) &&
    fs.all (fun q => known ps q && !one p a ((p-1)/q))

private theorem certify (p a : ℕ) (fs : List ℕ) {ps : List ℕ} (h : valid ps)
    (ok : check p a fs ps = true) : valid (p :: ps) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨hf, ha⟩, hs⟩ := ok
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · apply lucas_primality x (a : ZMod x) ((one_iff ..).mp ha)
    intro q hq hd
    rw [← hf] at hd
    have hv : valid fs := fun t ht => known_sound h (hs t ht).1
    exact mt (one_iff ..).mpr (by simp [(hs q (factor hq hv hd)).2])
  · exact h x hx

private def primes : List ℕ := [3, 11, 307, 331, 2857, 6529, 12241, 43691, 418562986357561, 26831423036065352611, 51366149455494753931]
private def longPart : List ℕ := [12241, 418562986357561, 51366149455494753931]
private theorem valid_lists : valid primes ∧ valid longPart := by
  have h0 : valid [] := by simp [valid]
  have h1 := certify 12241 7 [2, 2, 2, 2, 3, 3, 5, 17] h0 (by decide +kernel)
  have h2 := certify 43691 6 [2, 5, 17, 257] h1 (by decide +kernel)
  have h3 := certify 11131 2 [2, 3, 5, 7, 53] h2 (by decide +kernel)
  have h4 := certify 418562986357561 7 [2, 2, 2, 3, 5, 11, 11, 11, 11, 17, 1259, 11131] h3 (by decide +kernel)
  have h5 := certify 114281 6 [2, 2, 2, 5, 2857] h4 (by decide +kernel)
  have h6 := certify 10285291 2 [2, 3, 3, 5, 114281] h5 (by decide +kernel)
  have h7 := certify 204710635813423 3 [2, 3, 521, 6367, 10285291] h6 (by decide +kernel)
  have h8 := certify 26831423036065352611 3 [2, 3, 5, 17, 257, 204710635813423] h7 (by decide +kernel)
  have h9 := certify 19709 2 [2, 2, 13, 379] h8 (by decide +kernel)
  have h10 := certify 39419 2 [2, 19709] h9 (by decide +kernel)
  have h11 := certify 78839 13 [2, 39419] h10 (by decide +kernel)
  have h12 := certify 32009 3 [2, 2, 2, 4001] h11 (by decide +kernel)
  have h13 := certify 222967 3 [2, 3, 3, 3, 4129] h12 (by decide +kernel)
  have h14 := certify 51366149455494753931 3 [2, 3, 5, 17, 179, 78839, 32009, 222967] h13 (by decide +kernel)
  have valid' (xs : List ℕ) (ok : xs.all (known [51366149455494753931, 222967, 32009, 78839, 39419, 19709, 26831423036065352611, 204710635813423, 10285291, 114281, 418562986357561, 11131, 43691, 12241]) = true) : valid xs :=
    fun p hp => known_sound h14 ((List.all_eq_true.mp ok) p hp)
  exact ⟨valid' _ (by decide +kernel), valid' _ (by decide +kernel)⟩


-- Check a predicate on all divisors without building the intermediate lists.
private def every (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], t => P t
  | q :: qs, t => every P qs t && every P qs (q*t)

private lemma every_sound {P : ℕ → Bool} {L : List ℕ} (hl : valid L) {t : ℕ}
    (checkAll : every P L t = true) (d : ℕ) (hd : d ∣ L.prod) : P (d*t) = true := by
  induction L generalizing t d with
  | nil =>
    rw [List.prod_nil] at hd
    rw [Nat.eq_one_of_dvd_one hd, one_mul]
    exact checkAll
  | cons q qs ih =>
    simp only [every, Bool.and_eq_true] at checkAll
    have hv : valid qs := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    by_cases h : q ∣ d
    · obtain ⟨d,rfl⟩ := h
      rw [mul_comm q d, mul_assoc]
      exact ih hv checkAll.2 d (Nat.dvd_of_mul_dvd_mul_left (hl q (by simp)).pos hd)
    · exact ih hv checkAll.1 d (((hl q (by simp)).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

private lemma allDiv {P : ℕ → Bool} {L : List ℕ} (hl : valid L)
    (checkAll : every P L 1 = true) {d : ℕ} (hd : d ∣ L.prod) : P d = true := by
  simpa only [mul_one] using every_sound hl checkAll d hd

private def noLong (d : ℕ) : Bool := d == 1 || d % 40755 != 1

private def noShort (t : ℕ) : Bool :=
  t % 15 != 8 || every (fun c => c == 1 || (List.range 17).all fun b =>
    (2^255 + 1 + t + 2^(b+2)*c) % 1181895 != (2*c + 2^(b+2)) % 1181895) longPart 1

private lemma long_test : every noLong primes 1 = true := by decide +kernel

private lemma short_test : every noShort primes 1 = true := by decide +kernel


private lemma avoid_run (p : ℕ → ℕ) (d n : ℕ)
    (start : 2*p 1+1 = p 0*d) (hp : Nat.Coprime d (p (n+1)))
    (step : ∀ j, j < n → 2*p (j+2)+1 = p (j+1)) :
    Nat.Coprime d (2^(n+1)-1) := by
  have ht := telescope p d n start step
  have hid : p 0*d = (2^(n+1)-1)*(p (n+1)+1)+p (n+1) := by
    have h1 : 1 ≤ (2:ℕ)^(n+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have h2 := Nat.mul_le_mul_right (p (n+1)+1) h1
    rw [one_mul] at h2
    rw [Nat.sub_mul, one_mul, ht]
    rw [ht] at h2
    omega
  let g := Nat.gcd d (2^(n+1)-1)
  have ha : g ∣ p 0*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  rw [hid] at ha
  have hb : g ∣ (2^(n+1)-1)*(p (n+1)+1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have div : g ∣ Nat.gcd d (p (n+1)) := Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((Nat.dvd_add_right hb).mp ha)
  rw [hp.gcd_eq_one] at div
  exact Nat.eq_one_of_dvd_one div

private def full (q : ℕ) : Prop :=
  ∀ x : ZMod q, (∀ j : Fin (q-1), 2^j.val*(x+1) ≠ 1) → x = -1

private lemma chain (q : ℕ) (p : ℕ → ℕ) (n : ℕ)
    (step : ∀ i, i < n → 2*p (i+1)+1 = p i) :
    ∀ j, j ≤ n → (2 : ZMod q)^j * (p n+1) = p (n-j)+1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have he := step (n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega] at he
    rw [pow_succ', mul_assoc, ih (by omega)]
    have hu : 2 * (p (n-j) + 1) = p (n-(j+1))+1 := by omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ZMod q)) hu

private lemma ends {q : ℕ} (key : full q)
    (p : ℕ → ℕ) (n : ℕ) (hn : q ≤ n+2)
    (step : ∀ i, i < n → 2*p (i+1)+1 = p i) (hp : ∀ i, ¬q ∣ p i) :
    q ∣ p n + 1 ∧ q ∣ p 0 + 1 := by
  have h := chain q p n step
  have e : (p n : ZMod q) = -1 := by
    apply key
    intro j he
    rw [h _ (by omega)] at he
    exact hp _ ((ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel (he.trans (zero_add _).symm)))
  specialize h n le_rfl
  rw [e, neg_add_cancel, mul_zero, Nat.sub_self] at h
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, e, neg_add_cancel, h.symm, and_self]

private lemma force_many (p : ℕ → ℕ) (n : ℕ) (hn : 17 ≤ n)
    (step : ∀ i, i < n → 2*p (i+1)+1 = p i)
    (hp : ∀ i q : ℕ, q.Prime → q ≤ 29 → ¬q ∣ p i) :
    40755 ∣ p n + 1 ∧ 40755 ∣ p 0 + 1 := by
  obtain ⟨e3,f3⟩ := ends (q := 3) (by unfold full; decide) p n (by omega) step
    (fun i => hp i 3 (by norm_num) (by decide))
  obtain ⟨e5,f5⟩ := ends (q := 5) (by unfold full; decide) p n (by omega) step
    (fun i => hp i 5 (by norm_num) (by decide))
  obtain ⟨e11,f11⟩ := ends (q := 11) (by unfold full; decide) p n (by omega) step
    (fun i => hp i 11 (by norm_num) (by decide))
  obtain ⟨e13,f13⟩ := ends (q := 13) (by unfold full; decide) p n (by omega) step
    (fun i => hp i 13 (by norm_num) (by decide))
  obtain ⟨e19,f19⟩ := ends (q := 19) (by unfold full; decide) p n (by omega) step
    (fun i => hp i 19 (by norm_num) (by decide))
  have combine (x : ℕ) (a : 3 ∣ x) (b : 5 ∣ x) (c : 11 ∣ x) (d : 13 ∣ x) (e : 19 ∣ x) :
      40755 ∣ x := by
    have h1 : 15 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) a b
    have h2 : 165 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 15 11) h1 c
    have h3 : 2145 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 165 13) h2 d
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2145 19) h3 e
  exact ⟨combine _ e3 e5 e11 e13 e19, combine _ f3 f5 f11 f13 f19⟩

private lemma table (T C b : ℕ) (hT : T ∣ primes.prod)
    (hC : C ∣ longPart.prod) (hc : C ≠ 1) (hb : b < 17)
    (he : (2^255 + 1 + T + 2^(b+2)*C) % 1181895 = (2*C + 2^(b+2)) % 1181895) : False := by
  have cm : C % 15 = 1 := by
    have v := allDiv (P := fun c => c%15 == 1) valid_lists.2 (by decide +kernel) hC
    exact beq_iff_eq.mp v
  have ht : T % 15 = 8 := by
    have e := congrArg (fun x : ℕ => x % 15) he
    simp only [Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 1181895)] at e
    rw [Nat.add_mod, Nat.mul_mod, cm, mul_one, Nat.mod_mod, Nat.add_mod _ (2^(b+2)),
        Nat.mul_mod 2, cm, mul_one, Nat.mod_mod] at e
    rw [Nat.add_mod (2^255+1), show ((2:ℕ)^255+1)%15 = 9 by decide +kernel] at e
    omega
  have v := allDiv valid_lists.1 short_test hT
  simp only [noShort, ht, bne_self_eq_false, Bool.false_or] at v
  have w := allDiv valid_lists.2 v hC
  simp only [Bool.or_eq_true, beq_iff_eq, hc, false_or, List.all_eq_true] at w
  exact (bne_iff_ne.mp (w b (List.mem_range.mpr hb))) he

private lemma key29 : full 29 := by unfold full; decide

private lemma cycle_identity (A B C x y z b c : ℕ)
    (hp : A*B*C = 2^255+1) (ht : b+c=252)
    (hA : 2*x+1=z*A) (hB : 2^(b+1)*(y+1)=x*B+1)
    (hC : 2^(c+1)*(z+1)=y*C+1) :
    2^255 + 1 + B*C + 2^(b+2)*C = z+1 + (2*C + 2^(b+2)) := by
  have hh : 2^(b+2)*(2^(c+1)*(z+1)) = 2^255*(z+1) := by
    rw [← mul_assoc, ← pow_add, show b+2+(c+1)=255 by omega]
  rw [hC] at hh
  have hb' := congrArg (fun w => 2*w*C) hB
  have ha' := congrArg (fun w => w*B*C) hA
  have hp' := congrArg (fun w => z*w) hp
  rw [pow_succ _ (b+1)] at hh ⊢
  nlinarith only [hh, hb', ha', hp']

private lemma long_restrict (p : ℕ → ℕ) (C c : ℕ)
    (hd : C ∣ 2^255+1) (hc : 236 ≤ c) (hp : ∀ i, Nat.Coprime C (p i))
    (start : 2*p 1+1 = p 0*C) (step : ∀ j, j < c → 2*p (j+2)+1 = p (j+1)) :
    C ∣ longPart.prod := by
  have ok (n : ℕ) (hn : n ≤ c) : Nat.Coprime C (2^(n+1)-1) :=
    avoid_run p C n start (hp _) (fun j hj => step j (by omega))
  have co := ((ok 169 (by omega)).mul_right (ok 101 (by omega))).mul_right (ok 29 (by omega))
  apply co.dvd_of_dvd_mul_left
  exact hd.trans (by decide +kernel)

/-- At least one run is long. A second long run would force C ≡ 1 mod 40755.
Otherwise the much longer run leaves only eight possible values for C. -/
private lemma cycle255 (p : ℕ → ℕ) (A B C b c : ℕ)
    (hp : ∀ i, Nat.Coprime (2^255+1) (p i))
    (hn : ∀ i q : ℕ, q.Prime → q ≤ 29 → ¬q ∣ p i) (hne : C ≠ 1)
    (prod : A*B*C = 2^255+1) (hA : 3 ∣ A)
    (prev : 2*p 0+1 = p (b+2+c)*A) (start : 2*p 1+1 = p 0*B)
    (sB : ∀ j, j < b → 2*p (j+2)+1 = p (j+1))
    (mid : 2*p (b+2)+1 = p (b+1)*C)
    (sC : ∀ j, j < c → 2*p (b+1+(j+2))+1 = p (b+1+(j+1)))
    (total : b+c = 252) (hc : 84 ≤ c) : False := by
  have hT : B*C ∣ primes.prod := by
    obtain ⟨t,ht⟩ := hA
    rw [show (2:ℕ)^255+1 = 3 * primes.prod by decide +kernel, ht, mul_assoc, mul_assoc] at prod
    exact ⟨t, by rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) prod, mul_comm]⟩
  have hC : C ∣ 2^255+1 := by rw [← prod]; exact dvd_mul_left _ _
  have hcstep : ∀ i, i < c → 2*p (b+2+(i+1))+1 = p (b+2+i) := by
    intro i hi
    rw [show b+2+(i+1)=b+1+(i+2) by omega, show b+2+i=b+1+(i+1) by omega]
    exact sC i hi
  obtain ⟨he,hs⟩ := force_many (fun i => p (b+2+i)) c (by omega) hcstep (fun i => hn _)
  rw [Nat.add_zero] at hs
  by_cases hb : 17 ≤ b
  · have hbstep : ∀ i, i < b → 2*p (i+1+1)+1 = p (i+1) := sB
    have hlast := (force_many (fun i => p (i+1)) b hb hbstep (fun i => hn _)).1
    have hm : C % 40755 = 1 := by
      have e : C + 2 * (p (b+2)+1) = (p (b+1)+1)*C + 1 := by nlinarith only [mid]
      have hr := congrArg (fun x : ℕ => x % 40755) e
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hs, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod,
          Nat.add_mod _ 1, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hlast, zero_mul] at hr
      exact hr
    have bad := allDiv valid_lists.1 long_test ((dvd_mul_left C B).trans hT)
    simp [noLong, hne, hm] at bad
  have test := long_restrict (fun i => p (b+1+i)) C c hC (by omega)
    (fun _ => (hp _).of_dvd_left hC) mid sC
  have e29 := (ends key29 (fun i => p (b+2+i)) c (by omega) hcstep
    (fun _ => hn _ 29 (by norm_num) (by decide))).1
  have hx : 1181895 ∣ p (b+2+c)+1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 40755 29) he e29
  have hc' := telescope (fun i => p (b+1+i)) C c mid sC
  rw [show b+1+(c+1)=b+2+c by omega] at hc'
  have hid := cycle_identity A B C (p 0) (p (b+1)) (p (b+2+c)) b c prod total prev
    (telescope p B b start sB) hc'
  apply table (B*C) C b hT test hne (by omega)
  rw [hid, Nat.add_mod, Nat.mod_eq_zero_of_dvd hx, zero_add, Nat.mod_mod]

/-- Remove the full q-part of twiceN when the order is prime to q. -/
theorem multiplier_mod {N : ℕ} (hN : 0 < N) {q e r : ℕ} (hq : q.Prime) (hs : r * q^e = N * 2)
    (d : ℕ) (hd : d ∣ 2^N+1)
    (avoid : ∀ l : ℕ, l.Prime → l ∣ d → ¬ l ∣ 2^r-1) : d % q = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    by_cases h1 : d = 1
    · rw [h1, Nat.mod_eq_of_lt hq.one_lt]
    obtain ⟨l,hl,hlD⟩ := Nat.exists_prime_and_dvd h1
    have hm : l % q = 1 := by
      by_contra bad
      have hl2 : l ≠ 2 := by
        intro e
        have ht := hlD.trans hd
        rw [e] at ht
        have hEven : 2 ∣ (2:ℕ)^N := dvd_pow_self 2 hN.ne'
        omega
      have : Fact l.Prime := ⟨hl⟩
      have hz : (2 : ZMod l) ≠ 0 := by
        intro hh
        have hh' := (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast hh)
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hh')
      have hsum : (2 : ZMod l) ^ N + 1 = 0 := by
        have hh := (ZMod.natCast_eq_zero_iff (2 ^ N + 1) l).mpr (hlD.trans hd)
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hh
        exact hh
      have hneg : (2 : ZMod l)^N = -1 := eq_neg_of_add_eq_zero_left hsum
      have htwiceN : orderOf (2 : ZMod l) ∣ r * q^e := by
        apply orderOf_dvd_of_pow_eq_one
        rw [hs, pow_mul, hneg]
        norm_num
      have hlord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
      have hcop : Nat.Coprime (l-1) q := by
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
        intro h
        apply bad
        rw [show l = l-1+1 by have := hl.two_le; omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd h,
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq.one_lt]
      have hdiv : orderOf (2 : ZMod l) ∣ r :=
        ((hcop.of_dvd_left hlord).pow_right e).dvd_of_dvd_mul_right htwiceN
      have hpow : (2 : ZMod l)^r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
      apply avoid l hl hlD
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide) _) : 1 ≤ (2:ℕ)^r), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hpow, sub_self]
    obtain ⟨b, eb⟩ := hlD
    have hb : b ∣ d := ⟨l, by rw [eb, mul_comm]⟩
    have hlt : b < d := by
      have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hpos
      have := hl.two_le
      nlinarith
    have hbmod := ih b hlt (hb.trans hd) (fun q hq hqb => avoid q hq (hqb.trans hb))
    rw [eb, Nat.mul_mod, hm, hbmod, one_mul, Nat.mod_eq_of_lt hq.one_lt]

/-- Inside the run a divisor of d cannot see a complete period:
the telescope would make it divide the prime at the endpoint as well. -/
theorem after_run {N : ℕ} (hN : 0 < N) {q e n : ℕ} (hq : q.Prime) (hs : (n+1) * q^e = N * 2)
    (p : ℕ → ℕ) (d : ℕ) (hd : d ∣ 2^N+1)
    (start : 2*p 1+1 = p 0*d) (hp : Nat.Coprime d (p (n+1)))
    (step : ∀ j, j < n → 2*p (j+2)+1 = p (j+1)) : d % q = 1 := by
  have ht := telescope p d n start step
  refine multiplier_mod hN hq hs d hd ?_
  intro l hl hld hper
  have hA := dvd_mul_of_dvd_right hld (p 0)
  have hB := dvd_mul_of_dvd_left hper (p (n+1)+1)
  have hid : p 0*d = (2^(n+1)-1)*(p (n+1)+1)+p (n+1) := by
    have h1 : 1 ≤ (2:ℕ)^(n+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have h2 := Nat.mul_le_mul_right (p (n+1)+1) h1
    rw [one_mul] at h2
    rw [Nat.sub_mul, one_mul, ht]
    rw [ht] at h2
    omega
  rw [hid] at hA
  have hg := Nat.dvd_gcd hld ((Nat.dvd_add_right hB).mp hA)
  rw [hp.gcd_eq_one] at hg
  exact hl.not_dvd_one hg

private lemma gap {N : ℕ} (hN : N = 255 ∨ N = 273) (p : ℕ → ℕ) (B C b c : ℕ)
    (hp : ∀ i, Nat.Coprime (2^N+1) (p i))
    (hB : B ∣ 2^N+1) (hC : C ∣ 2^N+1)
    (prior : 3 ∣ 2*p 0+1) (start : 2*p 1+1 = p 0*B)
    (sB : ∀ j, j < b → 2*p (j+2)+1 = p (j+1))
    (mid : 2*p (b+2)+1 = p (b+1)*C)
    (sC : ∀ j, j < c → 2*p (b+1+(j+2))+1 = p (b+1+(j+1)))
    (total : b+c = N-3) : 84 ≤ c ∧ ¬3 ∣ B := by
  have hn : 0 < N := by omega
  have hd3 : 3 ∣ 2^N+1 := by rcases hN with rfl|rfl <;> decide +kernel
  have avoid (i : ℕ) : ¬3 ∣ p i := by
    intro h
    have hh := Nat.dvd_gcd hd3 h
    rw [(hp i).gcd_eq_one] at hh
    exact Nat.prime_three.not_dvd_one hh
  let r := 2*N/3 - 1
  have hr : (r+1)*3^1 = N*2 := by dsimp [r]; omega
  have fail (q : ℕ → ℕ) (d : ℕ) (hd : d ∣ 2^N+1)
      (pr : 3 ∣ 2*q 0+1) (st : 2*q 1+1 = q 0*d)
      (hc : Nat.Coprime d (q (r+1))) (hq : ¬3 ∣ q 1)
      (step : ∀ j, j < r → 2*q (j+2)+1 = q (j+1)) : False := by
    have hm := after_run hn Nat.prime_three hr q d hd st hc step
    have hmul : (2*q 1+1) % 3 = 1 := by
      rw [st, Nat.mul_mod, hm, mul_one, Nat.mod_mod]
      omega
    clear * - hq hmul
    omega
  have hb : b < r := by
    by_contra bad
    exact fail p B hB prior start ((hp _).of_dvd_left hB) (avoid 1)
      (fun j hj => sB j (by omega))
  have hr' : r = 2*N/3-1 := rfl
  refine ⟨by omega, ?_⟩
  intro hh
  have hx : 3 ∣ 2*p 1+1 := by rw [start]; exact dvd_mul_of_dvd_right hh _
  by_cases hzero : b = 0
  · subst b
    exact fail (fun i => p (1+i)) C hC hx mid ((hp _).of_dvd_left hC) (avoid _)
      (fun j hj => sC j (by omega))
  · have he := sB 0 (by omega)
    norm_num at he
    have := avoid 2
    omega

theorem split_prime {q n d : ℕ} (hq : q.Prime) (hd : d ∣ q * n) :
    d ∣ n ∨ ∃ t, d = q * t ∧ t ∣ n := by
  by_cases h : q ∣ d
  · obtain ⟨t, rfl⟩ := h
    exact Or.inr ⟨t, rfl, (Nat.mul_dvd_mul_iff_left hq.pos).mp hd⟩
  · exact Or.inl ((hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

theorem bad_nine {d : ℕ} (hd : d ∣ 2^273+1) (h3 : ¬ 3 ∣ d) : d % 13 ≠ 9 := by
  let F : ℕ := (2^273+1)/(2^21+1)
  have hs : ∀ t, t ∣ F → t % 13 = 1 := by
    intro t ht
    apply multiplier_mod (N := 273) (r := 42) (e := 1) (by decide) (by norm_num : Nat.Prime 13) (by decide) t (ht.trans (by unfold F; decide +kernel))
    intro l hl hlt he
    have hx := Nat.dvd_gcd (hlt.trans ht) he
    rw [show Nat.gcd F (2^42-1) = 1 by unfold F; decide +kernel] at hx
    exact hl.not_dvd_one hx
  have h : d ∣ 43 * (5419 * F) := by
    rw [show (2:ℕ)^273+1 = 3^2 * (43 * (5419 * F)) by unfold F; decide +kernel] at hd
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 2).dvd_of_dvd_mul_left hd
  have hq : Nat.Prime 5419 := by norm_num
  rcases split_prime (by norm_num : Nat.Prime 43) h with h | ⟨s,rfl,hsf⟩
  · rcases split_prime hq h with hh | ⟨t,rfl,ht⟩
    · rw [hs _ hh]; decide
    · rw [Nat.mul_mod, hs t ht]; decide
  · rcases split_prime hq hsf with hh | ⟨t,rfl,ht⟩
    · rw [Nat.mul_mod, hs _ hh]; decide
    · rw [Nat.mul_mod, Nat.mul_mod 5419, hs t ht]; decide

theorem no_rotated_cycle {N : ℕ} (hN : N = 255 ∨ N = 273) (p : ℕ → ℕ) (A B C b c : ℕ)
    (hp : ∀ i, Nat.Coprime (2^N+1) (p i)) (hn : ∀ i q : ℕ, q.Prime → q ≤ 29 → ¬q ∣ p i) (hne : C ≠ 1)
    (prod : A*B*C = 2^N+1) (hA : 3 ∣ A)
    (prev : 2*p 0+1 = p (b+2+c)*A) (start : 2*p 1+1 = p 0*B)
    (sB : ∀ j, j < b → 2*p (j+2)+1 = p (j+1))
    (mid : 2*p (b+2)+1 = p (b+1)*C)
    (sC : ∀ j, j < c → 2*p (b+1+(j+2))+1 = p (b+1+(j+1)))
    (total : b+c = N-3) : False := by
  have hB : B ∣ 2^N+1 := by rw [← prod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hC : C ∣ 2^N+1 := by rw [← prod]; exact dvd_mul_left _ _
  have prior : 3 ∣ 2*p 0+1 := by rw [prev]; exact dvd_mul_of_dvd_right hA _
  obtain ⟨hc,h3⟩ := gap hN p B C b c hp hB hC prior start sB mid sC total
  rcases hN with rfl | rfl
  · exact cycle255 p A B C b c hp hn hne prod hA prev start sB mid sC total hc
  have hm := after_run (n := 41) (e := 1) (by decide : 0 < 273) (by norm_num : Nat.Prime 13) (by decide)
    (fun i => p (b+1+i)) C hC mid ((hp _).of_dvd_left hC)
    (fun j hj => sC j (by omega))
  have hstep : ∀ i, i < c → 2*p (b+2+(i+1))+1 = p (b+2+i) := by
    intro i hi
    rw [show b+2+(i+1)=b+1+(i+2) by omega, show b+2+i=b+1+(i+1) by omega]
    exact sC i hi
  obtain ⟨e,f⟩ := ends (q := 13) (by unfold full; decide)
    (fun i => p (b+2+i)) c (by omega) hstep (fun i => hn _ 13 (by norm_num) (by decide))
  have hEnd : (p (b+2+c) : ZMod 13) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ 13).mpr e
  have hFirst : (p (b+2) : ZMod 13) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ 13).mpr f
  have cm : (C : ZMod 13) = 1 := by
    rw [← ZMod.natCast_mod C 13, hm, Nat.cast_one]
  have dp : (A : ZMod 13)*B*C = 6 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, prod, ← ZMod.natCast_mod _ 13,
      show ((2:ℕ)^273+1)%13=6 by decide +kernel]
    norm_num
  rw [cm, mul_one] at dp
  have m1 := congrArg (fun x : ℕ => (x : ZMod 13)) mid
  have m2 := congrArg (fun x : ℕ => (x : ZMod 13)) start
  have m3 := congrArg (fun x : ℕ => (x : ZMod 13)) prev
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    hFirst, hEnd, cm, mul_one] at m1 m2 m3
  have hlast : (p (b+1) : ZMod 13) = -1 := by linear_combination -m1
  have hback : ∀ j, j ≤ b → (p (b+1-j) : ZMod 13) = -1 := by
    intro j
    induction j with
    | zero => exact fun _ => hlast
    | succ j ih =>
      intro hj
      have ht := congrArg (fun x : ℕ => (x : ZMod 13)) (sB (b-1-j) (by omega))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show b-1-j+2 = b+1-j by omega, show b-1-j+1 = b+1-(j+1) by omega,
        ih (by omega)] at ht
      linear_combination -ht
  have hfirst := hback b le_rfl
  rw [show b+1-b=1 by omega] at hfirst
  rw [hfirst] at m2
  have hh : (B : ZMod 13) = 2-6 := by
    linear_combination (B : ZMod 13) * m3 + 2 * m2 - dp
  rw [show (2:ZMod 13)-6=9 by decide] at hh
  apply bad_nine hB h3
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast] at hval
  exact hval

open Finset Function
open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1

/-- Number the orbit starting just after an edge whose multiplier contains 3. -/
theorem three_steps {N : ℕ} (hN : N = 255 ∨ N = 273) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hcard : Fintype.card ι = N)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (d : ι → ℕ) (he : ∀ i, 2 * p (f i) + 1 = p i * d i)
    (hK : (univ.filter fun i => d i ≠ 1).card = 3) : False := by
  have hdvd : ∀ i, p i ∣ 2 * p (f i) + 1 := fun i => ⟨d i, he i⟩
  obtain ⟨hbij, hperiod⟩ := orbit_length p hp hinj f hdvd hprod
  have hlarge (i : ι) : 2 ^ (N - 1) < p i := by
    rw [← hcard]
    exact large_prime p hp (by omega) hprod i
  have hcop (i : ι) : Nat.Coprime (2 ^ N + 1) (p i) :=
    ((hp i).coprime_iff_not_dvd.mpr
      (large_not_dvd (by rcases hN with rfl|rfl <;> decide : Odd N) (by omega) (hp i) (hlarge i))).symm
  have havoid (i : ι) (q : ℕ) (hq : q.Prime) (hl : q ≤ 29) : ¬q ∣ p i := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hd
    have hx := hlarge i
    have hy : 29 ≤ (2:ℕ)^(N-1) := by rcases hN with rfl|rfl <;> decide +kernel
    omega
  have hprod_d : (∏ i, d i) = 2 ^ N + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, d i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (he i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ N + 1) := by rw [hprod, hcard, mul_comm]
  obtain ⟨x, _, hx⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff d).mp
    (show 3 ∣ ∏ i, d i by rw [hprod_d]; rcases hN with rfl|rfl <;> decide +kernel)
  let y := f x
  have hxy : x ≠ y := by
    intro h
    have hfix : IsFixedPt f x := h.symm
    have hm := hperiod x
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at hm
    omega
  let S := univ.filter fun i => d i ≠ 1
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, fun h => by rw [h] at hx; omega⟩
  have hyS : y ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, consecutive (p y) (p (f y)) (d y) ?_ (he y)
      (havoid _ 3 Nat.prime_three (by decide))⟩
    change 3 ∣ 2 * p (f x) + 1
    rw [he]
    exact dvd_mul_of_dvd_right hx _
  have hy' := mem_erase.mpr ⟨Ne.symm hxy, hyS⟩
  have hsingle : ((S.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hxS]
    exact congrArg (fun n : ℕ => n - 1 - 1) hK
  obtain ⟨z,hz⟩ := card_eq_one.mp hsingle
  have hzmem : z ∈ (S.erase x).erase y := hz.symm ▸ mem_singleton_self z
  obtain ⟨hzy, hzxS⟩ := mem_erase.mp hzmem
  have hzx := (mem_erase.mp hzxS).1
  have hABC : d x * d y * d z = 2^N+1 := by
    have hfull : ∏ i ∈ S, d i = ∏ i, d i := by
      apply prod_subset (subset_univ _)
      intro i hi h
      by_contra hn
      exact h (mem_filter.mpr ⟨hi, hn⟩)
    rw [← hprod_d, ← hfull, ← mul_prod_erase S d hxS,
      ← mul_prod_erase (S.erase x) d hy', hz, prod_singleton, mul_assoc]
  let g := fun j : ℕ => f^[j] y
  have loop : g (N-1) = x := by
    change f^[(N-1)] (f x) = x
    rw [← iterate_succ_apply, show Nat.succ (N-1) = minimalPeriod f x by rw [hperiod, hcard]; omega,
      iterate_minimalPeriod]
  have ginj (i j : ℕ) (hi : i < N) (hj : j < N) (e : g i = g j) : i = j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i < minimalPeriod f y by rwa [hperiod, hcard])
      (show j < minimalPeriod f y by rwa [hperiod, hcard])).mp e
  have hall : (range N).image g = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, hcard]
    exact fun i hi j hj => ginj i j (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨k,hk,hkz⟩ := mem_image.mp (show z ∈ (range N).image g by rw [hall]; simp)
  have hk0 : k ≠ 0 := by rintro rfl; exact hzy hkz.symm
  have hk6 : k ≠ (N-1) := by rintro rfl; exact hzx (hkz.symm.trans loop)
  have hklt := mem_range.mp hk
  let a := fun i => p (g i)
  have edge (i : ℕ) : 2 * a (i+1) + 1 = a i * d (g i) := by
    simp only [a, g, iterate_succ_apply']
    exact he _
  have ordStep (j : ℕ) (h0 : 0 < j) (h6 : j < (N-1)) (hne : j ≠ k) :
      2 * a (j+1) + 1 = a j := by
    have hunit : d (g j) = 1 := by
      by_contra h
      have hnotx : g j ≠ x := fun h =>
        (by omega : j ≠ (N-1)) (ginj j (N-1) (by omega) (by omega) (h.trans loop.symm))
      have hnoty : g j ≠ y := fun h =>
        h0.ne' (ginj j 0 (by omega) (by omega) h)
      have hm : g j ∈ (S.erase x).erase y := mem_erase.mpr
        ⟨hnoty, mem_erase.mpr ⟨hnotx, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
      rw [hz, mem_singleton] at hm
      exact hne (ginj _ _ (by omega) hklt (hm.trans hkz.symm))
    rw [edge, hunit, mul_one]
  refine no_rotated_cycle hN a (d x) (d y) (d z) (k-1) ((N-2)-k)
    (fun i => hcop (g i)) (fun i => havoid (g i))
    (mem_filter.mp (mem_erase.mp hzxS).2).2
    hABC hx ?_ (edge 0) ?_ ?_ ?_ (by omega)
  · rw [show k-1+2+((N-2)-k) = (N-1) by omega, show a (N-1) = p x by unfold a; rw [loop]]
    exact he x
  · intro j hj
    exact ordStep (j+1) (by omega) (by omega) (by omega)
  · rw [show k-1+2=k+1 by omega, show k-1+1=k by omega, edge, hkz]
  · intro j hj
    exact ordStep (k-1+1+(j+1)) (by omega) (by omega) (by omega)

theorem fixed_set {N : ℕ} (hN : N = 255 ∨ N = 273) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hcard : P.card = N)
    (hK : (P.filter (fun p => ∀ q ∈ P, p ≠ 2 * q + 1)).card = 3)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) : False := by
  classical
  have hc : Fintype.card P = P.card := by simp
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < P.card by omega)
  have : Nonempty P := ⟨⟨a0, ha0⟩⟩
  let p : P → ℕ := fun i => i.1
  have hpP : ∀ i : P, (p i).Prime := fun i => hp i.1 i.2
  have hinj : Injective p := Subtype.val_injective
  have hprod : (∏ i : P, (2 * p i + 1)) = (2 ^ Fintype.card P + 1) * ∏ i : P, p i := by
    have h1 : (∏ i : P, (2 * p i + 1)) = ∏ q ∈ P, (2 * q + 1) :=
      Finset.prod_coe_sort P (fun q => 2 * q + 1)
    have h2 : (∏ i : P, p i) = ∏ q ∈ P, q := Finset.prod_coe_sort P (fun q => q)
    rw [h1, h2, hc]; exact he
  have hex : ∀ i : P, ∃ j : P, p i ∣ 2 * p j + 1 ∧
      ((∃ k : P, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    intro i
    by_cases h : ∃ k : P, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hd : p i ∣ ∏ j : P, p j := dvd_prod_of_mem p (mem_univ i)
      have hL : p i ∣ ∏ j : P, (2 * p j + 1) := by
        rw [hprod]; exact dvd_mul_of_dvd_right hd _
      obtain ⟨j, _, hj⟩ := ((hpP i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose f hf hf2 using hex
  choose d hd using hf

  have hmem (i : P) : d i ≠ 1 ↔ ∀ q ∈ P, p i ≠ 2 * q + 1 := by
    constructor
    · intro h q hq e
      have e' := hf2 i ⟨⟨q,hq⟩, e⟩
      have hh := hd i
      rw [← e'] at hh
      exact h (Nat.eq_of_mul_eq_mul_left (hpP i).pos (hh.symm.trans (mul_one _).symm))
    · intro h e
      have hh := hd i
      rw [e, mul_one] at hh
      exact h (p (f i)) (f i).2 hh.symm
  have him : (univ.filter fun i => d i ≠ 1).image p =
      P.filter (fun t => ∀ q ∈ P, t ≠ 2 * q + 1) := by
    ext t
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨i.2, (hmem i).mp (mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨ht,hq⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨t,ht⟩, mem_filter.mpr
        ⟨mem_univ _, (hmem ⟨t,ht⟩).mpr hq⟩, rfl⟩
  apply three_steps hN p hpP hinj (hc.trans hcard) hprod f d hd
  rw [← card_image_of_injective _ hinj, him, hK]

end OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hs hc hk ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  exact OMA.P_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1_H3.fixed_set hc _ (fun _ h => Nat.prime_of_mem_primeFactors h) rfl hk
    (OMA.R_OeisA245211_conjecture_R2.squarefree_fixed_point_product hs ha)
