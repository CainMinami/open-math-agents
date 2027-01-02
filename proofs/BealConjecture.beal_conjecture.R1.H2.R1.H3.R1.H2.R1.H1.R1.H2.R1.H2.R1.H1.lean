import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Step `BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`:
no `A^4 + B^p = C^p` with `600 < A ≤ 1200`, `p` prime `> 2`, `gcd A B = 1`, `A, B` coprime to `C`
and the given parity/congruence conditions.

Idea: with `d = C - B > 0` we have `d ∣ A^4` and `A^4 = d * Q`, `Q = (C^p-B^p)/d`.
For every prime `l ∣ d`, `l ∣ Q` forces `l = p` (as `Q ≡ p*B^(p-1) [MOD d]` and `gcd(A,B)=1`),
whence `d = p^a * u^4` with `u ∣ A` (factorisation, removing the `p`-part of `d` and `Q`).
Also `d^p ≤ A^4` gives `p ≤ 41` and `d ≤ DmaxOf p`; `C^{p-1} ≤ A^4` gives `2^(p-1) ≤ 1200^4`.
For all `A ∈ [601,1200]`, all primes `p ≤ 41`, all candidate `d = p^a u^4`, a single kernel check
(`decide +kernel`, `all_ok`) prunes the candidates by congruences mod 5,7,11,13,17,19 (rpow) and
brackets `A^4` between consecutive values of `B ↦ (B+d)^p - B^p` (binary search `bs`, 22 steps)
(only a genuine solution `A^4 = g B` with `B ≥ 1` and `gcd A B = 1` could escape; none does).
The strict monotonicity of `B ↦ (B+d)^p - B^p` then gives the contradiction.

Adapted from the proof of
`BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1` (case A ≤ 75).
-/

namespace Aux


lemma geom_sub (B C p : Nat) (h : B ≤ C) :
    (∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i)) * (C - B) = C ^ p - B ^ p :=
  geom_sum₂_mul_of_ge h p

lemma sum_modEq (B C p : Nat) (hBC : B ≤ C) :
    (∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i)) ≡ p * B ^ (p - 1) [MOD (C - B)] := by
  have hCB : C ≡ B [MOD (C - B)] := by
    have h1 : B ≡ C [MOD (C - B)] := (Nat.modEq_iff_dvd' hBC).mpr dvd_rfl
    exact h1.symm
  have hterm : ∀ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i) ≡ B ^ (p - 1) [MOD (C - B)] := by
    intro i hi
    have hi' : i ≤ p - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have h1 : C ^ i ≡ B ^ i [MOD (C - B)] := hCB.pow i
    have h2 : C ^ i * B ^ (p - 1 - i) ≡ B ^ i * B ^ (p - 1 - i) [MOD (C - B)] :=
      h1.mul (Nat.ModEq.refl _)
    have h3 : B ^ i * B ^ (p - 1 - i) = B ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rwa [h3] at h2
  have hsum := Nat.ModEq.sum hterm
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

lemma key_prime_gcd {A B C p d Q : Nat} (hp : p.Prime) (hBC : B ≤ C) (hd : d = C - B)
    (hA4 : A ^ 4 = d * Q) (hQ : Q = ∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i))
    (hgcdAB : Nat.gcd A B = 1)
    {l : Nat} (hl : l.Prime) (hld : l ∣ d) (hlQ : l ∣ Q) : l = p := by
  have hmod : Q ≡ p * B ^ (p - 1) [MOD d] := by rw [hQ, hd]; exact sum_modEq B C p hBC
  have hmodl : Q ≡ p * B ^ (p - 1) [MOD l] := hmod.of_dvd hld
  have hQ0 : Q ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr hlQ
  have hpB : p * B ^ (p - 1) ≡ 0 [MOD l] := hmodl.symm.trans hQ0
  have hdiv : l ∣ p * B ^ (p - 1) := Nat.modEq_zero_iff_dvd.mp hpB
  by_contra hne
  have hlB : l ∣ B := by
    rcases hl.dvd_mul.mp hdiv with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl hp).mp h) hne
    · exact hl.dvd_of_dvd_pow h
  have hlAv : l ∣ A ^ 4 := by
    rw [hA4]; exact dvd_mul_of_dvd_left hld Q
  have hlA : l ∣ A := hl.dvd_of_dvd_pow hlAv
  have hg : l ∣ Nat.gcd A B := Nat.dvd_gcd hlA hlB
  rw [hgcdAB] at hg
  exact hl.not_dvd_one hg

lemma struct_d {A B C p d Q : Nat}
    (hp : p.Prime) (hBC : B ≤ C)
    (hd : d = C - B) (hdpos : B < C)
    (hAne : A ≠ 0)
    (hA4 : A ^ 4 = d * Q)
    (hQ : Q = ∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i))
    (hgcdAB : Nat.gcd A B = 1) :
    ∃ a u : Nat, u ∣ A ∧ d = p ^ a * u ^ 4 := by
  have hdne : d ≠ 0 := by omega
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hA4
    exact pow_ne_zero 4 hAne hA4
  have hA4ne : A ^ 4 ≠ 0 := pow_ne_zero 4 hAne
  set a := Nat.factorization d p with ha
  set b := Nat.factorization Q p with hb
  set d1 := ordCompl[p] d with hd1
  set Q1 := ordCompl[p] Q with hQ1
  have hpd : d = p ^ a * d1 := (Nat.ordProj_mul_ordCompl_eq_self d p).symm
  have hpQ : Q = p ^ b * Q1 := (Nat.ordProj_mul_ordCompl_eq_self Q p).symm
  have hp_d1 : ¬ p ∣ d1 := Nat.not_dvd_ordCompl hp hdne
  have hp_Q1 : ¬ p ∣ Q1 := Nat.not_dvd_ordCompl hp hQne
  have hd1ne : d1 ≠ 0 := (Nat.ordCompl_pos p hdne).ne'
  have hQ1ne : Q1 ≠ 0 := (Nat.ordCompl_pos p hQne).ne'
  have hgcd1 : Nat.gcd d1 Q1 = 1 := by
    by_contra hne1
    have hnc : ¬ Nat.Coprime d1 Q1 := by rwa [Nat.coprime_iff_gcd_eq_one]
    obtain ⟨l, hl, hld1, hlQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hld : l ∣ d := by rw [hpd]; exact dvd_mul_of_dvd_right hld1 _
    have hlQ : l ∣ Q := by rw [hpQ]; exact dvd_mul_of_dvd_right hlQ1 _
    have heq := key_prime_gcd hp hBC hd hA4 hQ hgcdAB hl hld hlQ
    rw [heq] at hld1
    exact hp_d1 hld1
  have hA4' : A ^ 4 = p ^ (a + b) * (d1 * Q1) := by
    rw [hA4, hpd, hpQ, pow_add]
    ring
  have hMne : d1 * Q1 ≠ 0 := mul_ne_zero hd1ne hQ1ne
  have hpM : ¬ p ∣ d1 * Q1 := by
    intro h
    rcases hp.dvd_mul.mp h with h' | h'
    · exact hp_d1 h'
    · exact hp_Q1 h'
  -- a + b = 4 * v_p(A)
  have hstir : 4 * Nat.factorization A p = a + b := by
    have hf1 : (A ^ 4).factorization p = 4 * Nat.factorization A p := by
      rw [Nat.factorization_pow]
      simp [Finsupp.smul_apply]
    have hf2 : (p ^ (a + b) * (d1 * Q1)).factorization p = a + b := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hMne, Nat.Prime.factorization_pow hp]
      have hzero : (d1 * Q1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
      simp [Finsupp.add_apply, hzero]
    have h := congrArg (fun n => Nat.factorization n p) hA4'
    rw [hf1, hf2] at h
    exact h
  have hAeq : A = p ^ (Nat.factorization A p) * ordCompl[p] A :=
    (Nat.ordProj_mul_ordCompl_eq_self A p).symm
  have h4 : A ^ 4 = p ^ (4 * Nat.factorization A p) * (ordCompl[p] A) ^ 4 := by
    conv_lhs => rw [hAeq]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (Nat.factorization A p) 4]
  have hcancel : (ordCompl[p] A) ^ 4 = d1 * Q1 := by
    have h1 : p ^ (4 * Nat.factorization A p) * (ordCompl[p] A) ^ 4
        = p ^ (4 * Nat.factorization A p) * (d1 * Q1) := by
      rw [← h4, hA4', hstir]
    exact Nat.mul_left_cancel (pow_pos hp.pos _) h1
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (a := d1) (b := Q1)
      (c := ordCompl[p] A) (k := 4) (Nat.isUnit_iff.mpr hgcd1) hcancel.symm
  have hd1d : d1 ∣ d := by
    rw [hpd]
    exact dvd_mul_of_dvd_right dvd_rfl _
  have hdA : d ∣ A ^ 4 := ⟨Q, hA4⟩
  have hupow : u ^ 4 ∣ A ^ 4 := by
    rw [← hu]
    exact dvd_trans hd1d hdA
  have huA : u ∣ A := (Nat.pow_dvd_pow_iff (by decide : (4 : Nat) ≠ 0)).mp hupow
  exact ⟨a, u, huA, by rw [hpd, hu]⟩



def DmaxOf : Nat → Nat
  | 3 => 12751
  | 5 => 290
  | 7 => 57
  | 11 => 13
  | 13 => 8
  | 17 => 5
  | 19 => 4
  | 23 => 3
  | 29 => 2
  | 31 => 2
  | 37 => 2
  | 41 => 1
  | _ => 0

def hiOf : Nat → Nat
  | 3 => 832000
  | 5 => 850
  | 7 => 90
  | 11 => 20
  | 13 => 15
  | 17 => 10
  | 19 => 8
  | 23 => 6
  | 29 => 5
  | 31 => 5
  | 37 => 4
  | 41 => 3
  | _ => 1

def rpow (a p m : Nat) : Nat :=
  let b := a % m
  if b = 0 then 0 else (b ^ (p % (m - 1))) % m

def ers (A4 d p m : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => decide (rpow (n + d) p m = (A4 % m + rpow n p m) % m) || ers A4 d p m n

def modFilter (A d p : Nat) : Bool :=
  let A4 := A ^ 4
  ers A4 d p 5 5 && ers A4 d p 7 7 && ers A4 d p 11 11 &&
    ers A4 d p 13 13 && ers A4 d p 17 17 && ers A4 d p 19 19

def ggt (B d p : Nat) : Nat := (B + d) ^ p - B ^ p

def bs (A4 d p : Nat) : Nat → Nat → Nat → Nat
  | lo, hi, 0 => lo
  | lo, hi, f + 1 =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if ggt mid d p ≤ A4 then bs A4 d p mid hi f else bs A4 d p lo mid f

def okTriple (A A4 d p : Nat) : Bool :=
  let B := bs A4 d p 0 (hiOf p) 22
  decide (ggt B d p ≤ A4) && decide (A4 < ggt (B + 1) d p) &&
    decide (¬ (1 ≤ B ∧ ggt B d p = A4) ∨ Nat.gcd A B ≠ 1)

def parGuard (A d : Nat) : Bool :=
  if A % 2 = 0 then decide (d % 16 = 0) else decide (d % 2 = 1)

def chkCand (A p pa u : Nat) : Bool :=
  let d := pa * u ^ 4
  let A4 := A ^ 4
  if decide (A % u = 0) && parGuard A d && decide (d ^ p ≤ A4) && decide (A4 % d = 0) &&
      decide (ggt 1 d p ≤ A4) && modFilter A d p then
    okTriple A A4 d p
  else true

def loopU (A p pa : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, u =>
    if pa * u ^ 4 > DmaxOf p then true
    else chkCand A p pa u && loopU A p pa n (u + 1)

def loopA (A p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pa =>
    if pa > DmaxOf p then true
    else loopU A p pa 11 1 && loopA A p n (pa * p)

def loopAP (A p : Nat) : Bool := loopA A p 9 1


lemma rpow_eq {m p a : Nat} (hm : m.Prime) (hp : 0 < p) : rpow a p m = a ^ p % m := by
  haveI : Fact m.Prime := ⟨hm⟩
  unfold rpow
  by_cases hb : a % m = 0
  · rw [if_pos hb]
    have hdm : m ∣ a := Nat.dvd_of_mod_eq_zero hb
    have h0 : a ^ p % m = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hdm (by omega))
    omega
  · rw [if_neg hb]
    have hbne : ((a % m : Nat) : ZMod m) ≠ 0 := by
      intro h
      have hdvd : m ∣ a % m := (ZMod.natCast_eq_zero_iff (a % m) m).mp h
      have hlt := Nat.mod_lt a hm.pos
      have : a % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact hb this
    have hfer : ((a % m : Nat) : ZMod m) ^ (m - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbne
    have hferMod : (a % m) ^ (m - 1) ≡ 1 [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
      simpa using hfer
    have hsplit : p = p % (m - 1) + (m - 1) * (p / (m - 1)) :=
      (Nat.mod_add_div p (m - 1)).symm
    have hmul : (a % m) ^ p = (a % m) ^ (p % (m - 1)) * ((a % m) ^ (m - 1)) ^ (p / (m - 1)) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, pow_mul]
    have hk : ((a % m) ^ (m - 1)) ^ (p / (m - 1)) % m = 1 := by
      have h := (hferMod.pow (p / (m - 1)))
      rw [one_pow] at h
      have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt hm.one_lt
      have h' : ((a % m) ^ (m - 1)) ^ (p / (m - 1)) % m = 1 % m := h
      rwa [hm1] at h' 
    have h1 : (a % m) ^ p % m = a ^ p % m := (Nat.mod_modEq a m).pow p
    have h2 : (a % m) ^ (p % (m - 1)) % m = (a % m) ^ p % m := by
      rw [hmul, Nat.mul_mod, hk]
      simp
    exact h2.trans h1

lemma ers_spec (A4 d p m : Nat) : ∀ n b, b < n →
    decide (rpow (b + d) p m = (A4 % m + rpow b p m) % m) = true →
    ers A4 d p m n = true := by
  intro n
  induction n with
  | zero => intro b hb hc; omega
  | succ n ih =>
    intro b hb hc
    have hzn : ers A4 d p m (n + 1) =
        (decide (rpow (n + d) p m = (A4 % m + rpow n p m) % m) || ers A4 d p m n) := rfl
    rw [hzn]
    by_cases hbn : b = n
    · subst hbn
      rw [hc]
      rfl
    · have hlt : b < n := by omega
      have h := ih b hlt hc
      rw [h]
      simp

lemma modFilter_true (A d p : Nat)
    (h1 : ers (A ^ 4) d p 5 5 = true) (h2 : ers (A ^ 4) d p 7 7 = true)
    (h3 : ers (A ^ 4) d p 11 11 = true) (h4 : ers (A ^ 4) d p 13 13 = true)
    (h5 : ers (A ^ 4) d p 17 17 = true) (h6 : ers (A ^ 4) d p 19 19 = true) :
    modFilter A d p = true := by
  simp [modFilter, h1, h2, h3, h4, h5, h6]

lemma ers_of_eq {A4 d p m B : Nat} (hm : m.Prime) (hp : 0 < p)
    (heq : (B + d) ^ p = A4 + B ^ p) : ers A4 d p m m = true := by
  have h1 : ((B % m + d) ^ p) % m = ((B + d) ^ p) % m :=
    ((Nat.mod_modEq B m).add (Nat.ModEq.refl d)).pow p
  have h2 : ((B % m) ^ p) % m = B ^ p % m := (Nat.mod_modEq B m).pow p
  have hcond : rpow (B % m + d) p m = (A4 % m + rpow (B % m) p m) % m := by
    rw [rpow_eq hm hp, rpow_eq hm hp, h1, heq, Nat.add_mod, h2]
  exact ers_spec A4 d p m m (B % m) (Nat.mod_lt B hm.pos) (decide_eq_true hcond)

lemma chkCand_spec (A p pa u : Nat) (hu : A % u = 0) (hdp : (pa * u ^ 4) ^ p ≤ A ^ 4)
    (hdA : A ^ 4 % (pa * u ^ 4) = 0) (hpg : parGuard A (pa * u ^ 4) = true)
    (hg1 : ggt 1 (pa * u ^ 4) p ≤ A ^ 4) (hmf : modFilter A (pa * u ^ 4) p = true)
    (h : chkCand A p pa u = true) : okTriple A (A ^ 4) (pa * u ^ 4) p = true := by
  simp only [chkCand, hu, hdp, hdA, hpg, hg1, hmf, decide_true, Bool.true_and, Bool.and_true] at h
  exact h

lemma okTriple_spec {A A4 d p : Nat} (h : okTriple A A4 d p = true) :
    ggt (bs A4 d p 0 (hiOf p) 22) d p ≤ A4 ∧
    A4 < ggt (bs A4 d p 0 (hiOf p) 22 + 1) d p ∧
    (¬ (1 ≤ bs A4 d p 0 (hiOf p) 22 ∧ ggt (bs A4 d p 0 (hiOf p) 22) d p = A4) ∨
      Nat.gcd A (bs A4 d p 0 (hiOf p) 22) ≠ 1) := by
  simp only [okTriple, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma g_eq_sum (B d p : Nat) :
    ggt B d p = ∑ m ∈ Finset.range p, B ^ m * d ^ (p - m) * p.choose m := by
  unfold ggt
  have hadd := add_pow B d p
  simp only [Nat.cast_id] at hadd
  rw [Finset.sum_range_succ] at hadd
  have hlast : B ^ p * d ^ (p - p) * p.choose p = B ^ p := by simp
  rw [hlast] at hadd
  rw [hadd]
  omega

lemma g_strictMono {d p : Nat} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    StrictMono (fun B => ggt B d p) := by
  intro b b' hlt
  show ggt b d p < ggt b' d p
  rw [g_eq_sum b d p, g_eq_sum b' d p]
  apply Finset.sum_lt_sum
  · intro m hm
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (pow_le_pow_left₀ (Nat.zero_le _) hlt.le m))
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have hb : b ^ 1 < b' ^ 1 := by simpa using hlt
    have hc : 0 < d ^ (p - 1) := pow_pos (by omega) _
    have hd1 : 0 < p.choose 1 := by
      have hpc : p.choose 1 = p := by simp
      omega
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hb hc) hd1

lemma loopU_spec (A p pa : Nat) : ∀ n u0, loopU A p pa n u0 = true →
    ∀ u, u0 ≤ u → u < u0 + n → pa * u ^ 4 ≤ DmaxOf p → chkCand A p pa u = true := by
  intro n
  induction n with
  | zero => intro u0 h u h1 h2 h3; omega
  | succ n ih =>
    intro u0 h u hu1 hu2 hbound
    simp only [loopU] at h
    by_cases hgt : pa * u0 ^ 4 > DmaxOf p
    · rw [if_pos hgt] at h
      have hle : u0 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu1 4
      have hmul : pa * u0 ^ 4 ≤ pa * u ^ 4 := Nat.mul_le_mul_left pa hle
      omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hu1 with heq | hlt
      · rw [← heq]; exact h.1
      · exact ih (u0 + 1) h.2 u (by omega) (by omega) hbound

lemma loopA_spec (A p : Nat) (hp3 : 3 ≤ p) (hD : DmaxOf p ≤ 12751) :
    ∀ n pa, 1 ≤ pa → loopA A p n pa = true →
    ∀ a u, 1 ≤ u → pa * p ^ a * u ^ 4 ≤ DmaxOf p → a < n →
      chkCand A p (pa * p ^ a) u = true := by
  intro n
  induction n with
  | zero => intro pa hpa h a u hu hbound ha; omega
  | succ n ih =>
    intro pa hpa h a u hu1 hbound ha
    simp only [loopA] at h
    by_cases hgt : pa > DmaxOf p
    · rw [if_pos hgt] at h
      have hpa1 : pa ≤ pa * p ^ a := Nat.le_mul_of_pos_right pa (pow_pos (by omega) a)
      have h2 : pa * p ^ a ≤ pa * p ^ a * u ^ 4 :=
        Nat.le_mul_of_pos_right (pa * p ^ a) (by positivity)
      omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      by_cases ha0 : a = 0
      · subst ha0
        have hbound' : pa * u ^ 4 ≤ DmaxOf p := by simpa using hbound
        have hu4le : u ^ 4 ≤ pa * u ^ 4 := by
          calc u ^ 4 = 1 * u ^ 4 := by rw [one_mul]
            _ ≤ pa * u ^ 4 := Nat.mul_le_mul_right (u ^ 4) hpa
        have hu12 : u < 1 + 11 := by
          by_contra hcon
          have hu11 : 11 ≤ u := by omega
          have h11 : 14641 ≤ u ^ 4 := by
            have h := Nat.pow_le_pow_left hu11 4
            have h4 : (11 : Nat) ^ 4 = 14641 := by norm_num
            omega
          have hbig : 14641 ≤ DmaxOf p := le_trans h11 (le_trans hu4le hbound')
          omega
        have := loopU_spec A p pa 11 1 h.1 u (by omega) hu12 hbound'
        simpa using this
      · have ha1 : 1 ≤ a := by omega
        have hpow : p * p ^ (a - 1) = p ^ a := by
          rw [mul_comm p (p ^ (a - 1)), ← pow_succ]
          congr 1
          omega
        have hpeq : pa * p * p ^ (a - 1) = pa * p ^ a := by rw [mul_assoc, hpow]
        have hpap : 1 ≤ pa * p := le_trans hpa (Nat.le_mul_of_pos_right pa (by omega))
        have hbound' : pa * p * p ^ (a - 1) * u ^ 4 ≤ DmaxOf p := by
          rw [hpeq]; exact hbound
        have := ih (pa * p) hpap h.2 (a - 1) u hu1 hbound' (by omega)
        rwa [hpeq] at this

def pval : Nat → Nat
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | 4 => 13
  | 5 => 17
  | 6 => 19
  | 7 => 23
  | 8 => 29
  | 9 => 31
  | 10 => 37
  | 11 => 41
  | _ => 0

set_option maxRecDepth 100000 in
theorem all_ok : ∀ i : Fin 600, ∀ j : Fin 12, loopAP (601 + i.val) (pval j.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma p_mem : ∀ j : Fin 39, decide (Nat.Prime (3 + j.val)) = true →
    ∃ k : Fin 12, pval k.val = 3 + j.val := by
  decide

set_option maxRecDepth 100000 in
lemma pval_le : ∀ k : Fin 12, DmaxOf (pval k.val) ≤ 12751 := by
  decide

set_option maxRecDepth 100000 in
lemma pval_ok : ∀ k : Fin 12, 1200 ^ 4 < (DmaxOf (pval k.val) + 1) ^ (pval k.val) := by
  decide

end Aux

open Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A B C p hA600 hA1200 hA0 hB0 hC0 hp2 hp hgcd hcopC hC2 hpar hEvA hEvB hEvC hEq
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hCge2 : 2 ≤ C := hC2.1
  have hA4pos : 0 < A ^ 4 := pow_pos (by omega) 4
  have hClt : B < C := by
    by_contra hcon
    have hle : C ≤ B := by omega
    have h1 : C ^ p ≤ B ^ p := pow_le_pow_left₀ (Nat.zero_le _) hle p
    omega
  have hBleC : B ≤ C := by omega
  set d := C - B with hd
  have hdpos : 0 < d := by omega
  have hCsub : C ^ p - B ^ p = A ^ 4 := by omega
  set Q := ∑ i ∈ Finset.range p, C ^ i * B ^ (p - 1 - i) with hQ
  have hgeom := geom_sub B C p hBleC
  have hA4 : A ^ 4 = d * Q := by
    rw [← hCsub, ← hgeom, hd]
    ring
  obtain ⟨a, u, huA, hdval⟩ := struct_d hp hBleC hd hClt hA0 hA4 hQ hgcd
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at huA
    exact hA0 (Nat.zero_dvd.mp huA)
  have huAmod : A % u = 0 := Nat.dvd_iff_mod_eq_zero.mp huA
  have hdp : d ^ p ≤ A ^ 4 := by
    have hbin : B ^ p + d ^ p ≤ C ^ p := by
      have hCB : C = B + d := by omega
      rw [hCB]
      exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
    omega
  have hdvd : d ∣ A ^ 4 := ⟨Q, hA4⟩
  have hdAmod : A ^ 4 % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hCpow_ge : C ^ (p - 1) ≤ C ^ p - B ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hCB : B ≤ C - 1 := by omega
    have h1 : B ^ p ≤ (C - 1) ^ p := pow_le_pow_left₀ (Nat.zero_le _) hCB p
    have h2 : C ^ p - (C - 1) ^ p ≤ C ^ p - B ^ p := Nat.sub_le_sub_left h1 _
    have hX : (C - 1) ^ p = (C - 1) ^ (p - 1) * (C - 1) := by
      conv_lhs => rw [hp1]
      exact pow_succ _ _
    have hY : C ^ p = C ^ (p - 1) * C := by
      conv_lhs => rw [hp1]
      exact pow_succ _ _
    have h4 : (C - 1) ^ p ≤ C ^ (p - 1) * (C - 1) := by
      rw [hX]
      exact Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) (by omega) (p - 1))
    have h5 : C ^ p = C ^ (p - 1) * (C - 1) + C ^ (p - 1) := by
      calc C ^ p = C ^ (p - 1) * C := hY
        _ = C ^ (p - 1) * ((C - 1) + 1) := by rw [show C - 1 + 1 = C by omega]
        _ = C ^ (p - 1) * (C - 1) + C ^ (p - 1) := by rw [mul_add, mul_one]
    omega
  have h2p : 2 ^ (p - 1) ≤ A ^ 4 := by
    have h2 : (2 : Nat) ^ (p - 1) ≤ C ^ (p - 1) :=
      pow_le_pow_left₀ (by norm_num) hCge2 (p - 1)
    omega
  have hA4le : A ^ 4 ≤ 1200 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hA1200 4
  have hbig : (1200 : Nat) ^ 4 < 2 ^ 41 := by norm_num
  have hp41 : p ≤ 41 := by
    by_contra hcon
    have h41le : 2 ^ 41 ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hpge : 3 ≤ p := by omega
  let jj : Fin 39 := ⟨p - 3, by omega⟩
  have hjval : 3 + jj.val = p := by simp [jj]; omega
  have hprime : decide (Nat.Prime (3 + jj.val)) = true := by
    rw [hjval]; exact decide_eq_true hp
  obtain ⟨k, hkval⟩ := Aux.p_mem jj hprime
  have hpk : pval k.val = p := by rw [← hjval]; exact hkval
  have hDmaxle : DmaxOf p ≤ 12751 := by rw [← hpk]; exact Aux.pval_le k
  have hDmaxok : 1200 ^ 4 < (DmaxOf p + 1) ^ p := by
    rw [← hpk]; exact Aux.pval_ok k
  have hdDmax : d ≤ DmaxOf p := by
    by_contra hcon
    have h1 : (DmaxOf p + 1) ^ p ≤ d ^ p :=
      pow_le_pow_left₀ (Nat.zero_le _) (by omega) p
    omega
  have hloopAP : loopAP A p = true := by
    have := Aux.all_ok ⟨A - 601, by omega⟩ k
    simp only [Fin.val_mk] at this
    have hAeq : 601 + (A - 601) = A := by omega
    rw [hAeq, hpk] at this
    exact this
  have hloopA : loopA A p 9 1 = true := hloopAP
  have hpa_le : p ^ a ≤ d := by
    rw [hdval]
    exact Nat.le_mul_of_pos_right (p ^ a) (pow_pos (by omega) 4)
  have ha8 : a < 9 := by
    by_contra hcon
    have h9 : 9 ≤ a := by omega
    have h1 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hpge a
    have h2 : 3 ^ 9 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) h9
    have h3 : p ^ a ≤ DmaxOf p := le_trans hpa_le hdDmax
    have h4 : 3 ^ 9 ≤ DmaxOf p := le_trans (le_trans h2 h1) h3
    have h5 : (3 : Nat) ^ 9 = 19683 := by norm_num
    omega
  have hu1 : 1 ≤ u := by omega
  have hchk : chkCand A p (1 * p ^ a) u = true := by
    have hbound : 1 * p ^ a * u ^ 4 ≤ DmaxOf p := by
      rw [one_mul, ← hdval]; exact hdDmax
    exact loopA_spec A p hpge hDmaxle 9 1 (by omega) hloopA a u hu1 hbound ha8
  have hchk' : chkCand A p (p ^ a) u = true := by simpa using hchk
  have hBeq : (B + d) ^ p = A ^ 4 + B ^ p := by
    have hBC : B + d = C := by omega
    rw [hBC]
    exact hEq.symm
  have hmf_d : modFilter A d p = true :=
    modFilter_true A d p
      (ers_of_eq (by decide) (by omega) hBeq) (ers_of_eq (by decide) (by omega) hBeq)
      (ers_of_eq (by decide) (by omega) hBeq) (ers_of_eq (by decide) (by omega) hBeq)
      (ers_of_eq (by decide) (by omega) hBeq) (ers_of_eq (by decide) (by omega) hBeq)
  have hdp' : (p ^ a * u ^ 4) ^ p ≤ A ^ 4 := by rw [← hdval]; exact hdp
  have hdA' : A ^ 4 % (p ^ a * u ^ 4) = 0 := by rw [← hdval]; exact hdAmod
  have hmf : modFilter A (p ^ a * u ^ 4) p = true := by
    rwa [hdval] at hmf_d
  have hmono : StrictMono (fun B => ggt B d p) :=
    g_strictMono (d := d) (p := p) (by omega) (by omega)
  have hgB : ggt B d p = A ^ 4 := by
    unfold ggt
    have hBC : B + d = C := by omega
    rw [hBC]
    omega
  have hg1 : ggt 1 d p ≤ A ^ 4 := by
    rw [← hgB]
    exact hmono.monotone hB1
  have hparGuard : parGuard A d = true := by
    unfold parGuard
    by_cases hAeven : A % 2 = 0
    · rw [if_pos hAeven]
      have hevA : Even A := Nat.even_iff.mpr hAeven
      have h16 := hEvA hevA
      have hCd : C = B + d := by omega
      rw [hCd] at h16
      exact decide_eq_true (by omega)
    · rw [if_neg hAeven]
      have hlt2 : A % 2 < 2 := Nat.mod_lt A (by norm_num)
      have hoddAmod : A % 2 = 1 := by omega
      have hoddA : Odd A := Nat.odd_iff.mpr hoddAmod
      have hBCpar : B % 2 + C % 2 = 1 := by
        rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have h1' : A % 2 = 0 := Nat.even_iff.mp h1
          omega
        · have h2' : B % 2 = 0 := Nat.even_iff.mp h2
          have h3' : C % 2 = 1 := Nat.odd_iff.mp h3
          omega
        · have h2' : B % 2 = 1 := Nat.odd_iff.mp h2
          have h3' : C % 2 = 0 := Nat.even_iff.mp h3
          omega
      have hCd : C = B + d := by omega
      rw [hCd] at hBCpar
      exact decide_eq_true (by omega)
  have hpg : parGuard A (p ^ a * u ^ 4) = true := by rw [← hdval]; exact hparGuard
  have hg1' : ggt 1 (p ^ a * u ^ 4) p ≤ A ^ 4 := by rw [← hdval]; exact hg1
  have hok := chkCand_spec A p (p ^ a) u huAmod hdp' hdA' hpg hg1' hmf hchk'
  have hspec := okTriple_spec hok
  obtain ⟨hlo1, hlo2, hlo3⟩ := hspec
  set B0 := bs (A ^ 4) (p ^ a * u ^ 4) p 0 (hiOf p) 22 with hB0
  have hdval2 : p ^ a * u ^ 4 = d := hdval.symm
  have hlo1' : ggt B0 d p ≤ A ^ 4 := by rw [hdval2] at hlo1; simpa [hB0] using hlo1
  have hlo2' : A ^ 4 < ggt (B0 + 1) d p := by rw [hdval2] at hlo2; simpa [hB0] using hlo2
  have hlo3' : (¬ (1 ≤ B0 ∧ ggt B0 d p = A ^ 4) ∨ Nat.gcd A B0 ≠ 1) := by
    rw [hdval2] at hlo3; simpa [hB0] using hlo3
  by_cases hle : B ≤ B0
  · by_cases heqB : B = B0
    · rw [heqB] at hgB
      rw [heqB] at hgcd
      rcases hlo3' with hnot | hg
      · exact hnot ⟨by omega, hgB⟩
      · exact hg hgcd
    · have hlt : B < B0 := by omega
      have hlt2 : ggt B d p < ggt B0 d p := hmono hlt
      omega
  · have hlt : B0 < B := by omega
    have h2 : ggt (B0 + 1) d p ≤ ggt B d p := hmono.monotone (by omega)
    omega
