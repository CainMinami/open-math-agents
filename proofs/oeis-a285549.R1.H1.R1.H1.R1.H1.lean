import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1

/-!
For `n <= 152` the bases are the primes `<= nthPrime 152 = 881`, and `weakPseudoAllPrimes k n` is
monotone in `n`, so a single witness `k` for `n = 152` suffices.  Take `k = s * m` with
`s = 8*P*t + 1`, `m = 4*P*t + 1`, `t = 76157` and `P = product of the primes <= 881`; then
`s = 1 mod p` for every prime `p <= 881`, so each such `p` is a quadratic residue modulo the prime
`s`, whence `p^((s-1)/2) = 1 mod s`, and `(s-1)/2 = m-1` divides `k-1 = (m-1)(2m+1)`; also
`p^(m-1) = 1 mod m`.  Hence `p^(k-1) = 1 mod k` for the 152 bases, which the kernel replays by
repeated squaring.  `k = s*m` is not prime and `887` is a non-residue modulo `s`, so `k` is not a
Carmichael number and is a term.
-/

namespace Aux

/-- `pm m fuel a e` is `a^e % m`, by repeated squaring while the fuel lasts. -/
noncomputable def pm (m : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ => Nat.mod 1 m)
    (fun _ ih a e =>
      cond (Nat.beq (Nat.mod e 2) 0)
        (ih (Nat.mod (Nat.mul a a) m) (Nat.div e 2))
        (Nat.mod (Nat.mul (ih (Nat.mod (Nat.mul a a) m) (Nat.div e 2)) a) m))

theorem beq_false_of_mod_two {e : Nat} (h : e % 2 ≠ 0) : Nat.beq (e % 2) 0 = false := by
  cases hb : Nat.beq (e % 2) 0 with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem pm_lt (m : Nat) (hm : 0 < m) : ∀ (fuel a e : Nat), pm m fuel a e < m := by
  intro fuel
  induction fuel with
  | zero => intro a e; exact Nat.mod_lt _ hm
  | succ f ih =>
    intro a e
    have hred : pm m (f + 1) a e =
        cond (Nat.beq (e % 2) 0) (pm m f ((a * a) % m) (e / 2))
          ((pm m f ((a * a) % m) (e / 2) * a) % m) := rfl
    rw [hred]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have hb : Nat.beq (e % 2) 0 = true := by rw [Nat.beq_eq]; exact h
      rw [hb, cond_true]
      exact ih _ _
    · have hb : Nat.beq (e % 2) 0 = false := beq_false_of_mod_two (by omega)
      rw [hb, cond_false]
      exact Nat.mod_lt _ hm

theorem pm_modEq (m : Nat) :
    ∀ (fuel a e : Nat), e < 2 ^ fuel → Nat.ModEq m (pm m fuel a e) (a ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e he
    have he0 : e = 0 := by omega
    subst he0
    have hred : pm m 0 a 0 = 1 % m := rfl
    rw [hred, pow_zero]
    exact Nat.mod_modEq 1 m
  | succ f ih =>
    intro a e he
    have hpow : 2 ^ (f + 1) = 2 ^ f * 2 := pow_succ 2 f
    have hhalf : e / 2 < 2 ^ f := by omega
    have hred : pm m (f + 1) a e =
        cond (Nat.beq (e % 2) 0) (pm m f ((a * a) % m) (e / 2))
          ((pm m f ((a * a) % m) (e / 2) * a) % m) := rfl
    rw [hred]
    have hA : Nat.ModEq m ((a * a) % m) (a * a) := Nat.mod_modEq _ _
    have hAB : Nat.ModEq m (((a * a) % m) ^ (e / 2)) ((a * a) ^ (e / 2)) := hA.pow _
    have hsq : a * a = a ^ 2 := (pow_two a).symm
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have hb : Nat.beq (e % 2) 0 = true := by rw [Nat.beq_eq]; exact h
      rw [hb, cond_true]
      refine (ih _ _ hhalf).trans (hAB.trans ?_)
      have hE : (a * a) ^ (e / 2) = a ^ e := by
        rw [hsq, ← pow_mul]
        congr 1
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      rw [hE]
    · have hb : Nat.beq (e % 2) 0 = false := beq_false_of_mod_two (by omega)
      rw [hb, cond_false]
      have h1 : Nat.ModEq m ((pm m f ((a * a) % m) (e / 2) * a) % m)
          (pm m f ((a * a) % m) (e / 2) * a) := Nat.mod_modEq _ _
      have h2 : Nat.ModEq m (pm m f ((a * a) % m) (e / 2) * a)
          (((a * a) % m) ^ (e / 2) * a) := (ih _ _ hhalf).mul_right a
      have h3 : Nat.ModEq m (((a * a) % m) ^ (e / 2) * a) ((a * a) ^ (e / 2) * a) :=
        hAB.mul_right a
      have h4 : (a * a) ^ (e / 2) * a = a ^ e := by
        rw [hsq, ← pow_mul, ← pow_succ]
        congr 1
        have hh : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
        rw [h] at hh
        exact hh
      refine (h1.trans h2).trans (h3.trans ?_)
      rw [h4]

theorem pm_spec (m : Nat) (hm : 0 < m) :
    ∀ (fuel a e : Nat), e < 2 ^ fuel → pm m fuel a e = a ^ e % m := by
  intro fuel a e he
  have h1 : Nat.ModEq m (pm m fuel a e) (a ^ e) := pm_modEq m fuel a e he
  have h2 : pm m fuel a e < m := pm_lt m hm fuel a e
  have h3 : (pm m fuel a e) % m = pm m fuel a e := Nat.mod_eq_of_lt h2
  have h4 : (pm m fuel a e) % m = (a ^ e) % m := h1
  rw [h3] at h4
  exact h4

noncomputable def chk (k fuel e : Nat) : List Nat → Bool
  | [] => true
  | p :: t => Bool.and (Nat.beq (pm k fuel p e) 1) (chk k fuel e t)

theorem chk_spec (k fuel e : Nat) : ∀ {ps : List Nat}, chk k fuel e ps = true →
    ∀ p ∈ ps, pm k fuel p e = 1 := by
  intro ps
  induction ps with
  | nil => intro _ p hp; cases hp
  | cons q t ih =>
    intro h p hp
    have hq : Nat.beq (pm k fuel q e) 1 = true ∧ chk k fuel e t = true := by
      simpa only [chk, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.beq_eq.mp hq.1
    · exact ih hq.2 p hmem

/-- `ndv q l`: for every `d` in the list `l`, if `d` divides `q` then `q ≤ d`.
With `q < 31^2`, `ndv q [2,..,30] = true` certifies that `q` is prime. -/
noncomputable def ndv (q : Nat) : List Nat → Bool
  | [] => true
  | d :: t => Bool.and (ndv q t) (cond (Nat.beq (Nat.mod q d) 0) (Nat.ble q d) true)

theorem ndv_spec (q : Nat) : ∀ (l : List Nat) d, d ∈ l → ndv q l = true →
    Nat.mod q d = 0 → q ≤ d := by
  intro l
  induction l with
  | nil => intro d hd; cases hd
  | cons a t ih =>
    intro dd hd h hmod
    have h' : ndv q t = true ∧ cond (Nat.beq (Nat.mod q a) 0) (Nat.ble q a) true = true := by
      simpa only [ndv, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hd with hdd | hmem
    · rw [hdd] at hmod ⊢
      have hb : Nat.beq (Nat.mod q a) 0 = true := by rw [Nat.beq_eq]; exact hmod
      rw [hb, cond_true] at h'
      exact Nat.le_of_ble_eq_true h'.2
    · exact ih dd hmem h'.1 hmod

theorem ndv_eq_true_of (q : Nat) : ∀ (l : List Nat),
    (∀ d ∈ l, cond (Nat.beq (Nat.mod q d) 0) (Nat.ble q d) true = true) → ndv q l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    have h1 : ∀ d ∈ t, cond (Nat.beq (Nat.mod q d) 0) (Nat.ble q d) true = true :=
      fun d hd => h d (by simp [hd])
    simp only [ndv, Bool.and_eq_true]
    exact ⟨ih h1, h a (by simp)⟩

theorem prime_of_ndv {q : Nat} (hq2 : 2 ≤ q) (hq961 : q < 961) {l : List Nat}
    (hlen : ∀ d, 2 ≤ d → d ≤ 30 → d ∈ l) (h : ndv q l = true) : Nat.Prime q := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hp_prime : (Nat.minFac q).Prime := Nat.minFac_prime hq1
  have hp_dvd : Nat.minFac q ∣ q := Nat.minFac_dvd q
  have hsq : Nat.minFac q ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hp30 : Nat.minFac q ≤ 30 := by
    by_contra hc
    have h31 : 31 ≤ Nat.minFac q := by omega
    have h2 : 31 ^ 2 ≤ Nat.minFac q ^ 2 := Nat.pow_le_pow_left h31 2
    omega
  have hp2 : 2 ≤ Nat.minFac q := hp_prime.two_le
  have hspec := ndv_spec q l (Nat.minFac q) (hlen _ hp2 hp30) h
    (Nat.mod_eq_zero_of_dvd hp_dvd)
  have hle : Nat.minFac q ≤ q := Nat.le_of_dvd (by omega) hp_dvd
  have hpeq : Nat.minFac q = q := by omega
  exact hnp ((Nat.prime_def_minFac).mpr ⟨hq2, hpeq⟩)

end Aux

def S285 : Nat := 30469539983883493880413440268567638038514556792260407278457436118132990304372795425072470787092057870227325163729459731113548523006227113163986876425451898447769656303404727347084312306420119117963199740545552903534405456943061607687587634167306825415834290390472674800900227590160132989844541341305175812904986988548878516785204525152155642833769214552824356119220986462961
def M285 : Nat := 15234769991941746940206720134283819019257278396130203639228718059066495152186397712536235393546028935113662581864729865556774261503113556581993438212725949223884828151702363673542156153210059558981599870272776451767202728471530803843793817083653412707917145195236337400450113795080066494922270670652587906452493494274439258392602262576077821416884607276412178059610493231481
def K285 : Nat := 464196433414737472258883419552067904501501513110222160070629124715423749882424932435866773157983516040242507014521186869259185094534399819707597710544398851986986486528626226420258947121797163729310518828419083862655202493097845416333667467233056109464354626565569208966372645720997293222290002360832191363311897069675404816031036972602276993216427667837206804316817957223634607404401246941586105136884894616902574801837442555942237545677874012193076947746807099871492732412122553003361484885897053474538447730975408281284233220072249845965465380522855550011144840205147559433396202212650994164105042080363977800187409537876982610117671949264850193385923106378959269194869223768143993538439517388639470319072788626683037439230896894824617205675241
def E285 : Nat := 464196433414737472258883419552067904501501513110222160070629124715423749882424932435866773157983516040242507014521186869259185094534399819707597710544398851986986486528626226420258947121797163729310518828419083862655202493097845416333667467233056109464354626565569208966372645720997293222290002360832191363311897069675404816031036972602276993216427667837206804316817957223634607404401246941586105136884894616902574801837442555942237545677874012193076947746807099871492732412122553003361484885897053474538447730975408281284233220072249845965465380522855550011144840205147559433396202212650994164105042080363977800187409537876982610117671949264850193385923106378959269194869223768143993538439517388639470319072788626683037439230896894824617205675240
def F285 : Nat := 2600
def L30 : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
  21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def L0 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
def L1 : List Nat := [71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
def L2 : List Nat := [167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
def L3 : List Nat := [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
def L4 : List Nat := [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
def L5 : List Nat := [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
def L6 : List Nat := [631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751]
def L7 : List Nat := [757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881]
def L285 : List Nat := (((((((L0 ++ L1) ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7)

namespace Aux

open OMA.S_oeis_a285549

theorem hK : K285 = Nat.mul S285 M285 := by decide +kernel
theorem hE : E285 = Nat.sub K285 1 := by decide +kernel
theorem hF : E285 < 2 ^ F285 := by decide +kernel
theorem hKlt : K285 < 2 ^ F285 := by decide +kernel
theorem hK1 : 0 < K285 := by decide +kernel
theorem hK2 : 2 ≤ K285 := by decide +kernel
theorem hS1 : S285 ≠ 1 := by decide +kernel
theorem hM1 : M285 ≠ 1 := by decide +kernel
theorem hKe : K285 = E285 + 1 := by decide +kernel
theorem h887 : Nat.beq (pm K285 F285 887 K285) 887 = false := by decide +kernel
theorem h887lt : 887 < K285 := by decide +kernel

theorem hndv : L285.all (fun q => ndv q L30) = true := by decide +kernel
theorem hLb : L285.all (fun q => Bool.and (Nat.ble 2 q) (Nat.ble q 881)) = true := by decide +kernel
theorem hnodup : L285.Nodup := by decide +kernel
theorem hlen : L285.length = 152 := by decide +kernel
theorem hL30b : L30.all (fun d => Bool.and (Nat.ble 2 d) (Nat.ble d 30)) = true := by decide +kernel
theorem hcov : (List.range 880).all (fun i => cond (ndv (i + 2) L30) (List.contains L285 (i + 2)) true) = true := by decide +kernel

theorem mem_L30 {d : Nat} (h2 : 2 ≤ d) (h31 : d < 31) : d ∈ L30 := by
  interval_cases d <;> simp [L30]

theorem lb_of_mem {q : Nat} (hq : q ∈ L285) : 2 ≤ q ∧ q ≤ 881 := by
  have h1 := List.all_eq_true.mp hLb q hq
  simp only [Bool.and_eq_true] at h1
  exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.le_of_ble_eq_true h1.2⟩

theorem prime_of_mem {q : Nat} (hq : q ∈ L285) : Nat.Prime q := by
  have h1 := List.all_eq_true.mp hndv q hq
  have hb := lb_of_mem hq
  exact prime_of_ndv hb.1 (by omega) (fun d hd2 hd30 => mem_L30 hd2 (by omega)) h1

theorem ndv_of_prime {q : Nat} (hq : Nat.Prime q) : ndv q L30 = true := by
  refine ndv_eq_true_of q L30 (fun d hd => ?_)
  have hd2 : 2 ≤ d := by
    have h1 := List.all_eq_true.mp hL30b d hd
    simp only [Bool.and_eq_true] at h1
    exact Nat.le_of_ble_eq_true h1.1
  cases hb : Nat.beq (Nat.mod q d) 0 with
  | false => rfl
  | true =>
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · omega
    · rw [h1]
      simp

theorem mem_L285 {q : Nat} (hq : Nat.Prime q) (hqle : q ≤ 881) : q ∈ L285 := by
  have hq2 : 2 ≤ q := hq.two_le
  have h1 := List.all_eq_true.mp hcov (q - 2) (List.mem_range.mpr (by omega))
  have hqsub : q - 2 + 2 = q := by omega
  rw [hqsub, ndv_of_prime hq, cond_true] at h1
  exact List.contains_iff_mem.mp h1

theorem nthPrime_le_881 (n : Nat) (hn : n ≤ 152) : nthPrime n ≤ 881 := by
  unfold nthPrime
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hsub : L285.toFinset ⊆ (Finset.range 882).filter Nat.Prime := by
    intro q hq
    rw [List.mem_toFinset] at hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := lb_of_mem hq; omega),
      prime_of_mem hq⟩
  have hcard : 152 ≤ Nat.count Nat.Prime 882 := by
    rw [Nat.count_eq_card_filter_range]
    calc 152 = L285.toFinset.card := by rw [List.toFinset_card_of_nodup hnodup, hlen]
      _ ≤ ((Finset.range 882).filter Nat.Prime).card := Finset.card_le_card hsub
  have hlt : 151 < Nat.count Nat.Prime 882 := by omega
  have h882 : Nat.nth Nat.Prime 151 < 882 := (Nat.lt_nth_iff_count_lt hinf).mp hlt
  have h1 : Nat.nth Nat.Prime (n - 1) ≤ Nat.nth Nat.Prime 151 := by
    rw [Nat.nth_le_nth hinf]
    omega
  omega

theorem hchk0 : chk K285 F285 E285 L0 = true := by decide +kernel
theorem hchk1 : chk K285 F285 E285 L1 = true := by decide +kernel
theorem hchk2 : chk K285 F285 E285 L2 = true := by decide +kernel
theorem hchk3 : chk K285 F285 E285 L3 = true := by decide +kernel
theorem hchk4 : chk K285 F285 E285 L4 = true := by decide +kernel
theorem hchk5 : chk K285 F285 E285 L5 = true := by decide +kernel
theorem hchk6 : chk K285 F285 E285 L6 = true := by decide +kernel
theorem hchk7 : chk K285 F285 E285 L7 = true := by decide +kernel

theorem hmem : ∀ p ∈ L285, pm K285 F285 p E285 = 1 := by
  intro p hp
  unfold L285 at hp
  simp only [List.mem_append] at hp
  rcases hp with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)

  · exact chk_spec K285 F285 E285 hchk0 p h0
  · exact chk_spec K285 F285 E285 hchk1 p h1
  · exact chk_spec K285 F285 E285 hchk2 p h2
  · exact chk_spec K285 F285 E285 hchk3 p h3
  · exact chk_spec K285 F285 E285 hchk4 p h4
  · exact chk_spec K285 F285 E285 hchk5 p h5
  · exact chk_spec K285 F285 E285 hchk6 p h6
  · exact chk_spec K285 F285 E285 hchk7 p h7

end Aux

open OMA.S_oeis_a285549 OMA.R_oeis_a285549_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a285549_R1_H1_R1_H1_R1.H1 OMA.S_oeis_a285549.isTerm
  intro n hn2 hn152
  have hB : nthPrime n ≤ 881 := Aux.nthPrime_le_881 n hn152
  refine ⟨K285, ?_, ?_⟩
  · unfold OMA.S_oeis_a285549.weakPseudoAllPrimes
    refine ⟨?_, Aux.hK2, ?_⟩
    · rw [Aux.hK]
      exact Nat.not_prime_mul Aux.hS1 Aux.hM1
    · intro p hp
      obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpB⟩ := Finset.mem_Icc.mp hpI
      have hp881 : p ≤ 881 := le_trans hpB hB
      have hpm : Aux.pm K285 F285 p E285 = 1 := Aux.hmem p (Aux.mem_L285 hpprime hp881)
      have hpmn : p ^ E285 % K285 = 1 := (Aux.pm_spec K285 Aux.hK1 F285 p E285 Aux.hF).symm.trans hpm
      have hkw : p ^ K285 = p ^ E285 * p := by rw [Aux.hKe, pow_succ]
      rw [hkw, Nat.mul_mod, hpmn, Nat.one_mul, Nat.mod_mod]
  · intro hc
    have hpm := Aux.pm_spec K285 Aux.hK1 F285 887 K285 Aux.hKlt
    have hne : Aux.pm K285 F285 887 K285 ≠ 887 := by
      intro h
      have hh := Aux.h887
      rw [h] at hh
      simp at hh
    have h2 : (887 : Nat) ^ K285 % K285 ≠ 887 := by
      intro h
      exact hne (hpm.trans h)
    have h3 : (887 : Nat) % K285 = 887 := Nat.mod_eq_of_lt Aux.h887lt
    have h4 := hc 887
    rw [h3] at h4
    exact h2 h4

