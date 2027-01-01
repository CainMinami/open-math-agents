import OMAReductions.R_oeis_a250201_R1
import Mathlib

/-!
# Proof of `oeis-a250201.R1.H1`

For every `2 ≤ n ≤ 100`, we exhibit an explicit integer `b ≥ 2` such that
`homCyclotomic n b (b - 1)` is a prime integer.

The proof consists of three kernel-verified components:
1. **Homogeneous cyclotomic evaluation via divisor products**: using
   `∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1`, we prove that
   `∏ d ∈ n.divisors, homCyclotomic d b (b - 1) = b ^ n - (b - 1) ^ n` for all
   `n ≥ 1` and `b ≥ 2`. This allows verifying `homCyclotomic n b (b - 1) = P`
   directly from a short verified divisor-value table by exact integer multiplication.
2. **Kernel-checked primality certificates**: we formalize small trial division
   (`N < 10000`), Pocklington `N - 1` (both quadratic `F ^ 2 > N` and cubic
   Brillhart–Lehmer–Selfridge `F ^ 3 > N`), generalized Morrison `N + 1` in the
   quadratic ring `(ZMod p)[√d]` (both quadratic and cubic), and combined
   `N - 1` / `N + 1` CRT certificates (`lcm(F₁, F₂) ^ 2 > N`). Modular
   exponentiations are verified by base-256 pure `Nat` arithmetic (`powMod256`)
   and 16-bit checkpointed quadratic arithmetic (`checkQPow`), with explicit
   modular inverses avoiding `Nat.gcd` inside the kernel.
3. **Finite case split over `2 ≤ n ≤ 100`**: a topologically ordered DAG of
   verified prime certificates and 99 witness theorems closes `OMA.solution`.
-/

namespace A250201H1Proof
-- Pr denotes Nat.Prime. pc2 and pc3 use the square and cube bounds.
-- ltB lifts a Boolean comparison. acP and aoP build the proofs for lists.

open Polynomial

lemma nbeq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]
lemma nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]
lemma nblt_true {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]
lemma nblt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, nblt_true]

-- ### 1. Homogeneous cyclotomic product identity and divisor-table verifier

def evalHom (P : ℤ[X]) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i * y ^ (P.natDegree - i)

lemma evalHom_cast_rat (P : ℤ[X]) (x y : ℤ) (hy : (y : ℚ) ≠ 0) :
    (evalHom P x y : ℚ) = (y : ℚ) ^ P.natDegree * Polynomial.aeval ((x : ℚ) / (y : ℚ)) P := by
  unfold evalHom
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (y : ℚ) ^ P.natDegree = (y : ℚ) ^ i * (y : ℚ) ^ (P.natDegree - i) := by
    rw [← pow_add, add_tsub_cancel_of_le hle]
  rw [div_pow, hsplit]
  have hyi : (y : ℚ) ^ i ≠ 0 := pow_ne_zero i hy
  simp only [eq_intCast]
  field_simp [hyi]

lemma evalHom_mul {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (P * Q) x y = evalHom P x y * evalHom Q x y := by
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, evalHom_cast_rat _ _ _ hyq, evalHom_cast_rat _ _ _ hyq,
    evalHom_cast_rat _ _ _ hyq, map_mul, hP.natDegree_mul hQ, pow_add]
  ring

lemma evalHom_prod {s : Finset ℕ} {f : ℕ → ℤ[X]}
    (hf : ∀ d ∈ s, (f d).Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (∏ d ∈ s, f d) x y = ∏ d ∈ s, evalHom (f d) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalHom]
  | insert a s ha ih =>
    have hfa : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ d ∈ s, (f d).Monic := fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have hprod : (∏ d ∈ s, f d).Monic := Polynomial.monic_prod_of_monic s f hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalHom_mul hfa hprod hy, ih hfs]

lemma evalHom_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (X ^ n - 1 : ℤ[X]) x y = x ^ n - y ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [evalHom_cast_rat _ _ _ hyq]
  have hdeg : (X ^ n - 1 : ℤ[X]).natDegree = n := by
    have := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
    simpa [hn0] using this
  rw [hdeg, map_sub, map_pow, aeval_X, map_one, div_pow]
  have hyn : (y : ℚ) ^ n ≠ 0 := pow_ne_zero n hyq
  push_cast
  field_simp [hyn]

lemma prod_homCyclotomic_eq {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : 2 ≤ b) :
    ∏ d ∈ n.divisors, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      (b : ℤ) ^ n - ((b - 1 : ℕ) : ℤ) ^ n := by
  have hy : ((b - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hmon : ∀ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).Monic :=
    fun d _ => Polynomial.cyclotomic.monic d ℤ
  have hprod : ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  have hev : ∀ d, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      evalHom (Polynomial.cyclotomic d ℤ) (b : ℤ) ((b - 1 : ℕ) : ℤ) := fun _ => rfl
  simp_rw [hev]
  rw [← evalHom_prod hmon hy, hprod, evalHom_X_pow_sub_one hn hy]

def lookupVal : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, d => if Nat.beq k d then v else lookupVal rest d

def prodDivList (tbl : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (k, v) :: rest =>
    if Nat.beq (Nat.mod d k) 0 then Nat.mul v (prodDivList tbl d rest)
    else prodDivList tbl d rest

def checkDivTbl (n b : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  let rec hasAll : ℕ → Bool
    | 0 => true
    | k + 1 =>
      let ok := if Nat.beq (Nat.mod n (k + 1)) 0 then Nat.blt 0 (lookupVal tbl (k + 1)) else true
      ok && hasAll k
  let rec checkEq : List (ℕ × ℕ) → Bool
    | [] => true
    | (d, v) :: rest =>
      Nat.blt 0 d && Nat.blt 0 v &&
      Nat.beq (prodDivList tbl d tbl) (Nat.sub (Nat.pow b d) (Nat.pow (Nat.sub b 1) d)) &&
      checkEq rest
  let rec noDup : List (ℕ × ℕ) → ℕ → Bool
    | [], _ => true
    | (d, _) :: rest, prev => Nat.blt prev d && noDup rest d
  noDup tbl 0 && hasAll n && checkEq tbl

lemma lookupVal_mem {tbl : List (ℕ × ℕ)} {d : ℕ} (h : 0 < lookupVal tbl d) :
    (d, lookupVal tbl d) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupVal] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupVal at h ⊢
    by_cases hkd : k = d
    · subst hkd; simp
    · have hbeq : Nat.beq k d = false := nbeq_false.mpr hkd
      rw [hbeq] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

lemma checkDivTbl_noDup_strict : ∀ (tbl : List (ℕ × ℕ)) (prev : ℕ),
    checkDivTbl.noDup tbl prev = true →
    (∀ p ∈ tbl, prev < p.1) ∧ (tbl.map Prod.fst).Nodup := by
  intro tbl
  induction tbl with
  | nil => intro prev _; exact ⟨by simp, List.nodup_nil⟩
  | cons hd tl ih =>
    intro prev h
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.noDup at h
    simp only [Bool.and_eq_true, nblt_true] at h
    obtain ⟨hgt, htl⟩ := h
    obtain ⟨hall, hnd⟩ := ih d htl
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hgt
      · exact lt_trans hgt (hall p hmem)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      exact lt_irrefl _ (hall p hp)

lemma lookupVal_of_mem_nodup {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    {d v : ℕ} (hmem : (d, v) ∈ tbl) : lookupVal tbl d = v := by
  induction tbl with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold lookupVal
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : k ≠ d := by
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      rw [nbeq_false.mpr hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htl

lemma checkDivTbl_hasAll {n : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ m, checkDivTbl.hasAll n tbl m = true →
      ∀ k, 1 ≤ k → k ≤ m → k ∣ n → 0 < lookupVal tbl k := by
  intro m
  induction m with
  | zero => intro _ k hk1 hk0; omega
  | succ m ih =>
    intro h k hk1 hkm hdiv
    unfold checkDivTbl.hasAll at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · have hmod : Nat.beq (Nat.mod n (m + 1)) 0 = true :=
        nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hdiv)
      have h1 := h.1
      rw [hmod] at h1
      simpa [nblt_true] using h1
    · exact ih h.2 k hk1 (Nat.lt_succ_iff.mp hlt) hdiv

lemma checkDivTbl_checkEq {b : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ L, checkDivTbl.checkEq b tbl L = true →
      ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2 ∧
        prodDivList tbl p.1 tbl = b ^ p.1 - (b - 1) ^ p.1 := by
  intro L
  induction L with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.checkEq at h
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at h
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 p htl

lemma prodDivList_eq_finset_prod {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hpos : ∀ p ∈ tbl, 0 < p.1) (d : ℕ) (hd_pos : 0 < d)
    (hcov : ∀ k, k ∣ d → 0 < lookupVal tbl k) :
    prodDivList tbl d tbl = ∏ k ∈ d.divisors, lookupVal tbl k := by
  have hgen : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
      (∀ p ∈ L, 0 < p.1) → (∀ p ∈ L, lookupVal tbl p.1 = p.2) →
      prodDivList tbl d L = ∏ k ∈ (L.map Prod.fst).toFinset.filter (· ∣ d), lookupVal tbl k := by
    intro L
    induction L with
    | nil => intro _ _ _; simp [prodDivList]
    | cons hd tl ih =>
      intro hndL hposL hluL
      rcases hd with ⟨k, v⟩
      rw [List.map_cons, List.nodup_cons] at hndL
      have hpos_tl : ∀ p ∈ tl, 0 < p.1 := fun p hp => hposL p (List.mem_cons_of_mem _ hp)
      have hlu_tl : ∀ p ∈ tl, lookupVal tbl p.1 = p.2 := fun p hp => hluL p (List.mem_cons_of_mem _ hp)
      have hih := ih hndL.2 hpos_tl hlu_tl
      have hk_notmem : k ∉ (tl.map Prod.fst).toFinset := by
        simpa [List.mem_toFinset] using hndL.1
      unfold prodDivList
      by_cases hkd : k ∣ d
      · have hmod : Nat.beq (Nat.mod d k) 0 = true :=
          nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hkd)
        rw [hmod]
        simp only [↓reduceIte, List.map_cons, List.toFinset_cons, Finset.filter_insert, hkd]
        rw [Finset.prod_insert (by simp [hk_notmem]), hluL (k, v) (List.mem_cons_self ..), ← hih]
        rfl
      · have hmod : Nat.beq (Nat.mod d k) 0 = false :=
          nbeq_false.mpr fun hz => hkd (Nat.dvd_of_mod_eq_zero hz)
        rw [hmod]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons,
          Finset.filter_insert, hkd]
        exact hih
  rw [hgen tbl hnd hpos (fun p hp => lookupVal_of_mem_nodup hnd hp)]
  congr 1
  ext k
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hkd⟩
    exact ⟨hkd, hd_pos.ne'⟩
  · rintro ⟨hkd, _⟩
    have hmem := lookupVal_mem (hcov k hkd)
    exact ⟨⟨(k, lookupVal tbl k), hmem, rfl⟩, hkd⟩

lemma homCyclotomic_eq_of_checkDivTbl {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    {tbl : List (ℕ × ℕ)} (hchk : checkDivTbl n b tbl = true) :
    OMA.S_oeis_a250201.homCyclotomic n (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl n : ℤ) := by
  unfold checkDivTbl at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hnd0, hall⟩, heq⟩ := hchk
  obtain ⟨hpos_tbl, hnd⟩ := checkDivTbl_noDup_strict tbl 0 hnd0
  have hcov_n : ∀ k, k ∣ n → 0 < lookupVal tbl k := by
    intro k hkn
    have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn (by omega)
    have hkn_le : k ≤ n := Nat.le_of_dvd (by omega) hkn
    exact checkDivTbl_hasAll n hall k hk1 hkn_le hkn
  have hmain : ∀ d, d ∣ n →
      OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl d : ℤ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdn
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hcov_d : ∀ k, k ∣ d → 0 < lookupVal tbl k := fun k hkd => hcov_n k (dvd_trans hkd hdn)
      have hd_mem : (d, lookupVal tbl d) ∈ tbl := lookupVal_mem (hcov_n d hdn)
      have hprod_nat : ∏ k ∈ d.divisors, lookupVal tbl k = b ^ d - (b - 1) ^ d := by
        rw [← prodDivList_eq_finset_prod hnd hpos_tbl d hd_pos hcov_d]
        exact (checkDivTbl_checkEq tbl heq (d, lookupVal tbl d) hd_mem).2.2
      have hle_pow : (b - 1) ^ d ≤ b ^ d := Nat.pow_le_pow_left (Nat.sub_le b 1) d
      have hprod_int : (∏ k ∈ d.divisors, (lookupVal tbl k : ℤ)) =
          (b : ℤ) ^ d - ((b - 1 : ℕ) : ℤ) ^ d := by
        rw [← Nat.cast_prod, hprod_nat, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
      have hcyc_prod := prod_homCyclotomic_eq hd_pos hb
      have hsplit : d.divisors = insert d d.properDivisors := by
        ext k
        simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hkd, _⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hd_pos hkd) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hkd, hlt⟩
        · rintro (rfl | ⟨hkd, _⟩)
          · exact ⟨dvd_rfl, hd_pos.ne'⟩
          · exact ⟨hkd, hd_pos.ne'⟩
      have hd_not_prop : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
      rw [hsplit, Finset.prod_insert hd_not_prop] at hcyc_prod hprod_int
      have hprop_eq : ∏ k ∈ d.properDivisors,
            OMA.S_oeis_a250201.homCyclotomic k (b : ℤ) ((b - 1 : ℕ) : ℤ) =
          ∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact ih k hk.2 (dvd_trans hk.1 hdn)
      rw [hprop_eq] at hcyc_prod
      have hprop_ne : (∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact Int.ofNat_ne_zero.mpr (hcov_d k hk.1).ne'
      exact mul_right_cancel₀ hprop_ne (hcyc_prod.trans hprod_int.symm)
  exact hmain n dvd_rfl

-- ### 2. Small trial-division primality (`N < 10000`)

def trialOdd (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt N (Nat.mul d d) then true
    else if Nat.beq (Nat.mod N d) 0 then false
    else trialOdd N fuel (Nat.add d 2)

def isSmallPrime (N : ℕ) : Bool :=
  if Nat.beq N 2 then true
  else if Nat.blt N 2 then false
  else if Nat.beq (Nat.mod N 2) 0 then false
  else trialOdd N 60 3

lemma trialOdd_spec (N : ℕ) : ∀ fuel d,
    Odd d → 3 ≤ d → trialOdd N fuel d = true →
    ∀ k, d ≤ k → k * k ≤ N → Odd k → ¬ k ∣ N := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; simp [trialOdd] at h
  | succ fuel ih =>
    intro d hodd hd3 h k hdk hkN hkodd hkdvd
    unfold trialOdd at h
    by_cases hstop : N < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hb1 : Nat.blt N (Nat.mul d d) = false := nblt_false.mpr hstop
      rw [hb1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd0 : Nat.mod N d = 0
      · have hb2 : Nat.beq (Nat.mod N d) 0 = true := nbeq_true.mpr hd0
        rw [hb2] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N d) 0 = false := nbeq_false.mpr hd0
        rw [hb2] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact hd0 (Nat.mod_eq_zero_of_dvd hkdvd)
        · have hstep : d + 2 ≤ k := by
            rcases hodd with ⟨a, rfl⟩
            rcases hkodd with ⟨b, rfl⟩
            omega
          exact ih (d + 2) (by rcases hodd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩)
            (by omega) h k hstep hkN hkodd hkdvd

lemma smP {N : ℕ} (h : isSmallPrime N = true) : Nat.Prime N := by
  unfold isSmallPrime at h
  by_cases h2 : N = 2
  · subst h2; exact Nat.prime_two
  · rw [nbeq_false.mpr h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt2 : N < 2
    · have : Nat.blt N 2 = true := nblt_true.mpr hlt2
      rw [this] at h; simp at h
    · have hb1 : Nat.blt N 2 = false := nblt_false.mpr hlt2
      rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : N % 2 = 0
      · have : Nat.beq (Nat.mod N 2) 0 = true := nbeq_true.mpr heven
        rw [this] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N 2) 0 = false := nbeq_false.mpr heven
        rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt hkdiv => ?_⟩
        -- Use minFac of N, which is ≤ √N!
        have hmin_prime : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
        have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
        have hmin_sq : N.minFac * N.minFac ≤ N := by
          have hcomp : ¬ Nat.Prime N := fun hp => by
            rcases hp.eq_one_or_self_of_dvd k hkdiv with rfl | rfl <;> omega
          have := Nat.minFac_sq_le_self (by omega) hcomp
          simpa [sq] using this
        have hmin_ne2 : N.minFac ≠ 2 := by
          intro hm2; rw [hm2] at hmin_dvd; exact heven (Nat.mod_eq_zero_of_dvd hmin_dvd)
        have hmin_odd : Odd N.minFac := hmin_prime.odd_of_ne_two hmin_ne2
        have hmin_ge3 : 3 ≤ N.minFac := by have := hmin_prime.two_le; omega
        exact trialOdd_spec N 60 3 ⟨1, rfl⟩ le_rfl h N.minFac hmin_ge3 hmin_sq hmin_odd hmin_dvd

-- ### 3. Base-256 pure `Nat` modular exponentiation and Pocklington `N - 1`

def powMod256 (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.mod 1 m
  | fuel + 1, e =>
    Nat.mod (Nat.mul (Nat.pow (powMod256 m a fuel (Nat.div e 256)) 256) (Nat.pow a (Nat.mod e 256))) m

def div256Zero : ℕ → ℕ → Bool
  | 0, e => Nat.beq e 0
  | fuel + 1, e => div256Zero fuel (Nat.div e 256)

lemma powMod256_zmod {m p a : ℕ} (hp : p ∣ m) (hm : 1 < m) :
    ∀ fuel e, div256Zero fuel e = true →
      ((powMod256 m a fuel e : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    unfold div256Zero at he
    have he0 : e = 0 := nbeq_true.mp he
    subst he0
    unfold powMod256
    change ((1 % m : ℕ) : ZMod p) = (a : ZMod p) ^ 0
    rw [Nat.mod_eq_of_lt hm]
    simp
  | succ fuel ih =>
    intro e he
    unfold div256Zero at he
    have hih := ih (e / 256) he
    unfold powMod256
    have hmod_cast : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
      have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
      have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hp, zero_mul, add_zero] at h2
      exact h2
    rw [hmod_cast]
    change (((powMod256 m a fuel (e / 256)) ^ 256 * a ^ (e % 256) : ℕ) : ZMod p) = (a : ZMod p) ^ e
    push_cast
    rw [hih, ← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod e 256]

lemma coprime_of_mul_mod_one {x inv m p : ℕ} (hp_prime : Nat.Prime p) (hpm : p ∣ m)
    (hmul : (x * inv) % m = 1) : ¬ p ∣ x := by
  intro hpx
  have h1 : p ∣ (x * inv) % m := by
    have hdiv : p ∣ x * inv := dvd_mul_of_dvd_left hpx inv
    have hmod := Nat.dvd_sub (hdiv) (dvd_mul_of_dvd_left hpm (x * inv / m))
    rwa [← Nat.mod_eq_sub_mul_div] at hmod
  rw [hmul] at h1
  exact hp_prime.not_dvd_one h1

-- Pocklington factor witness: `(q, e, a, inv)` where `inv` is inverse of `a^((N-1)/q) + N - 1 mod N`
def checkPockList (N fuel : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.sub N 1) accF) 0
  | (q, e, a, inv) :: rest, prevQ, accF =>
    Nat.blt prevQ q && Nat.blt 0 e &&
    Nat.beq (powMod256 N a fuel (Nat.sub N 1)) 1 &&
    let x := powMod256 N a fuel (Nat.div (Nat.sub N 1) q)
    Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add x N) 1) inv) N) 1 &&
    checkPockList N fuel rest q (Nat.mul accF (Nat.pow q e))

def prodFList : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (q, e, _, _) :: rest, acc => prodFList rest (Nat.mul acc (Nat.pow q e))

lemma pock_prime_power_dvd {N p q e a inv fuel : ℕ}
    (hN1 : 1 < N) (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hq_prime : Nat.Prime q) (_he_pos : 0 < e) (hqe_dvd : q ^ e ∣ N - 1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hf1 : powMod256 N a fuel (N - 1) = 1)
    (hinv : ((powMod256 N a fuel ((N - 1) / q) + N - 1) * inv) % N = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hfuel_q : div256Zero fuel ((N - 1) / q) = true := by
    have hmono : ∀ f x y, x ≤ y → div256Zero f y = true → div256Zero f x = true := by
      intro f
      induction f with
      | zero =>
        intro x y hxy hy
        unfold div256Zero at hy ⊢
        have hy0 : y = 0 := nbeq_true.mp hy
        exact nbeq_true.mpr (by omega)
      | succ f ih =>
        intro x y hxy hy
        exact ih (x / 256) (y / 256) (Nat.div_le_div_right hxy) hy
    exact hmono fuel _ _ (Nat.div_le_self _ _) hfuel
  have ha_pow : (a : ZMod p) ^ (N - 1) = 1 := by
    rw [← powMod256_zmod hpN hN1 fuel (N - 1) hfuel, hf1]; simp
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_pow
    exact zero_ne_one ha_pow
  have ha_q_ne1 : (a : ZMod p) ^ ((N - 1) / q) ≠ 1 := by
    intro h1
    rw [← powMod256_zmod hpN hN1 fuel ((N - 1) / q) hfuel_q] at h1
    set x := powMod256 N a fuel ((N - 1) / q)
    have hdiv_x : p ∣ x + N - 1 := by
      have hcast : ((x + N - 1 : ℕ) : ZMod p) = 0 := by
        have hle : 1 ≤ x + N := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, h1, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
        ring
      exact (ZMod.natCast_eq_zero_iff (x + N - 1) p).mp hcast
    exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv_x
  have hord_dvd_N1 : orderOf (a : ZMod p) ∣ N - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hord_ndvd : ¬ orderOf (a : ZMod p) ∣ (N - 1) / q := fun h =>
    ha_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_dvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hqe_dvd_ord : q ^ e ∣ orderOf (a : ZMod p) := by
    rcases hord_dvd_N1 with ⟨k, hk⟩
    have hq_ndvd_k : ¬ q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have : (orderOf (a : ZMod p) * (q * m)) / q = orderOf (a : ZMod p) * m := by
        rw [show orderOf (a : ZMod p) * (q * m) = (orderOf (a : ZMod p) * m) * q by ring,
          Nat.mul_div_cancel _ hq_pos]
      rw [hk, this]
    have hcop : Nat.Coprime (q ^ e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  exact dvd_trans hqe_dvd_ord hord_dvd_p1

lemma checkPockList_dvd_pred {N fuel : ℕ} (hN1 : 1 < N)
    (hfuel : div256Zero fuel (N - 1) = true) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (prevQ accF : ℕ),
      (∀ t ∈ L, Nat.Prime t.1) →
      (∀ p, Nat.Prime p → p ∣ N → accF ∣ p - 1) →
      (∀ q, q ∈ L.map Prod.fst → Nat.Coprime accF q) →
      checkPockList N fuel L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N → prodFList L accF ∣ p - 1 := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons hd tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    rcases hd with ⟨q, e, a, inv⟩
    unfold checkPockList at hchk
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
    obtain ⟨⟨⟨hprevq, hepos⟩, hf1⟩, hinv, hrest⟩ := hchk
    have hq_prime : Nat.Prime q := hprimes (q, e, a, inv) (List.mem_cons_self ..)
    have hF_dvd : prodFList tl (accF * q ^ e) ∣ N - 1 := by
      have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc
          unfold checkPockList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true] at hc
          exact ih' q' (af * q' ^ e') hc.2.2
      exact hfin tl q (accF * q ^ e) hrest
    have hmul_dvd : accF * q ^ e ∣ prodFList tl (accF * q ^ e) := by
      have hbase : ∀ L' af, af ∣ prodFList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' =>
          intro af
          rcases x with ⟨q', e', a', inv'⟩
          exact dvd_trans (dvd_mul_right af (q' ^ e')) (ih' _)
      exact hbase tl (accF * q ^ e)
    have hqe_dvd_N1 : q ^ e ∣ N - 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hqe_dvd_p1 : ∀ r, Nat.Prime r → r ∣ N → q ^ e ∣ r - 1 := fun r hr hrN =>
      pock_prime_power_dvd hN1 hr hrN hq_prime hepos hqe_dvd_N1 hfuel hf1 hinv
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N → accF * q ^ e ∣ r - 1 := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF q := hcop q (by simp)
      exact (hcop_q.pow_right e).mul_dvd_of_dvd_of_dvd (hacc r hr hrN) (hqe_dvd_p1 r hr hrN)
    have hlt_tl : ∀ t ∈ tl, q < t.1 := by
      have hinc : ∀ L' pq af, checkPockList N fuel L' pq af = true → ∀ t ∈ L', pq < t.1 := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1.1
          · exact lt_trans hc.1.1.1 (ih' q' _ hc.2.2 t hxs)
      exact hinc tl q (accF * q ^ e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map Prod.fst → Nat.Coprime (accF * q ^ e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.1 := hcop t.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
      have ht_prime : Nat.Prime t.1 := hprimes t (List.mem_cons_of_mem _ ht)
      have hne : q ≠ t.1 := (hlt_tl t ht).ne
      have h2 : Nat.Coprime (q ^ e) t.1 :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr hne).pow_left e
      exact h1.mul_left h2
    exact ih q (accF * q ^ e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 4. Quadratic ring `(ZMod p)[√d]` and generalized Morrison `N + 1`

structure Quad (p d : ℕ) where
  re : ZMod p
  im : ZMod p

lemma Quad.ext {p d : ℕ} {x y : Quad p d} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only [Quad.mk.injEq]; exact ⟨h1, h2⟩

private instance instCommRingQuad (p d : ℕ) : CommRing (Quad p d) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.re, -a.im⟩
  mul a b := ⟨a.re * b.re + (d : ZMod p) * a.im * b.im, a.re * b.im + a.im * b.re⟩
  one := ⟨1, 0⟩
  nsmul n a := ⟨n • a.re, n • a.im⟩
  zsmul n a := ⟨n • a.re, n • a.im⟩
  add_assoc a b c := Quad.ext (add_assoc ..) (add_assoc ..)
  zero_add a := Quad.ext (zero_add _) (zero_add _)
  add_zero a := Quad.ext (add_zero _) (add_zero _)
  add_comm a b := Quad.ext (add_comm ..) (add_comm ..)
  neg_add_cancel a := Quad.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero a := Quad.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := Quad.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := Quad.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Quad.ext
    (by change ((n : ℤ) + 1) • a.re = (n : ℤ) • a.re + a.re; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.im = (n : ℤ) • a.im + a.im; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := Quad.ext
    (by change Int.negSucc n • a.re = -((n.succ : ℤ) • a.re); rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • a.im = -((n.succ : ℤ) • a.im); rw [negSucc_zsmul, natCast_zsmul])
  mul_assoc a b c := Quad.ext
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.re + ↑d * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + ↑d * b.im * c.im) + ↑d * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + ↑d * b.im * c.im); ring)
  one_mul a := Quad.ext
    (by change 1 * a.re + ↑d * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := Quad.ext
    (by change a.re * 1 + ↑d * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := Quad.ext
    (by change a.re * b.re + ↑d * a.im * b.im = b.re * a.re + ↑d * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  left_distrib a b c := Quad.ext
    (by change a.re * (b.re + c.re) + ↑d * a.im * (b.im + c.im) =
          (a.re * b.re + ↑d * a.im * b.im) + (a.re * c.re + ↑d * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := Quad.ext
    (by change (a.re + b.re) * c.re + ↑d * (a.im + b.im) * c.im =
          (a.re * c.re + ↑d * a.im * c.im) + (b.re * c.re + ↑d * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := Quad.ext
    (by change 0 * a.re + ↑d * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := Quad.ext
    (by change a.re * 0 + ↑d * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)

lemma quad_add_re {p d : ℕ} (a b : Quad p d) : (a + b).re = a.re + b.re := rfl
lemma quad_add_im {p d : ℕ} (a b : Quad p d) : (a + b).im = a.im + b.im := rfl
lemma quad_mul_re {p d : ℕ} (a b : Quad p d) :
    (a * b).re = a.re * b.re + (d : ZMod p) * a.im * b.im := rfl
lemma quad_mul_im {p d : ℕ} (a b : Quad p d) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
lemma quad_zero_re {p d : ℕ} : (0 : Quad p d).re = 0 := rfl
lemma quad_zero_im {p d : ℕ} : (0 : Quad p d).im = 0 := rfl
lemma quad_one_re {p d : ℕ} : (1 : Quad p d).re = 1 := rfl
lemma quad_one_im {p d : ℕ} : (1 : Quad p d).im = 0 := rfl

lemma quad_natCast (p d n : ℕ) : ((n : Quad p d)) = ⟨(n : ZMod p), 0⟩ := by
  induction n with
  | zero => exact Quad.ext (by simp [quad_zero_re]) (by simp [quad_zero_im])
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    exact Quad.ext (by simp only [quad_add_re, quad_one_re, Nat.cast_add, Nat.cast_one])
      (by simp only [quad_add_im, quad_one_im, add_zero])

private instance instCharPQuad (p d : ℕ) : CharP (Quad p d) p where
  cast_eq_zero_iff n := by
    rw [quad_natCast]
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg Quad.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      exact Quad.ext ((ZMod.natCast_eq_zero_iff n p).mpr h) rfl

lemma quad_pow_odd_im {p d : ℕ} (v : ZMod p) :
    ∀ k : ℕ, (⟨0, v⟩ : Quad p d) ^ (2 * k + 1) = ⟨0, v ^ (2 * k + 1) * (d : ZMod p) ^ k⟩ := by
  intro k
  induction k with
  | zero =>
    apply Quad.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, sq]
    apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring

lemma quad_pow_pred_or_succ_eq_one {p d : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (hd0 : (d : ZMod p) ≠ 0) (u v : ZMod p) (hnorm : u ^ 2 - (d : ZMod p) * v ^ 2 = 1) :
    (IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p - 1) = 1) ∧
    (¬ IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p + 1) = 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdiv
    have := hp_prime.two_le
    omega
  constructor
  · rintro ⟨s, hs⟩
    have hs2 : s ^ 2 = (d : ZMod p) := by simpa [sq] using hs.symm
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hs2; exact hd0 hs2.symm
    let φ : Quad p d →+* ZMod p × ZMod p :=
      { toFun := fun x => (x.re + x.im * s, x.re - x.im * s)
        map_one' := by simp [quad_one_re, quad_one_im]
        map_mul' := fun a b => by
          ext <;> simp only [quad_mul_re, quad_mul_im, Prod.fst_mul, Prod.snd_mul]
          · calc (a.re * b.re + ↑d * a.im * b.im) + (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) + (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re + a.im * s) * (b.re + b.im * s) := by ring
          · calc (a.re * b.re + ↑d * a.im * b.im) - (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) - (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re - a.im * s) * (b.re - b.im * s) := by ring
        map_zero' := by simp [quad_zero_re, quad_zero_im]
        map_add' := fun a b => by
          ext <;> simp only [quad_add_re, quad_add_im, Prod.fst_add, Prod.snd_add] <;> ring }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : a.re + a.im * s = b.re + b.im * s := congrArg Prod.fst hab
      have h2 : a.re - a.im * s = b.re - b.im * s := congrArg Prod.snd hab
      have hre2 : (2 : ZMod p) * a.re = 2 * b.re := by linear_combination h1 + h2
      have him2 : (2 : ZMod p) * s * a.im = 2 * s * b.im := by linear_combination h1 - h2
      exact Quad.ext (mul_left_cancel₀ h2_ne0 hre2) (mul_left_cancel₀ (mul_ne_zero h2_ne0 hs0) him2)
    have hprod1 : (u + v * s) * (u - v * s) = 1 := by
      calc (u + v * s) * (u - v * s) = u ^ 2 - s ^ 2 * v ^ 2 := by ring
        _ = u ^ 2 - (d : ZMod p) * v ^ 2 := by rw [hs2]
        _ = 1 := hnorm
    have hu1 : u + v * s ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
    have hu2 : u - v * s ≠ 0 := right_ne_zero_of_mul_eq_one hprod1
    apply hφ_inj
    rw [map_pow, map_one]
    ext
    · exact ZMod.pow_card_sub_one_eq_one hu1
    · exact ZMod.pow_card_sub_one_eq_one hu2
  · intro hnsq
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have hdiv2 : 2 * (p / 2) + 1 = p := by rcases hp_odd with ⟨k, rfl⟩; omega
    have hleg : (d : ZMod p) ^ (p / 2) = -1 := by
      have h1 : (legendreSym p (d : ℤ) : ZMod p) = ((d : ℤ) : ZMod p) ^ (p / 2) :=
        legendreSym.eq_pow p (d : ℤ)
      have h2 : legendreSym p (d : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa using hnsq
      rw [h2] at h1
      simpa using h1.symm
    have hsplit : (⟨u, v⟩ : Quad p d) = ⟨u, 0⟩ + ⟨0, v⟩ :=
      Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    have hfrob : (⟨u, v⟩ : Quad p d) ^ p = ⟨u, -v⟩ := by
      rw [hsplit, add_pow_char]
      have hu_p : (⟨u, 0⟩ : Quad p d) ^ p = ⟨u, 0⟩ := by
        have hpow : ∀ n : ℕ, (⟨u, 0⟩ : Quad p d) ^ n = ⟨u ^ n, 0⟩ := fun n => by
          induction n with
          | zero => exact Quad.ext (by simp [quad_one_re]) (by simp [quad_one_im])
          | succ n ih => rw [pow_succ, ih]; apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring
        rw [hpow p, ZMod.pow_card]
      have hv_p : (⟨0, v⟩ : Quad p d) ^ p = ⟨0, -v⟩ := by
        have hv_p' := quad_pow_odd_im (p := p) (d := d) v (p / 2)
        rw [hdiv2, ZMod.pow_card, hleg] at hv_p'
        simpa using hv_p'
      rw [hu_p, hv_p]
      exact Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    rw [pow_succ, hfrob]
    apply Quad.ext
    · simp only [quad_mul_re, quad_one_re]
      linear_combination hnorm
    · simp only [quad_mul_im, quad_one_im]
      ring

-- Checkpointed 16-bit quadratic-ring exponentiation
def qMul (d m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.add (Nat.mul a.1 b.1) (Nat.mul d (Nat.mul a.2 b.2))) m,
   Nat.mod (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1)) m)

def qPowBits (d m : ℕ) (base : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, cur => cur
  | fuel + 1, e, cur =>
    let r := qPowBits d m base fuel (Nat.div e 2) cur
    let sq := qMul d m r r
    match Nat.mod e 2 with
    | 0 => sq
    | _ => qMul d m sq base

-- Rebuild the intermediate pairs with exactly the same chunk evaluator used by checkQPow.
def replay (d m u v : ℕ) : List ℕ → ℕ × ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | c :: cs, p =>
    let r := qPowBits d m (u,v) 16 c p
    (c,r.1,r.2) :: replay d m u v cs r

def checkQPow (d m : ℕ) (base : ℕ × ℕ) (E : ℕ) (target : ℕ × ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ × ℕ → ℕ → Bool
  | [], cur, accE => Nat.beq accE E && Nat.beq cur.1 target.1 && Nat.beq cur.2 target.2
  | (chunk, nx, ny) :: rest, cur, accE =>
    if Nat.blt chunk 65536 then
      let r := qPowBits d m base 16 chunk cur
      if Nat.beq r.1 nx && Nat.beq r.2 ny then
        checkQPow d m base E target rest (nx, ny) (Nat.add (Nat.mul accE 65536) chunk)
      else false
    else false

def qd (p d : ℕ) (x : ℕ × ℕ) : Quad p d := ⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩

lemma toQuad_qMul {m p d : ℕ} (hpm : p ∣ m) (a b : ℕ × ℕ) :
    qd p d (qMul d m a b) = qd p d a * qd p d b := by
  have hmod : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
    have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
    have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_mul, add_zero] at h2
    exact h2
  apply Quad.ext
  · simp only [qd, qMul, quad_mul_re]
    rw [hmod]
    change ((a.1 * b.1 + d * (a.2 * b.2) : ℕ) : ZMod p) = _
    push_cast; ring
  · simp only [qd, qMul, quad_mul_im]
    rw [hmod]
    change ((a.1 * b.2 + a.2 * b.1 : ℕ) : ZMod p) = _
    push_cast; ring

lemma toQuad_qPowBits {m p d : ℕ} (hpm : p ∣ m) (base cur : ℕ × ℕ) :
    ∀ fuel e, e < 2 ^ fuel →
      qd p d (qPowBits d m base fuel e cur) =
        (qd p d cur) ^ (2 ^ fuel) * (qd p d base) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [qPowBits]
  | succ fuel ih =>
    intro e he
    have hdiv : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
      omega
    unfold qPowBits
    have hih := ih (e / 2) hdiv
    change qd p d (match e % 2 with
      | 0 => qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)
      | _ => qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
    rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
    · rw [hm0]
      change qd p d (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) = _
      rw [toQuad_qMul hpm, hih]
      calc (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) *
            (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2))
          = (qd p d cur ^ 2 ^ fuel * qd p d cur ^ 2 ^ fuel) *
            (qd p d base ^ (e / 2) * qd p d base ^ (e / 2)) := by ring
        _ = qd p d cur ^ (2 ^ (fuel + 1)) * qd p d base ^ e := by
            rw [← pow_add, ← pow_add, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 = e by omega]
    · rw [hm1]
      change qd p d (qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
      rw [toQuad_qMul hpm, toQuad_qMul hpm, hih]
      calc (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) *
            (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) * qd p d base
          = (qd p d cur ^ 2 ^ fuel * qd p d cur ^ 2 ^ fuel) *
            (qd p d base ^ (e / 2) * qd p d base ^ (e / 2) * qd p d base) := by ring
        _ = qd p d cur ^ (2 ^ (fuel + 1)) * qd p d base ^ e := by
            rw [← pow_add, ← pow_add, ← pow_succ, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 + 1 = e by omega]

lemma checkQPow_spec {m p d : ℕ} (hpm : p ∣ m) (base target : ℕ × ℕ) (E : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (cur : ℕ × ℕ) (accE : ℕ),
      qd p d cur = (qd p d base) ^ accE →
      checkQPow d m base E target steps cur accE = true →
      (qd p d base) ^ E = qd p d target := by
  intro steps
  induction steps with
  | nil =>
    intro cur accE hcur hchk
    unfold checkQPow at hchk
    simp only [Bool.and_eq_true, nbeq_true] at hchk
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hchk
    rw [← hcur]
    exact Quad.ext (by simp [qd, h1]) (by simp [qd, h2])
  | cons hd tl ih =>
    intro cur accE hcur hchk
    rcases hd with ⟨chunk, nx, ny⟩
    unfold checkQPow at hchk
    by_cases hlt : chunk < 65536
    · have hb1 : Nat.blt chunk 65536 = true := nblt_true.mpr hlt
      rw [hb1] at hchk; simp only [↓reduceIte] at hchk
      set r := qPowBits d m base 16 chunk cur
      by_cases hr : r.1 = nx ∧ r.2 = ny
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = true := by
          simp [hr.1, hr.2]
        rw [hb2] at hchk; simp only [↓reduceIte] at hchk
        have hnext : qd p d (nx, ny) = (qd p d base) ^ (accE * 65536 + chunk) := by
          have hr_eq : qd p d (nx, ny) = qd p d r := Quad.ext (by simp [qd, hr.1]) (by simp [qd, hr.2])
          rw [hr_eq, toQuad_qPowBits hpm base cur 16 chunk (by norm_num; exact hlt), hcur,
            ← pow_mul, ← pow_add]
          rfl
        exact ih (nx, ny) (accE * 65536 + chunk) hnext hchk
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = false := by
          cases h1 : Nat.beq r.1 nx <;> cases h2 : Nat.beq r.2 ny <;> simp_all
        rw [hb2] at hchk; simp at hchk
    · have hb1 : Nat.blt chunk 65536 = false := nblt_false.mpr hlt
      rw [hb1] at hchk; simp at hchk

-- Morrison witness for a single `(q, e)` with fixed `d` and `(u, v)`
-- Format: `(q, e, u, v, steps_full, rx, ry, steps_q, isY, inv)`
structure MorrItem where
  q : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  stepsFull : List (ℕ × ℕ × ℕ)
  rx : ℕ
  ry : ℕ
  stepsQ : List (ℕ × ℕ × ℕ)
  isY : Bool
  inv : ℕ

-- The two lists in a witness were written out as base-65536 chunks.
-- Recover their digits and the intermediate pairs using the existing step function.
def chunks : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, ds => ds
  | k+1, n, ds => chunks k (Nat.div n 65536) (Nat.mod n 65536 :: ds)

def entry (d m q e u v i j x y : ℕ) (b : Bool) (inv : ℕ) : MorrItem :=
  ⟨q, e, u, v, replay d m u v (chunks i (Nat.add m 1) []) (1,0), x, y,
   replay d m u v (chunks j (Nat.div (Nat.add m 1) q) []) (1,0), b, inv⟩

def checkMorrItem (N d : ℕ) (it : MorrItem) : Bool :=
  Nat.blt 0 it.e &&
  Nat.beq (Nat.mod (Nat.mul it.u it.u) N) (Nat.mod (Nat.add 1 (Nat.mul d (Nat.mul it.v it.v))) N) &&
  checkQPow d N (it.u, it.v) (Nat.add N 1) (1, 0) it.stepsFull (1, 0) 0 &&
  checkQPow d N (it.u, it.v) (Nat.div (Nat.add N 1) it.q) (it.rx, it.ry) it.stepsQ (1, 0) 0 &&
  (if it.isY then Nat.beq (Nat.mod (Nat.mul it.ry it.inv) N) 1
   else Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add it.rx N) 1) it.inv) N) 1)

def checkMorrList (N d : ℕ) : List MorrItem → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.add N 1) accF) 0
  | it :: rest, prevQ, accF =>
    Nat.blt prevQ it.q && checkMorrItem N d it &&
    checkMorrList N d rest it.q (Nat.mul accF (Nat.pow it.q it.e))

def prodMorrList : List MorrItem → ℕ → ℕ
  | [], acc => acc
  | it :: rest, acc => prodMorrList rest (Nat.mul acc (Nat.pow it.q it.e))

lemma morr_prime_power_dvd {N d invD p : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hinvD : (d * invD) % N = 1)
    {it : MorrItem} (hq_prime : Nat.Prime it.q) (hqe_dvd : it.q ^ it.e ∣ N + 1)
    (hchk : checkMorrItem N d it = true) :
    (IsSquare (d : ZMod p) → it.q ^ it.e ∣ p - 1) ∧
    (¬ IsSquare (d : ZMod p) → it.q ^ it.e ∣ p + 1) := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpN; have := Nat.mod_eq_zero_of_dvd hpN; omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0
    exact coprime_of_mul_mod_one hp_prime hpN hinvD ((ZMod.natCast_eq_zero_iff d p).mp h0)
  unfold checkMorrItem at hchk
  simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
  obtain ⟨⟨⟨⟨he_pos, hnorm_nat⟩, hfull⟩, hqpow⟩, hinv⟩ := hchk
  have hnorm : ((it.u : ZMod p)) ^ 2 - (d : ZMod p) * ((it.v : ZMod p)) ^ 2 = 1 := by
    have hmod_eq : ∀ x y : ℕ, x % N = y % N → (x : ZMod p) = (y : ZMod p) := fun x y h => by
      have hsub : ∀ z : ℕ, ((z % N : ℕ) : ZMod p) = (z : ZMod p) := fun z => by
        have h1 := Nat.mod_add_div z N
        have h2 : ((z % N + N * (z / N) : ℕ) : ZMod p) = (z : ZMod p) := by rw [h1]
        rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff N p).mpr hpN, zero_mul, add_zero] at h2
        exact h2
      rw [← hsub x, h, hsub y]
    have hcast := hmod_eq (it.u * it.u) (1 + d * (it.v * it.v)) hnorm_nat
    push_cast at hcast
    linear_combination hcast
  set α : Quad p d := qd p d (it.u, it.v)
  have h1_init : qd p d (1, 0) = α ^ 0 := Quad.ext (by simp [qd, quad_one_re]) (by simp [qd, quad_one_im])
  have hα_full : α ^ (N + 1) = 1 := by
    have h := checkQPow_spec hpN (it.u, it.v) (1, 0) (N + 1) it.stepsFull (1, 0) 0 h1_init hfull
    exact h.trans (Quad.ext (by simp [qd, quad_one_re]) (by simp [qd, quad_one_im]))
  have hα_q : α ^ ((N + 1) / it.q) = qd p d (it.rx, it.ry) :=
    checkQPow_spec hpN (it.u, it.v) (it.rx, it.ry) ((N + 1) / it.q) it.stepsQ (1, 0) 0 h1_init hqpow
  have hα_q_ne1 : α ^ ((N + 1) / it.q) ≠ 1 := by
    intro h1
    rw [hα_q] at h1
    cases hy_flag : it.isY
    · rw [hy_flag] at hinv
      simp only [Bool.false_eq_true, ↓reduceIte, nbeq_true] at hinv
      have hre : (it.rx : ZMod p) = 1 := congrArg Quad.re h1
      have hdiv : p ∣ it.rx + N - 1 := by
        have hcast : ((it.rx + N - 1 : ℕ) : ZMod p) = 0 := by
          have hle : 1 ≤ it.rx + N := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, hre, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
          ring
        exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
    · rw [hy_flag] at hinv
      simp only [↓reduceIte, nbeq_true] at hinv
      have him : (it.ry : ZMod p) = 0 := congrArg Quad.im h1
      have hdiv : p ∣ it.ry := (ZMod.natCast_eq_zero_iff _ p).mp him
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
  have hord_dvd : orderOf α ∣ N + 1 := orderOf_dvd_of_pow_eq_one hα_full
  have hord_ndvd : ¬ orderOf α ∣ (N + 1) / it.q := fun h =>
    hα_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hqe_dvd_ord : it.q ^ it.e ∣ orderOf α := by
    rcases hord_dvd with ⟨k, hk⟩
    have hq_ndvd_k : ¬ it.q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have : (orderOf α * (it.q * m)) / it.q = orderOf α * m := by
        rw [show orderOf α * (it.q * m) = (orderOf α * m) * it.q by ring,
          Nat.mul_div_cancel _ hq_prime.pos]
      rw [hk, this]
    have hcop : Nat.Coprime (it.q ^ it.e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left it.e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  obtain ⟨hsq, hnsq⟩ := quad_pow_pred_or_succ_eq_one hp2 hd0 (it.u : ZMod p) (it.v : ZMod p) hnorm
  exact ⟨fun hs => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hsq hs)),
    fun hns => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hnsq hns))⟩

lemma checkMorrList_dvd_pm {N d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hinvD : (d * invD) % N = 1) :
    ∀ (L : List MorrItem) (prevQ accF : ℕ),
      (∀ it ∈ L, Nat.Prime it.q) →
      (∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → accF ∣ p - 1) ∧ (¬ IsSquare (d : ZMod p) → accF ∣ p + 1)) →
      (∀ q, q ∈ L.map MorrItem.q → Nat.Coprime accF q) →
      checkMorrList N d L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → prodMorrList L accF ∣ p - 1) ∧
        (¬ IsSquare (d : ZMod p) → prodMorrList L accF ∣ p + 1) := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons it tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    unfold checkMorrList at hchk
    simp only [Bool.and_eq_true, nblt_true] at hchk
    obtain ⟨⟨hprevq, hit⟩, hrest⟩ := hchk
    have hq_prime : Nat.Prime it.q := hprimes it (List.mem_cons_self ..)
    have hF_dvd : prodMorrList tl (accF * it.q ^ it.e) ∣ N + 1 := by
      have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc; unfold checkMorrList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
          exact ih' x.q (af * x.q ^ x.e) hc.2
      exact hfin tl it.q (accF * it.q ^ it.e) hrest
    have hmul_dvd : accF * it.q ^ it.e ∣ prodMorrList tl (accF * it.q ^ it.e) := by
      have hbase : ∀ L' af, af ∣ prodMorrList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' => intro af; exact dvd_trans (dvd_mul_right af (x.q ^ x.e)) (ih' _)
      exact hbase tl (accF * it.q ^ it.e)
    have hqe_dvd_N1 : it.q ^ it.e ∣ N + 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N →
        (IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r - 1) ∧
        (¬ IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r + 1) := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF it.q := hcop it.q (by simp)
      obtain ⟨h1, h2⟩ := hacc r hr hrN
      obtain ⟨h3, h4⟩ := morr_prime_power_dvd hN_odd hN1 hr hrN hinvD hq_prime hqe_dvd_N1 hit
      exact ⟨fun hs => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h1 hs) (h3 hs),
        fun hns => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h2 hns) (h4 hns)⟩
    have hlt_tl : ∀ t ∈ tl, it.q < t.q := by
      have hinc : ∀ L' pq af, checkMorrList N d L' pq af = true → ∀ t ∈ L', pq < t.q := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht; unfold checkMorrList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1
          · exact lt_trans hc.1.1 (ih' x.q _ hc.2 t hxs)
      exact hinc tl it.q (accF * it.q ^ it.e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map MorrItem.q → Nat.Coprime (accF * it.q ^ it.e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.q := hcop t.q (by simp; right; exact ⟨t, ht, rfl⟩)
      have ht_prime : Nat.Prime t.q := hprimes t (List.mem_cons_of_mem _ ht)
      have h2 : Nat.Coprime (it.q ^ it.e) t.q :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr (hlt_tl t ht).ne).pow_left it.e
      exact h1.mul_left h2
    exact ih it.q (accF * it.q ^ it.e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 5. Four final primality deduction rules: Pocklington (sq/cube), Morrison (sq/cube), Combined

lemma not_sq_of_between {d t : ℕ} (h1 : t * t < d) (h2 : d < (t + 1) * (t + 1)) :
    ∀ k : ℕ, k * k ≠ d := by
  intro k hk
  by_cases hkt : k ≤ t
  · have : k * k ≤ t * t := Nat.mul_le_mul hkt hkt
    omega
  · have hge : t + 1 ≤ k := by omega
    have : (t + 1) * (t + 1) ≤ k * k := Nat.mul_le_mul hge hge
    omega

lemma dvd_pred_of_all_prime_dvd_pred {F : ℕ} :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1) → m % F = 1 % F := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · rfl
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases hpm with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have hkm : k < m := by
        have hp2 := hp.two_le
        nlinarith
      have hk_mod : k % F = 1 % F :=
        ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hp_mod : p % F = 1 % F := by
        have h1 : F ∣ p - 1 := hall p hp ⟨k, hk⟩
        rcases h1 with ⟨c, hc⟩
        have hp1 : 1 ≤ p := hp.one_le
        have hpeq : p = 1 + F * c := by omega
        rw [hpeq, Nat.add_mul_mod_self_left]
      rw [hk, Nat.mul_mod, hp_mod, hk_mod, ← Nat.mul_mod, one_mul]

lemma ltB {a b : ℕ} (h : Nat.blt a b = true) : a < b := nblt_true.mp h

lemma pc2 {N : ℕ} (F fuel : ℕ)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hprimes : ∀ t ∈ L, Nat.Prime t.1)
    (hN1 : 1 < N := by exact ltB rfl) (hF2 : N < F * F := by exact ltB rfl)
    (hF_eq : prodFList L 1 = F := by rfl)
    (hfuel : div256Zero fuel (N - 1) = true := by rfl)
    (hchk : checkPockList N fuel L 0 1 = true := by rfl) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hFp : F ∣ N.minFac - 1 := hdvd N.minFac hp (Nat.minFac_dvd N)
  have hle : F ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have : F * F ≤ N.minFac * N.minFac := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma pc3 {N : ℕ} (F fuel t : ℕ)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hprimes : ∀ x ∈ L, Nat.Prime x.1)
    (hN1 : 1 < N := by exact ltB rfl) (hF1 : 1 < F := by exact ltB rfl)
    (hF3 : N < F * F * F := by exact ltB rfl)
    (hF_eq : prodFList L 1 = F := by rfl)
    (hfuel : div256Zero fuel (N - 1) = true := by rfl)
    (hchk : checkPockList N fuel L 0 1 = true := by rfl)
    (hnsq : let R := (N-1)/F; let s := R/F; let r := R%F
            r*r < 4*s ∨ (t*t < r*r-4*s ∧ r*r-4*s < (t+1)*(t+1)) := by
      first | exact Or.inl (ltB rfl) | exact Or.inr ⟨ltB rfl,ltB rfl⟩) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  have hFN1 : F ∣ N - 1 := by
    have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; rcases x with ⟨q', e', a', inv'⟩
        unfold checkPockList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' q' (af * q' ^ e') hc.2.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpm : p ∣ N := Nat.minFac_dvd N
  rcases hpm with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod : F ∣ p - 1 := hdvd p hp ⟨q, hNq⟩
  have hq_mod : q % F = 1 % F :=
    dvd_pred_of_all_prime_dvd_pred q (by omega) fun r hr hrq =>
      hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p)
  rcases hp_mod with ⟨a, ha⟩
  have hp_eq : p = a * F + 1 := by
    have hp1 := hp.one_le
    rw [mul_comm] at ha; omega
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0; have : a = 0 := by omega
    rw [this, zero_mul, zero_add] at hp_eq; have := hp.two_le; omega
  set b := q / F
  have hq_eq : q = b * F + 1 := by
    have h1 := Nat.div_add_mod q F
    rw [hq_mod, Nat.mod_eq_of_lt hF1, mul_comm] at h1
    exact h1.symm
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0
    have hb_eq0 : b = 0 := Nat.lt_one_iff.mp hb0
    rw [hb_eq0, zero_mul, zero_add] at hq_eq; omega
  have hN_exp : N = a * b * F * F + (a + b) * F + 1 := by
    calc N = p * q := hNq
      _ = (a * F + 1) * (b * F + 1) := by rw [hp_eq, hq_eq]
      _ = a * b * F * F + (a + b) * F + 1 := by ring
  have hab_lt : a + b < F := by
    by_contra hge; push Not at hge
    have hab_mul : F - 1 ≤ a * b := by
      have h1 : a + b - 1 ≤ a * b := by
        zify [ha_pos, hb_pos, show 1 ≤ a + b by omega]
        nlinarith [show (0 : ℤ) ≤ (a - 1) * (b - 1) by nlinarith]
      omega
    have h1 : (F - 1) * F * F ≤ a * b * F * F :=
      Nat.mul_le_mul_right F (Nat.mul_le_mul_right F hab_mul)
    have h2 : F * F ≤ (a + b) * F := Nat.mul_le_mul_right F hge
    have hFsub : (F - 1) * F * F + F * F = F * F * F := by
      have hF1' : 1 ≤ F := by omega
      calc (F - 1) * F * F + F * F = ((F - 1) + 1) * F * F := by ring
        _ = F * F * F := by rw [Nat.sub_add_cancel hF1']
    omega
  have hR_eq : (N - 1) / F = a * b * F + (a + b) := by
    have hNsub : N - 1 = (a * b * F + (a + b)) * F := by
      rw [hN_exp]; simp only [Nat.add_sub_cancel]; ring
    rw [hNsub, Nat.mul_div_cancel _ (by omega)]
  have hs_eq : ((N - 1) / F) / F = a * b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hab_lt, zero_add]
  have hr_eq : ((N - 1) / F) % F = a + b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab_lt]
  dsimp only at hnsq
  rw [hs_eq, hr_eq] at hnsq
  have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hz : (4 * (a * b) : ℤ) ≤ ((a + b) * (a + b) : ℤ) := by nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hz
  rcases hnsq with hlt | ⟨h1, h2⟩
  · omega
  · have hdiff : ∀ x y : ℕ, (x + y) * (x + y) - 4 * (x * y) =
        (if y ≤ x then x - y else y - x) * (if y ≤ x then x - y else y - x) := fun x y => by
      have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
        have hz : (4 * (x * y) : ℤ) ≤ ((x + y) * (x + y) : ℤ) := by nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
        exact_mod_cast hz
      by_cases hyx : y ≤ x
      · rw [if_pos hyx]; zify [hyx, h4xy]; ring
      · rw [if_neg hyx]
        have hxy : x ≤ y := by omega
        zify [hxy, h4xy]; ring
    exact not_sq_of_between h1 h2 (if b ≤ a then a - b else b - a) (hdiff a b).symm

lemma prime_of_morr_sq {N F d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF1 : 1 < F) (hF2 : N < (F - 1) * (F - 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hle : F - 1 ≤ N.minFac := by
    rcases hdvd N.minFac hp (Nat.minFac_dvd N) with h1 | h2
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have : (F - 1) * (F - 1) ≤ N.minFac * N.minFac := Nat.mul_le_mul hle hle
  omega

lemma mod_pm_one_of_all_prime {F : ℕ} (hF : 2 < F) :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1 ∨ F ∣ p + 1) →
      m % F = 1 ∨ (m + 1) % F = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · left; exact Nat.mod_eq_of_lt (by omega)
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd m with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hkm : k < m := by have := hp.two_le; nlinarith
      have hkm_mod := ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hpm_mod : p % F = 1 ∨ (p + 1) % F = 0 := by
        rcases hall p hp ⟨k, hk⟩ with h1 | h2
        · left
          rcases h1 with ⟨c, hc⟩
          have hp1 := hp.one_le
          have : p = 1 + F * c := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · right; exact Nat.mod_eq_zero_of_dvd h2
      rcases hpm_mod with hp1 | hp2 <;> rcases hkm_mod with hk1' | hk2'
      · left; rw [hk, Nat.mul_mod, hp1, hk1', one_mul, Nat.mod_eq_of_lt (by omega)]
      · right
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        have hF_p : F ∣ p - 1 := by
          have := Nat.div_add_mod p F; rw [hp1] at this; exact ⟨p / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k + b) := by
          have hp_le := hp.one_le
          zify [hp_le] at ha ⊢; nlinarith
        rw [this, Nat.mul_mod_right]
      · right
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k - 1 := by
          have := Nat.div_add_mod k F; rw [hk1'] at this; exact ⟨k / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k - b) := by
          have h1 : (p + 1) * k = F * (a * k) := by rw [ha]; ring
          have h2 : k - 1 = F * b := hb
          have h3 : m + 1 + (k - 1) = (p + 1) * k := by
            rw [hk]; zify [hk1]; ring
          have h4 : F * b ≤ F * (a * k) := by omega
          have h5 : b ≤ a * k := Nat.le_of_mul_le_mul_left h4 (by omega)
          zify [h5]; zify [hk1] at h2 h3; linarith
        rw [this, Nat.mul_mod_right]
      · left
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have ha1 : 1 ≤ a := by nlinarith
        have hb1 : 1 ≤ b := by nlinarith
        have : m = 1 + F * (a * b * F - a - b) := by
          have h1 : a + b ≤ a * b * F := by nlinarith
          have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
          have hkz : (k : ℤ) = (F : ℤ) * b - 1 := by omega
          have hz : (m : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
            rw [hk]; push_cast; rw [hpz, hkz]; ring
          have hle1 : a ≤ a * b * F := by nlinarith
          have hle2 : b ≤ a * b * F - a := by omega
          have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
            rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
          have heq_z : (m : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
          exact_mod_cast heq_z
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma prime_of_morr_cube {N F d invD t1 t2 : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF2 : 2 < F) (hF3 : N < (F - 1) * (F * F + 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true)
    (hnsq : let R := (N + 1) / F; let s := R / F; let r := R % F;
      (t1 * t1 < r * r + 4 * s ∧ r * r + 4 * s < (t1 + 1) * (t1 + 1)) ∧
      (t2 * t2 < (F - r) * (F - r) + 4 * (s + 1) ∧ (F - r) * (F - r) + 4 * (s + 1) < (t2 + 1) * (t2 + 1))) :
    Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  have hFN1 : F ∣ N + 1 := by
    have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' x.q _ hc.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd N with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod := mod_pm_one_of_all_prime hF2 p hp.one_le (fun r hr hrp => hdvd r hr (dvd_trans hrp ⟨q, hNq⟩))
  have hq_mod := mod_pm_one_of_all_prime hF2 q (by omega) (fun r hr hrq => hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p))
  have hpair : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u * v = N ∧ u % F = 1 ∧ (v + 1) % F = 0 := by
    rcases hp_mod with hp1 | hp2 <;> rcases hq_mod with hq1 | hq2
    · exfalso
      have hNmod : N % F = 1 := by rw [hNq, Nat.mul_mod, hp1, hq1, one_mul, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
    · exact ⟨p, q, hp.one_lt, hq_gt1, hNq.symm, hp1, hq2⟩
    · exact ⟨q, p, hq_gt1, hp.one_lt, by rw [mul_comm, ← hNq], hq1, hp2⟩
    · exfalso
      have hFp : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
      have hFq : F ∣ q + 1 := Nat.dvd_of_mod_eq_zero hq2
      rcases hFp with ⟨a, ha⟩; rcases hFq with ⟨b, hb⟩
      have ha1 : 1 ≤ a := by nlinarith
      have hb1 : 1 ≤ b := by nlinarith
      have hNmod : N % F = 1 := by
        have hle1 : a ≤ a * b * F := by nlinarith
        have hsum_le : a + b ≤ a * b * F := by nlinarith
        have hle2 : b ≤ a * b * F - a := by omega
        have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
        have hqz : (q : ℤ) = (F : ℤ) * b - 1 := by omega
        have hz : (N : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
          rw [hNq]; push_cast; rw [hpz, hqz]; ring
        have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
        have hNeq_z : (N : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
        have hNeq : N = 1 + F * (a * b * F - a - b) := by exact_mod_cast hNeq_z
        rw [hNeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
  rcases hpair with ⟨u, v, hu1, hv1, huv, hu_mod, hv_mod⟩
  set a := u / F
  have hu_eq : u = a * F + 1 := by
    have h1 := Nat.div_add_mod u F
    rw [hu_mod, mul_comm] at h1
    exact h1.symm
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha_eq0 : a = 0 := Nat.lt_one_iff.mp ha0
    rw [ha_eq0, zero_mul, zero_add] at hu_eq; omega
  rcases Nat.dvd_of_mod_eq_zero hv_mod with ⟨b, hb⟩
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0; have : b = 0 := by omega
    rw [this, mul_zero] at hb; omega
  have hv_eq : v + 1 = b * F := by rw [mul_comm] at hb; exact hb
  have ha_lt : a < F := by
    by_contra hge; push Not at hge
    have h1 : F * F + 1 ≤ u := by
      have := Nat.mul_le_mul_right F hge; omega
    have h2 : F - 1 ≤ v := by
      have : F ≤ b * F := Nat.le_mul_of_pos_left F hb_pos; omega
    have : (F * F + 1) * (F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    rw [mul_comm (F * F + 1) (F - 1)] at this
    omega
  have hb_lt : b < F := by
    by_contra hge; push Not at hge
    have h1 : F + 1 ≤ u := by
      have : F ≤ a * F := Nat.le_mul_of_pos_left F ha_pos; omega
    have h2 : F * F - 1 ≤ v := by
      have := Nat.mul_le_mul_right F hge; omega
    have h3 : (F - 1) * (F * F + 1) ≤ (F + 1) * (F * F - 1) := by
      have hF1 : 1 ≤ F := by omega
      have hFF : 1 ≤ F * F := by nlinarith
      have hz : ((F - 1 : ℕ) : ℤ) * (F * F + 1) ≤ (F + 1 : ℤ) * ((F * F - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hF1, Nat.cast_sub hFF]; push_cast; nlinarith
      exact_mod_cast hz
    have h4 : (F + 1) * (F * F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    omega
  dsimp only at hnsq
  set R := (N + 1) / F
  have hR_mul : R * F = N + 1 := Nat.div_mul_cancel hFN1
  by_cases hab : a ≤ b
  · have hR_eq : R = a * b * F + (b - a) := by
      have h1 : (R : ℤ) * F = ((a * b * F + (b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_sub hab]; push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hba_lt : b - a < F := by omega
    have hs_eq : R / F = a * b := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hba_lt, zero_add]
    have hr_eq : R % F = b - a := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hba_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hsq : (a + b) * (a + b) = (b - a) * (b - a) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((b - a : ℕ) : ℤ) * ((b - a : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub hab]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.1.1 hnsq.1.2 (a + b) hsq
  · have hba : b < a := by omega
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hR_eq : R = (a * b - 1) * F + (F + b - a) := by
      have h1 : (R : ℤ) * F = (((a * b - 1) * F + (F + b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab1, Nat.cast_sub (show a ≤ F + b by omega)]
        push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hrem_lt : F + b - a < F := by omega
    have hs_eq : R / F = a * b - 1 := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
    have hr_eq : R % F = F + b - a := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hFsub : F - (F + b - a) = a - b := by omega
    have hs1 : a * b - 1 + 1 = a * b := by omega
    rw [hFsub, hs1] at hnsq
    have hsq : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((a - b : ℕ) : ℤ) * ((a - b : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub (show b ≤ a by omega)]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.2.1 hnsq.2.2 (a + b) hsq

lemma prime_of_comb {N F1 F2 M r0 fuel d invD : ℕ}
    (hN_odd : N % 2 = 1) (hN1 : 1 < N) (hF1_pos : 0 < F1)
    (hM_eq : ∀ x : ℤ, (F1 : ℤ) ∣ x → (F2 : ℤ) ∣ x → (M : ℤ) ∣ x)
    (hM2 : N < M * M)
    (hinvD : (d * invD) % N = 1)
    (L1 : List (ℕ × ℕ × ℕ × ℕ)) (hF1_eq : prodFList L1 1 = F1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes1 : ∀ x ∈ L1, Nat.Prime x.1)
    (hchk1 : checkPockList N fuel L1 0 1 = true)
    (L2 : List MorrItem) (hF2_eq : prodMorrList L2 1 = F2)
    (hprimes2 : ∀ it ∈ L2, Nat.Prime it.q)
    (hchk2 : checkMorrList N d L2 0 1 = true)
    (hr0 : (2 < Nat.gcd F1 F2) ∨
      (r0 < M ∧ r0 % F1 = 1 % F1 ∧ (r0 + 1) % F2 = 0 ∧ (r0 ≤ 1 ∨ N % r0 ≠ 0))) :
    Nat.Prime N := by
  have hdvd1 : ∀ p, Nat.Prime p → p ∣ N → F1 ∣ p - 1 := by
    intro p hp hpN; rw [← hF1_eq]
    exact checkPockList_dvd_pred hN1 hfuel L1 0 1 hprimes1 (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk1 p hp hpN
  have hdvd2 : ∀ p, Nat.Prime p → p ∣ N → F2 ∣ p - 1 ∨ F2 ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L2 0 1 hprimes2
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk2 p hp hpN
    rw [hF2_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hsq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hp_lt_M : p < M := by nlinarith
  have h1 : F1 ∣ p - 1 := hdvd1 p hp (Nat.minFac_dvd N)
  rcases hdvd2 p hp (Nat.minFac_dvd N) with h2 | h2
  · have hM_p1 : (M : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
      hM_eq _ (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h2)
    have hM_nat : M ∣ p - 1 := Int.ofNat_dvd.mp hM_p1
    have : M ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hM_nat
    omega
  · rcases hr0 with hg2 | ⟨hr0_lt, hr0_1, hr0_2, hr0_ndvd⟩
    · have hg_dvd1 : Nat.gcd F1 F2 ∣ p - 1 := dvd_trans (Nat.gcd_dvd_left F1 F2) h1
      have hg_dvd2 : Nat.gcd F1 F2 ∣ p + 1 := dvd_trans (Nat.gcd_dvd_right F1 F2) h2
      have hg_dvd_two : Nat.gcd F1 F2 ∣ 2 := by
        have hsub := Nat.dvd_sub hg_dvd2 hg_dvd1
        have hp1 := hp.one_le
        rwa [show p + 1 - (p - 1) = 2 by omega] at hsub
      have := Nat.le_of_dvd (by norm_num) hg_dvd_two
      omega
    · have hF1_diff : (F1 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h1 with ⟨a, ha⟩
        have hr1 : r0 = F1 * (r0 / F1) + 1 % F1 := by
          have hdiv := Nat.div_add_mod r0 F1; rw [hr0_1] at hdiv; exact hdiv.symm
        by_cases hF1_eq1 : F1 = 1
        · rw [hF1_eq1]; exact one_dvd _
        · have h1m : 1 % F1 = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m] at hr1
          refine ⟨(a : ℤ) - (r0 / F1 : ℕ), ?_⟩
          have hpz : (p : ℤ) - 1 = (F1 : ℤ) * a := by
            have hp1 := hp.one_le
            have : ((p - 1 : ℕ) : ℤ) = (F1 : ℤ) * a := by exact_mod_cast ha
            rwa [Nat.cast_sub hp1, Nat.cast_one] at this
          have hr0z : (r0 : ℤ) = (F1 : ℤ) * (r0 / F1 : ℕ) + 1 := by exact_mod_cast hr1
          linarith
      have hF2_diff : (F2 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h2 with ⟨a, ha⟩
        rcases Nat.dvd_of_mod_eq_zero hr0_2 with ⟨b, hb⟩
        refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
        have hpz : (p : ℤ) + 1 = (F2 : ℤ) * a := by exact_mod_cast ha
        have hr0z : (r0 : ℤ) + 1 = (F2 : ℤ) * b := by exact_mod_cast hb
        linarith
      have hM_diff : (M : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := hM_eq _ hF1_diff hF2_diff
      rcases hM_diff with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have hpr0 : p = r0 := by omega
      rw [← hpr0] at hr0_ndvd
      rcases hr0_ndvd with hle1 | hndvd
      · have := hp.two_le; omega
      · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N))

lemma bezout_lcm_dvd {F1 F2 M g a1 a2 u v : ℕ}
    (h1 : F1 = g * a1) (h2 : F2 = g * a2) (hM : M = g * a1 * a2)
    (hbez : u * a1 = 1 + v * a2 ∨ v * a2 = 1 + u * a1)
    {x : ℤ} (hx1 : (F1 : ℤ) ∣ x) (hx2 : (F2 : ℤ) ∣ x) : (M : ℤ) ∣ x := by
  rcases hx1 with ⟨k1, hk1⟩
  rcases hx2 with ⟨k2, hk2⟩
  have h1z : (F1 : ℤ) = (g : ℤ) * a1 := by exact_mod_cast h1
  have h2z : (F2 : ℤ) = (g : ℤ) * a2 := by exact_mod_cast h2
  have hMz : (M : ℤ) = (g : ℤ) * a1 * a2 := by exact_mod_cast hM
  rw [h1z] at hk1; rw [h2z] at hk2; rw [hMz]
  rcases hbez with hb | hb
  · have hbz : (u : ℤ) * a1 = 1 + (v : ℤ) * a2 := by exact_mod_cast hb
    refine ⟨(u : ℤ) * k2 - (v : ℤ) * k1, ?_⟩
    linear_combination (u : ℤ) * a1 * hk2 - (v : ℤ) * a2 * hk1 - x * hbz
  · have hbz : (v : ℤ) * a2 = 1 + (u : ℤ) * a1 := by exact_mod_cast hb
    refine ⟨(v : ℤ) * k1 - (u : ℤ) * k2, ?_⟩
    linear_combination (v : ℤ) * a2 * hk1 - (u : ℤ) * a1 * hk2 - x * hbz

lemma wcP (n b : ℕ) {P : ℕ} (tbl : List (ℕ × ℕ)) (hp : Nat.Prime P)
    (hn : 1 ≤ n := by decide) (hb : 2 ≤ b := by decide)
    (hchk : checkDivTbl n b tbl = true := by rfl)
    (hval : lookupVal tbl n = P := by rfl) :
    ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic n b (b - 1 : ℕ)) := by
  refine ⟨b, hb, ?_⟩
  rw [homCyclotomic_eq_of_checkDivTbl hn hb hchk, hval]
  exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

lemma ne_of_nbeq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := nbeq_false.mp h


-- ### 6. Verified primality certificate DAG and witnesses for `2 ≤ n ≤ 100`

abbrev v0 := 2147483647
abbrev v1 := 4432676798593
abbrev v2 := 0x1712b2211db137d
abbrev v3 := 0x8112264cd9bb77f
abbrev v4 := 0x924924936db6db7
abbrev v5 := 0xacb556e95bd6a13
abbrev v6 := 0x1fffffffffffffff
abbrev v7 := 0x6f8a85ce90f29995
abbrev v8 := 0x84214a52b5ad7bdf
abbrev v9 := 0xfd75be0ee21e3e81
abbrev v10 := 0x11fa8f17e9a2c86ed
abbrev v11 := 0x2298b3e9a22af1503
abbrev v12 := 0x924a091ab084f55535
abbrev v13 := 0xc200567a5e7e7bb9371
abbrev v14 := 0xdc803f9df9ffabc35c1
abbrev v15 := 0x2ab77a7b3df126db6b251
abbrev v16 := 0x10088fda471e0b00a70633
abbrev v17 := 0x1ea15c1289d75db7f8521d
abbrev v18 := 0xa3d71d755be651907970e1
abbrev v19 := 0x1ffffffffffffffffffffff
abbrev v20 := 0x4ed341381b8220464f10e15
abbrev v21 := 0x916d594283f6d4563f1abc5
abbrev v22 := 0x2da861a4e7a48d54dba0a73b
abbrev v23 := 0xe592b7b0c643c7196d9ccd05d
abbrev v24 := 0x2c56d4af8f7932278c797ebd01
abbrev v25 := 0x588f535acdc49a2d26f39edbc6d
abbrev v26 := 0x1001bc0e5b8f7df55a2101f51299
abbrev v27 := 0x89166605f474ae50210e9c4b41c47
abbrev v28 := 0x142354509f759356b1badfdb70d833
abbrev v29 := 0x21018212063a093d9038c80cbfb067
abbrev v30 := 0x1e34fe78ef305d020a984fc929444c9
abbrev v31 := 0x6566820496ff88df2ea0640fc8735e1
abbrev v32 := 0x43259f6b4726e5787c7d640adfa0912ae3
abbrev v33 := 0x3c8202e7e6c4793680f750630ad87e72ce1
abbrev v34 := 0x4ba8080ac9c8602e8d23bf32caa28f071875
abbrev v35 := 0x65f9c39565bd38e65683c7994e681b4098de5
abbrev v36 := 0x2aed90d7096014fca4ceaa149bba3b89b5adab1
abbrev v37 := 0x64e9f7baad03d679233329e3094c07e9ceec66871
abbrev v52 := 0x64e9f7baad03d679233329e3094c07e9ceec66870
abbrev v53 := 0x3274fbdd5681eb3c919994f184a603f4e77633438
abbrev v54 := 0x4b0b9d6d6cdae8537c497a30af0c7d23482736267
abbrev v55 := 0x64e9f7baad03d679233329e3094c07e9ceec6686f
abbrev v60 := 0x508690b87d540e4fe40b31914a9be51b93eecf908
abbrev v61 := 0x4c6d50a76bb0b0f0cece64dc3cfcc7ee7861f2778
abbrev v62 := 0x5b8d6bddcd59bd7714c6e1ef1c693ba08aa44d0b
abbrev v63 := 0x54e2bbfd91d5f9d0fc9f77251aa39374297adb0ed
abbrev v64 := 0x33bcfd1654e342fe55c51bd90e1e38b75f895ca54
abbrev v65 := 0xd084cf680d25b62266ea2458d8a1f0b33330e4d6
abbrev v66 := 0x5ce270e0fbc59301902e1b17f469f42f00714fca
abbrev v67 := 0x5cb7b01fd96e2f77342fc992b3f6b05e08dbadc5a
abbrev v68 := 0x356e123baf19175b08d0cf2854b54606e1c428ddb
abbrev v69 := 0x4af526ce7b3046035fc159a15e6cc8fd19cdc952c
abbrev v70 := 0x61e65683035f8d4a1c6e77712b4aad714028e5e1a
abbrev v71 := 0x51f43efac82c7d416f8e02115bf9a5160681b72b9
abbrev v72 := 0x64938ebb9c992eef1e459947d0011675ccf00f361
abbrev v73 := 0x43f50b7ed3c633855bc1b454636aa3ee05a647e4d
abbrev v74 := 0xfedf8f8719bc7840bf63a337616b18dbb7f4b3195
abbrev v75 := 0x42ef8c8d67d2deab082aec138ea7a1ee4c70a72171
abbrev v76 := 0x10c68b1486f869fc52ec3b127a82062e00085b7b93a1
abbrev v77 := 0x3b2b072e65896d599311dff1955d33df2596ba176e85
abbrev v78 := 0x5c03083e629c3e339b61a4c97ec1333849024292f183d7
abbrev v79 := 0x5de0b86d7655f6923646a3069b150092e131ed4d6bc3f9
abbrev v80 := 0x110fecfa6b81e308c75d9fa72acd5b7c456bddfa3b2b1b57
abbrev v81 := 0x124ca9c4c1927adb68a77548690bbbbc74528d643708b0a8b9
abbrev v82 := 0x2d8b0a4a9ac6524bb383c6e61211f50747daf2da4c52bfd88ec2f
abbrev v83 := 0x8b664bad1e2b6efa1899c714f984337572d6a1c2945c08e18cfc
abbrev v84 := 0x1ff8e06e858bb969ebaae45d94c9e5c447a933bbe66526e79fac7
abbrev v85 := 0x5dd2fa7c6d4168f97bb96393af8781f551fcdfe52d59d2c3c70bc3
abbrev v86 := 0xb7f0fe659d584d93c29c3feca4e9671b5d84c7bdda4b0bbb5ba747
abbrev v87 := 0x1fffc90321960f9bf1a4fed7037e55e12d3f16e409d57001dbd3c56a01c9
abbrev v88 := 0x12fa71b9f88527b9761b04bd60c7e29553e1ebc186bb049d9d675fda1225
abbrev v89 := 0xb726be967fbcdc301cb813f733c9cdb45242a60faf81dc1ba8358c0c3ae
abbrev v90 := 0x67c4494228d76b9f530712afdd9bda3fe1e3e1ae604d90f66c356bbcd8c9
abbrev v91 := 0x12021d03d375836242f33d43c60b531cd008e4ccb08352f88c8e71b4879fca7f08b3
abbrev v92 := 0xc3dea6744d8f915aeff72696efd9010e118515da4066828c4ab1459b88516a16579e3
abbrev v93 := 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168f
abbrev v94 := 0x15f3353d9e6b160ff2d83e49e8573a3ef33b494649145afe1c61013690b85eccdb7d167bd
abbrev v95 := 0xbe4834ab2ed364e7319988c10add4dc53fdd6d9171b323f5d507fb2d335403b450a7c01ec0
abbrev v96 := 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1c1
abbrev v97 := 0x690f0ae3ea810e5427bdec6bbdcdb62091ddaf632ea535c890ea630a910c785876cd3aec9d603aaebb368
abbrev v98 := 0xfbe015e4cee944d11a821bd6632bd43d5113bfa76287ac6af3dee4d64e51786ee46a64be63121872e786f
abbrev v99 := 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c7b
abbrev v100 := 0x116dd06c1f5b00fd7784cba88c76734462e281fae196837d53ba860d35dc81efd52e9d87b6ffb952d7a32803
abbrev v101 := 0x1c345278967e8e24b7c68a6d41ca3f5e8fdfe0412f00f90e2cdf2835b5210c63f77c187ccc0a49de4576916
abbrev v102 := 0x2fefde759d6222b448dfed2dda0ddf33ed6b4bbc35320fbe37db257f5c486f8a4f6121fa7fdd979b7107b33d1
abbrev v103 := 0x42b1e79881ecb5d970857682938dbc1bb9a0695ee5d658af9ba0342ba1c8f43addbecb19bd07c7cd22d30fa5
abbrev v104 := 0x10ac79e6207b2d765c215da0a4e36f06ee681a57b975962be6e80d0ae8723d0eb76fb2c66f41f1f348b4c3e8c
abbrev v105 := 0x2fefde759d6222b448dfed2dda0ddf33ed6b4bbc35320fbe37db257f5c486f8a4f6121fa7fdd979b7107b33d0
abbrev v106 := 0x7fd4fbe44e5b073617aa787a457a533523c8c9f5e33029fb3f9db953a0c12970d3adaff154f994492d69ddf7
abbrev v107 := 0x7fd4fbe44e5b073617aa787a457a533523c8c9f5e33029fb3f9db953a0c12970d3adaff154f994492d69ddf8
abbrev v152 := 0x5cf004e9a5be677ceb44649452d24eac0c806e73286782c0d4475cd9b22d3e43f23f679cc72ae0224ab9187b
abbrev v153 := 0x235d1db33f482e354826c92563c41a24dff5aa4f8e10077302f06d08129e23738988f9b8acac49877e2d4aa37
abbrev v154 := 0x238de5dc8784023caa6b65d6a0b76d6969e1f068649caea79a7347483d35dba38e10261857c4c4aa70a5f9c51
abbrev v155 := 0x1fc47c756f55736c97c24fb2c8554d8512effc094221f6e547c2153aef9d95a2894a4fe263d5634e82b810f7f
abbrev v156 := 0x62839c41fb2650b2118af6646ad57deb0906fec3b308803a31e2cad68e356a24cd3d09481bcfaa565d0aae
abbrev v157 := 0x19845dcc15cbac7337da5cbb7274c082be1073812a77ccf113455da52625d7381e3ff5e034c93b610a5af7938
abbrev v158 := 0x2ba59cdd95c9ebf4336d4ba5772b91eaf6a6e240096ce1e5f9d19b386e0e01ff0d7d37747d95b122386620421
abbrev v159 := 0x7227d83bd4845c999275bcd93d9ed37ca39150861c59d8190af538c818a1292cb77cd38de435350dcc57f9e5
abbrev v160 := 0x2446c12f6fcbad987af1bc449f7eb490de724b35802558d64382ef0f596d6c8d74952c111b2707f566effc80ccff
abbrev v161 := 0x2377e2ace78745993a903bb6f58cf7adb53a76a5a69fa090a2324f798d804f138b1aebacfaa82e9fe2951a088f00ca6e3169af
abbrev v162 := 0x72b19d5a416488e3b1722e5a0968032c5f5be468a1bb2925d09e3e4430a55f90c19a8d5d5bae88a06ca46f81b94b1ef5afec795f77256279
abbrev v163 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae7
abbrev v164 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae5
abbrev v165 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae6
abbrev v222 := 0xc794347f525783f7b7b2ae10482ce21859e8b0a9b8169fff39c89a8e7f1093746435d074b94731ea72bd81e1aad9d0d2328fb63fd9e6d9988d
abbrev v223 := 0x6b608e1ce54660eb409e7787cc12a405b0c5574a56571097bc0bfd000944ba34ea31c7438990f2ef9bb99e6fb3ef794729327ee4e691f47fd3
abbrev v224 := 0x1587775294072a52705d66d00c5d1d981445f11f03863f99b87f8a6f24b4fb222e15ba9c88c701820ee30803ae54d945a5707fa9b51c8a2f44
abbrev v225 := 0x1e4cc3e5b6314016e43f87d4ac8725e5e489488cdeffa1d2a28aa784d724a0c60ab8bbd850ad4014490f912fb124cae723b5b46c08c50d339f
abbrev v226 := 0x96da6faa74c6550184ea59de396e563f2c40e85b23fee3a95605a1ddb2922d0c16fb432afa956450c5bd0f53b59322daadcae3a29126062ff4
abbrev v227 := 0x6a68a02ca989262d5a1ad18654131d5ccb34603bffb963bed5b8bca3e9176ff3d811914c095157d8b347e29a8ec9f5448b2302d1d3ad5fb614
abbrev v228 := 0xc0a8cbd3f5783ca95a1bc121c15f0f348814974a42f87f865dfc29b3e68048faf101ae0b14326189c0a1fd3207130f62f35bc4e2070f4a9387
abbrev v229 := 0x4339575cd76f904f08d402a6ba165c7d5b96fb78dcdb20c62845d3d90388a25b90a577d58f9ceca9708b8982d634f755a3ae804c070f8777be
abbrev v230 := 0x5babaf57410234a06e824407a033e599dce02f80e2a1d4fcdb7b39a2f1fe54ff50f3b5dab91ca4fdecbbd2882cb2990af1f88b1a62f1c7710d
abbrev v231 := 0x24a13085e8b6a88217c382605dea290c24fa560d95e582ef0617b84d24063bfa9350032eaf256d95873952d20e745990a56ba9954474258831

lemma acP {α : Type} {P : α → Prop} {x : α} {l : List α}
    (h : P x) (t : ∀ a ∈ l, P a) : ∀ a ∈ x :: l, P a :=
  List.forall_mem_cons.2 ⟨h,t⟩

lemma aoP {α : Type} {P : α → Prop} {x : α} (h : P x) :
    ∀ a ∈ [x], P a := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact h

open Nat renaming Prime → Pr

lemma pr_0 : Pr 2 := smP rfl
lemma pr_1 : Pr 3 := smP rfl
lemma pr_2 : Pr 5 := smP rfl
lemma pr_3 : Pr 7 := smP rfl
lemma pr_4 : Pr 11 := smP rfl
lemma pr_5 : Pr 13 := smP rfl
lemma pr_6 : Pr 17 := smP rfl
lemma pr_7 : Pr 19 := smP rfl
lemma pr_8 : Pr 23 := smP rfl
lemma pr_9 : Pr 29 := smP rfl
lemma pr_10 : Pr 31 := smP rfl
lemma pr_11 : Pr 37 := smP rfl
lemma pr_12 : Pr 41 := smP rfl
lemma pr_13 : Pr 43 := smP rfl
lemma pr_14 : Pr 47 := smP rfl
lemma pr_15 : Pr 53 := smP rfl
lemma pr_16 : Pr 59 := smP rfl
lemma pr_17 : Pr 61 := smP rfl
lemma pr_18 : Pr 67 := smP rfl
lemma pr_19 : Pr 73 := smP rfl
lemma pr_20 : Pr 79 := smP rfl
lemma pr_21 : Pr 89 := smP rfl
lemma pr_22 : Pr 97 := smP rfl
lemma pr_23 : Pr 103 := smP rfl
lemma pr_24 : Pr 107 := smP rfl
lemma pr_25 : Pr 109 := smP rfl
lemma pr_26 : Pr 127 := smP rfl
lemma pr_27 : Pr 131 := smP rfl
lemma pr_28 : Pr 139 := smP rfl
lemma pr_29 : Pr 151 := smP rfl
lemma pr_30 : Pr 163 := smP rfl
lemma pr_31 : Pr 181 := smP rfl
lemma pr_32 : Pr 223 := smP rfl
lemma pr_33 : Pr 241 := smP rfl
lemma pr_34 : Pr 257 := smP rfl
lemma pr_35 : Pr 293 := smP rfl
lemma pr_36 : Pr 311 := smP rfl
lemma pr_37 : Pr 313 := smP rfl
lemma pr_38 : Pr 331 := smP rfl
lemma pr_39 : Pr 353 := smP rfl
lemma pr_40 : Pr 397 := smP rfl
lemma pr_41 : Pr 409 := smP rfl
lemma pr_42 : Pr 463 := smP rfl
lemma pr_43 : Pr 577 := smP rfl
lemma pr_44 : Pr 683 := smP rfl
lemma pr_45 : Pr 709 := smP rfl
lemma pr_46 : Pr 881 := smP rfl
lemma pr_47 : Pr 919 := smP rfl
lemma pr_48 : Pr 953 := smP rfl
lemma pr_49 : Pr 1091 := smP rfl
lemma pr_50 : Pr 1123 := smP rfl
lemma pr_51 : Pr 1151 := smP rfl
lemma pr_52 : Pr 1249 := smP rfl
lemma pr_53 : Pr 1429 := smP rfl
lemma pr_54 : Pr 1453 := smP rfl
lemma pr_55 : Pr 1531 := smP rfl
lemma pr_56 : Pr 1607 := smP rfl
lemma pr_57 : Pr 1741 := smP rfl
lemma pr_58 : Pr 1747 := smP rfl
lemma pr_59 : Pr 1861 := smP rfl
lemma pr_60 : Pr 1979 := smP rfl
lemma pr_61 : Pr 2521 := smP rfl
lemma pr_62 : Pr 2539 := smP rfl
lemma pr_63 : Pr 2731 := smP rfl
lemma pr_64 : Pr 2749 := smP rfl
lemma pr_65 : Pr 2957 := smP rfl
lemma pr_66 : Pr 3119 := smP rfl
lemma pr_67 : Pr 3923 := smP rfl
lemma pr_68 : Pr 4289 := smP rfl
lemma pr_69 : Pr 4621 := smP rfl
lemma pr_70 : Pr 5393 := smP rfl
lemma pr_71 : Pr 5419 := smP rfl
lemma pr_72 : Pr 6163 := smP rfl
lemma pr_73 : Pr 7963 := smP rfl
lemma pr_74 : Pr 8191 := smP rfl
lemma pr_75 : Pr 9547 := smP rfl

lemma pr_76 : Pr 15401 :=
  pc3 56 2 50
    [(2, 3, 3, 7700), (7, 1, 2, 2703)] (acP pr_0 (aoP pr_3))
lemma pr_77 : Pr 17807 :=
  pc3 29 2 0
    [(29, 1, 2, 11829)] (aoP pr_9)
lemma pr_78 : Pr 18251 :=
  pc3 73 2 30
    [(73, 1, 2, 2194)] (aoP pr_19)
lemma pr_79 : Pr 21737 :=
  pc3 88 2 70
    [(2, 3, 3, 10868), (11, 1, 2, 7760)] (acP pr_0 (aoP pr_4))
lemma pr_80 : Pr 26849 :=
  pc3 32 2 0
    [(2, 5, 3, 13424)] (aoP pr_0)
lemma pr_81 : Pr 27953 :=
  pc2 1747 2
    [(1747, 1, 2, 21279)] (aoP pr_58)
lemma pr_82 : Pr 30803 :=
  pc2 15401 2
    [(15401, 1, 2, 10268)] (aoP pr_76)
lemma pr_83 : Pr 31223 :=
  pc3 67 2 63
    [(67, 1, 2, 30435)] (aoP pr_18)
lemma pr_84 : Pr 34297 :=
  pc2 1429 2
    [(1429, 1, 2, 22836)] (aoP pr_53)
lemma pr_85 : Pr 43691 :=
  pc3 85 2 0
    [(5, 1, 3, 11099), (17, 1, 2, 9709)] (acP pr_2 (aoP pr_6))
lemma pr_86 : Pr 47779 :=
  pc2 7963 2
    [(7963, 1, 2, 3792)] (aoP pr_73)
lemma pr_87 : Pr 53699 :=
  pc2 26849 2
    [(26849, 1, 2, 17900)] (aoP pr_80)
lemma pr_88 : Pr 58171 :=
  pc3 42 2 39
    [(2, 1, 2, 29085), (3, 1, 2, 37853), (7, 1, 2, 49362)] (acP pr_0 (acP pr_1 (aoP pr_3)))
lemma pr_89 : Pr 61681 :=
  pc3 48 2 35
    [(2, 4, 17, 30840), (3, 1, 3, 27024)] (acP pr_0 (aoP pr_1))
lemma pr_90 : Pr 62467 :=
  pc3 58 2 31
    [(2, 1, 2, 31233), (29, 1, 2, 25868)] (acP pr_0 (aoP pr_9))
lemma pr_91 : Pr 65537 :=
  pc2 65536 3
    [(2, 16, 3, 32768)] (aoP pr_0)
lemma pr_92 : Pr 65551 :=
  pc3 57 3 4
    [(3, 1, 3, 64396), (19, 1, 2, 29001)] (acP pr_1 (aoP pr_7))
lemma pr_93 : Pr 75503 :=
  pc2 5393 3
    [(5393, 1, 2, 67696)] (aoP pr_70)
lemma pr_94 : Pr 109507 :=
  pc2 18251 3
    [(18251, 1, 2, 50408)] (aoP pr_78)
lemma pr_95 : Pr 130423 :=
  pc2 21737 3
    [(21737, 1, 2, 60036)] (aoP pr_79)
lemma pr_96 : Pr 131071 :=
  pc3 51 3 14
    [(3, 1, 3, 94682), (17, 1, 2, 513)] (acP pr_1 (aoP pr_6))
lemma pr_97 : Pr 137791 :=
  pc3 90 3 0
    [(2, 1, 3, 68895), (3, 2, 3, 135553), (5, 1, 2, 108850)] (acP pr_0 (acP pr_1 (aoP pr_2)))
lemma pr_98 : Pr 151007 :=
  pc2 75503 3
    [(75503, 1, 2, 50336)] (aoP pr_93)
lemma pr_99 : Pr 166841 :=
  pc3 215 3 130
    [(5, 1, 3, 46509), (43, 1, 2, 102037)] (acP pr_2 (aoP pr_13))
lemma pr_100 : Pr 174763 :=
  pc3 63 3 0
    [(3, 2, 11, 27894), (7, 1, 3, 54890)] (acP pr_1 (aoP pr_3))
lemma pr_101 : Pr 205783 :=
  pc2 34297 3
    [(34297, 1, 2, 16332)] (aoP pr_84)
lemma pr_102 : Pr 218513 :=
  pc3 112 3 46
    [(2, 4, 3, 109256), (7, 1, 2, 76549)] (acP pr_0 (aoP pr_3))
lemma pr_103 : Pr 240263 :=
  pc3 67 3 31
    [(67, 1, 2, 8881)] (aoP pr_18)
lemma pr_104 : Pr 257561 :=
  pc3 235 3 155
    [(5, 1, 3, 53622), (47, 1, 2, 246189)] (acP pr_2 (aoP pr_14))
lemma pr_105 : Pr 262657 :=
  pc2 513 3
    [(3, 3, 2, 175275), (19, 1, 3, 226764)] (acP pr_1 (aoP pr_7))
lemma pr_106 : Pr 320923 :=
  pc3 81 3 72
    [(3, 4, 2, 214137)] (aoP pr_1)
lemma pr_107 : Pr 369181 :=
  pc3 140 3 116
    [(2, 2, 2, 184590), (5, 1, 2, 261204), (7, 1, 2, 227188)] (acP pr_0 (acP pr_2 (aoP pr_3)))
lemma pr_108 : Pr 480527 :=
  pc2 240263 3
    [(240263, 1, 2, 160176)] (aoP pr_103)
lemma pr_109 : Pr 524287 :=
  pc3 133 3 84
    [(7, 1, 3, 439504), (19, 1, 2, 515965)] (acP pr_3 (aoP pr_7))
lemma pr_110 : Pr 599479 :=
  pc3 93 3 23
    [(3, 1, 2, 199143), (31, 1, 3, 41367)] (acP pr_1 (aoP pr_10))
lemma pr_111 : Pr 600823 :=
  pc3 261 3 213
    [(3, 2, 2, 268418), (29, 1, 2, 550666)] (acP pr_1 (aoP pr_9))
lemma pr_112 : Pr 906043 :=
  pc2 151007 3
    [(151007, 1, 2, 158198)] (aoP pr_98)
lemma pr_113 : Pr 966583 :=
  pc2 53699 3
    [(53699, 1, 2, 652814)] (aoP pr_87)
lemma pr_114 : Pr 1044587 :=
  pc3 409 3 99
    [(409, 1, 2, 171489)] (aoP pr_41)
lemma pr_115 : Pr 1051139 :=
  pc2 47779 3
    [(47779, 1, 2, 554839)] (aoP pr_86)
lemma pr_116 : Pr 1095071 :=
  pc2 109507 3
    [(109507, 1, 2, 672243)] (aoP pr_94)
lemma pr_117 : Pr 1304231 :=
  pc2 130423 3
    [(130423, 1, 2, 1068373)] (aoP pr_95)
lemma pr_118 : Pr 1377911 :=
  pc2 137791 3
    [(137791, 1, 2, 255917)] (aoP pr_97)
lemma pr_119 : Pr 1455767 :=
  pc3 118 3 61
    [(2, 1, 5, 727883), (59, 1, 2, 347052)] (acP pr_0 (aoP pr_16))
lemma pr_120 : Pr 1540151 :=
  pc2 30803 3
    [(30803, 1, 2, 1005414)] (aoP pr_82)
lemma pr_121 : Pr 1545367 :=
  pc2 257561 3
    [(257561, 1, 2, 269826)] (aoP pr_104)
lemma pr_122 : Pr 1679281 :=
  pc3 240 3 35
    [(2, 4, 11, 839640), (3, 1, 2, 268155), (5, 1, 2, 1166287)] (acP pr_0 (acP pr_1 (aoP pr_2)))
lemma pr_123 : Pr 1935827 :=
  pc2 31223 3
    [(31223, 1, 2, 296815)] (aoP pr_83)
lemma pr_124 : Pr 2190143 :=
  pc2 1095071 3
    [(1095071, 1, 2, 730048)] (aoP pr_116)
lemma pr_125 : Pr 2796203 :=
  pc3 178 3 40
    [(2, 1, 2, 1398101), (89, 1, 3, 2790320)] (acP pr_0 (aoP pr_21))
lemma pr_126 : Pr 3866333 :=
  pc2 966583 3
    [(966583, 1, 2, 3350822)] (aoP pr_113)
lemma pr_127 : Pr 7275479 :=
  pc3 262 3 258
    [(2, 1, 7, 3637739), (131, 1, 2, 3341534)] (acP pr_0 (aoP pr_27))
lemma pr_128 : Pr 8352709 :=
  pc3 273 3 0
    [(3, 1, 3, 2781687), (7, 1, 2, 2810889), (13, 1, 2, 1350763)] (acP pr_1 (acP pr_3 (aoP pr_5)))
lemma pr_129 : Pr 9234079 :=
  pc3 258 3 185
    [(2, 1, 3, 4617039), (3, 1, 3, 213673), (43, 1, 2, 1249181)] (acP pr_0 (acP pr_1 (aoP pr_13)))
lemma pr_130 : Pr 9391691 :=
  pc3 385 3 138
    [(5, 1, 2, 4706293), (7, 1, 2, 8461928), (11, 1, 2, 7255955)] (acP pr_2 (acP pr_3 (aoP pr_4)))
lemma pr_131 : Pr 10075687 :=
  pc2 1679281 3
    [(1679281, 1, 2, 7996577)] (aoP pr_122)
lemma pr_132 : Pr 11023289 :=
  pc2 1377911 3
    [(1377911, 1, 2, 7175945)] (aoP pr_118)
lemma pr_133 : Pr 13896143 :=
  pc3 1339 3 1004
    [(13, 1, 2, 456040), (103, 1, 2, 7575144)] (acP pr_5 (aoP pr_23))
lemma pr_134 : Pr 15790321 :=
  pc3 315 3 34
    [(3, 2, 3, 5662557), (5, 1, 3, 13979445), (7, 1, 2, 11146108)] (acP pr_1 (acP pr_2 (aoP pr_3)))
lemma pr_135 : Pr 18837001 :=
  pc3 504 4 77
    [(2, 3, 11, 9418500), (3, 2, 2, 10922), (7, 1, 3, 2691412)] (acP pr_0 (acP pr_1 (aoP pr_3)))
lemma pr_136 : Pr 22366891 :=
  pc3 315 4 127
    [(3, 2, 3, 22364160), (5, 1, 3, 9505216), (7, 1, 3, 4886278)] (acP pr_1 (acP pr_2 (aoP pr_3)))
lemma pr_137 : Pr 29583121 :=
  pc3 336 4 0
    [(2, 4, 11, 14791560), (3, 1, 2, 16521525), (7, 1, 2, 18202744)] (acP pr_0 (acP pr_1 (aoP pr_3)))
lemma pr_138 : Pr 30217981 :=
  pc3 780 4 520
    [(2, 2, 2, 15108990), (3, 1, 5, 28818949), (5, 1, 2, 551845), (13, 1, 2, 18411426)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_5))))
lemma pr_139 : Pr 40302749 :=
  pc2 10075687 4
    [(10075687, 1, 2, 2686850)] (aoP pr_131)
lemma pr_140 : Pr 41432641 :=
  pc3 960 4 918
    [(2, 6, 7, 20716320), (3, 1, 2, 5233020), (5, 1, 2, 5368370)] (acP pr_0 (acP pr_1 (aoP pr_2)))
lemma pr_141 : Pr 43802861 :=
  pc2 2190143 4
    [(2190143, 1, 2, 37109001)] (aoP pr_124)
lemma pr_142 : Pr 61814681 :=
  pc2 1545367 4
    [(1545367, 1, 2, 13703871)] (aoP pr_121)
lemma pr_143 : Pr 72788351 :=
  pc2 1455767 4
    [(1455767, 1, 2, 13199724)] (aoP pr_119)
lemma pr_144 : Pr 145576703 :=
  pc2 72788351 4
    [(72788351, 1, 2, 48525568)] (aoP pr_143)
lemma pr_145 : Pr 196917841 :=
  pc3 720 4 615
    [(2, 4, 11, 98458920), (3, 2, 2, 126262669), (5, 1, 2, 99330907)] (acP pr_0 (acP pr_1 (aoP pr_2)))
lemma pr_146 : Pr 208125523 :=
  pc2 1051139 4
    [(1051139, 1, 2, 77900013)] (aoP pr_115)
lemma pr_147 : Pr 234776411 :=
  pc3 1265 4 903
    [(5, 1, 2, 211048127), (11, 1, 2, 167391246), (23, 1, 3, 207609299)] (acP pr_2 (acP pr_4 (aoP pr_8)))
lemma pr_148 : Pr 255797413 :=
  pc3 1572 4 804
    [(2, 2, 2, 127898706), (3, 1, 2, 222390808), (131, 1, 2, 80259634)] (acP pr_0 (acP pr_1 (aoP pr_27)))
lemma pr_149 : Pr 262817167 :=
  pc2 43802861 4
    [(43802861, 1, 2, 196069950)] (aoP pr_141)
lemma pr_150 : Pr 313968931 :=
  pc3 930 4 0
    [(2, 1, 2, 156984465), (3, 1, 2, 294534465), (5, 1, 2, 252619919), (31, 1, 2, 7684257)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_10))))
lemma pr_151 : Pr 377604937 :=
  pc3 4104 4 1720
    [(2, 3, 5, 188802468), (3, 3, 2, 49904806), (19, 1, 2, 147657148)] (acP pr_0 (acP pr_1 (aoP pr_7)))
lemma pr_152 : Pr 480172109 :=
  pc2 9234079 4
    [(9234079, 1, 2, 411694686)] (aoP pr_129)
lemma pr_153 : Pr 626752201 :=
  pc2 1044587 4
    [(1044587, 1, 2, 559898322)] (aoP pr_114)
lemma pr_154 : Pr 715827883 :=
  pc3 1302 4 344
    [(2, 1, 2, 357913941), (3, 1, 5, 665198305), (7, 1, 3, 552255240), (31, 1, 2, 381774871)] (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_10))))
lemma pr_155 : Pr 1002593101 :=
  pc3 1668 4 593
    [(2, 2, 2, 501296550), (3, 1, 5, 467627826), (139, 1, 2, 106032677)] (acP pr_0 (acP pr_1 (aoP pr_28)))
lemma pr_156 : Pr v0 :=
  pc3 1386 4 1247
    [(2, 1, 3, 1073741823), (3, 2, 5, 1642991068), (7, 1, 3, 678693448), (11, 1, 3, 1763801231)] (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_4))))
lemma pr_157 : Pr 2414250301 :=
  pc3 2100 4 941
    [(2, 2, 2, 1207125150), (3, 1, 2, 2286153667), (5, 2, 5, 565197328), (7, 1, 2, 133664780)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_3))))
lemma pr_158 : Pr 2817316933 :=
  pc2 234776411 4
    [(234776411, 1, 2, 263499972)] (aoP pr_147)
lemma pr_159 : Pr 3250255669 :=
  pc3 4289 4 2947
    [(4289, 1, 2, 682891200)] (aoP pr_68)
lemma pr_160 : Pr 4205074673 :=
  pc2 262817167 4
    [(262817167, 1, 2, 2392596695)] (aoP pr_149)
lemma pr_161 : Pr 4278255361 :=
  pc3 3840 4 527
    [(2, 8, 11, 2139127680), (3, 1, 3, 4189671065), (5, 1, 2, 2563623834)] (acP pr_0 (acP pr_1 (aoP pr_2)))
lemma pr_162 : Pr 11159356577 :=
  pc3 2749 5 1898
    [(2749, 1, 2, 136211787)] (aoP pr_64)
lemma pr_163 : Pr 11269267733 :=
  pc2 2817316933 5
    [(2817316933, 1, 2, 9766698702)] (aoP pr_158)
lemma pr_164 : Pr 11794919231 :=
  pc2 11023289 5
    [(11023289, 1, 2, 8953085557)] (aoP pr_132)
lemma pr_165 : Pr 35927061463 :=
  pc3 41337 5 1048
    [(3, 3, 2, 30615685534), (1531, 1, 2, 33346134247)] (acP pr_1 (aoP pr_55))
lemma pr_166 : Pr 50460896077 :=
  pc2 4205074673 5
    [(4205074673, 1, 2, 38101365243)] (aoP pr_160)
lemma pr_167 : Pr 66745282421 :=
  pc3 4405 5 3366
    [(5, 1, 2, 14619292536), (881, 1, 2, 11587309937)] (acP pr_2 (aoP pr_46))
lemma pr_168 : Pr 77787881659 :=
  pc2 480172109 5
    [(480172109, 1, 2, 42367963610)] (aoP pr_152)
lemma pr_169 : Pr 83441974621 :=
  pc3 11769 5 5041
    [(3, 1, 2, 17187527557), (3923, 1, 2, 46775805039)] (acP pr_1 (aoP pr_67))
lemma pr_170 : Pr 134473349011 :=
  pc3 7098 5 675
    [(2, 1, 2, 67236674505), (3, 1, 3, 127124809406), (7, 1, 2, 62735532095), (13, 2, 2, 22445927429)] (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_5))))
lemma pr_171 : Pr 171286683251 :=
  pc2 40302749 5
    [(40302749, 1, 2, 116965248226)] (aoP pr_139)
lemma pr_172 : Pr 179265994321 :=
  pc3 11760 5 2746
    [(2, 4, 11, 89632997160), (3, 1, 2, 62675408702), (5, 1, 2, 136947707042), (7, 2, 2, 116502891926)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_3))))
lemma pr_173 : Pr 204521695561 :=
  pc3 6552 5 1420
    [(2, 3, 11, 102260847780), (3, 2, 2, 9626483876), (7, 1, 5, 105194572584), (13, 1, 2, 93286822555)] (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_5))))
lemma pr_174 : Pr 392943879511 :=
  pc3 7665 5 1162
    [(3, 1, 5, 49628070159), (5, 1, 2, 10672236348), (7, 1, 2, 161255905268), (73, 1, 2, 143608071757)] (acP pr_1 (acP pr_2 (acP pr_3 (aoP pr_19))))
lemma pr_175 : Pr 504608960771 :=
  pc2 50460896077 5
    [(50460896077, 1, 2, 459228682774)] (aoP pr_166)
lemma pr_176 : Pr 541203384023 :=
  pc3 14398 5 10008
    [(2, 1, 5, 270601692011), (23, 1, 2, 18669729669), (313, 1, 2, 504535257575)] (acP pr_0 (acP pr_8 (aoP pr_37)))
lemma pr_177 : Pr 614671002901 :=
  pc3 14425 5 0
    [(5, 2, 3, 225765439948), (577, 1, 2, 349128805276)] (acP pr_2 (aoP pr_43))
lemma pr_178 : Pr 696438947153 :=
  pc2 145576703 5
    [(145576703, 1, 2, 308600679634)] (aoP pr_144)
lemma pr_179 : Pr 1440528320401 :=
  pc3 15600 6 5156
    [(2, 4, 17, 720264160200), (3, 1, 2, 526065075050), (5, 2, 2, 1226190251609), (13, 1, 2, 1410552299974)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_5))))
lemma pr_180 : Pr 1914069896149 :=
  pc3 28797 6 4206
    [(3, 1, 2, 1523819779248), (29, 1, 2, 117149930051), (331, 1, 2, 28152945410)] (acP pr_1 (acP pr_9 (aoP pr_38)))
lemma pr_181 : Pr 2932031007403 :=
  pc3 16383 6 0
    [(3, 1, 3, 1415826714131), (43, 1, 2, 2045619679645), (127, 1, 3, 821682259146)] (acP pr_1 (acP pr_13 (aoP pr_26)))
lemma pr_182 : Pr 4363953127297 :=
  pc3 18669 6 18102
    [(3, 1, 5, 1664058510465), (7, 2, 2, 3112276648924), (127, 1, 3, 4256467697879)] (acP pr_1 (acP pr_3 (aoP pr_26)))
lemma pr_183 : Pr v1 :=
  pc3 18963 6 16044
    [(3, 2, 3, 1318630429302), (7, 2, 2, 1256508922715), (43, 1, 3, 3052431025080)] (acP pr_1 (acP pr_3 (aoP pr_13)))
lemma pr_184 : Pr 0x924925b6db7 :=
  pc3 22517 6 3844
    [(11, 1, 3, 2418291950755), (23, 1, 2, 9095279346109), (89, 1, 3, 747360112689)] (acP pr_4 (acP pr_8 (aoP pr_21)))
lemma pr_185 : Pr 0xba1954f38bb :=
  pc2 11159356577 6
    [(11159356577, 1, 2, 8151545640516)] (aoP pr_162)
lemma pr_186 : Pr 0xbd3a38ac56d :=
  pc3 600823 6 13367
    [(600823, 1, 2, 9003640518817)] (aoP pr_111)
lemma pr_187 : Pr 0xc4df290267d :=
  pc3 35359 6 31687
    [(19, 1, 2, 0x92f9f058a3d), (1861, 1, 2, 0xabcb37ea5b7)] (acP pr_7 (aoP pr_59))
lemma pr_188 : Pr 0xfcce6105b99 :=
  pc3 32347 6 15980
    [(7, 1, 2, 0xc05118ec4ce), (4621, 1, 2, 8168371392087)] (acP pr_3 (aoP pr_69))
lemma pr_189 : Pr 68629840493971 :=
  pc2 11269267733 6
    [(11269267733, 1, 2, 25637713281706)] (aoP pr_163)
lemma pr_190 : Pr 0x60d5d85bb3b5 :=
  pc3 60060 6 22520
    [(2, 2, 2, 53235787094490), (3, 1, 2, 18971060058171), (5, 1, 3, 52105598058094), (7, 1, 2, 32998401098555), (11, 1, 2, 31372342370854), (13, 1, 2, 57053264177554)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_4 (aoP pr_5))))))
lemma pr_191 : Pr 0x8425296b5bdf :=
  pc3 57330 6 34984
    [(2, 1, 3, 72647571779055), (3, 2, 5, 46909184148494), (5, 1, 2, 0x69d0ef89297f), (7, 2, 3, 0x7c7b02637a2e), (13, 1, 2, 79784368984937)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (aoP pr_5)))))
lemma pr_192 : Pr 0xe70a8f998d77 :=
  pc2 66745282421 6
    [(66745282421, 1, 2, 0xce977c1f71f1)] (aoP pr_167)
lemma pr_193 : Pr 0x48ec17528a16d :=
  pc3 196653 7 104343
    [(3, 1, 2, 595384883605611), (65551, 1, 2, 0x62cc6d2ba386)] (acP pr_1 (aoP pr_92))
lemma pr_194 : Pr 0x2bb1d40efc3f21 :=
  pc3 305504 7 106664
    [(2, 5, 3, 6149474170576784), (9547, 1, 2, 5485126361579149)] (acP pr_0 (aoP pr_75))
lemma pr_195 : Pr 0x2d7dd0dea893e5 :=
  pc3 249868 7 219821
    [(2, 2, 2, 6402354997119474), (62467, 1, 2, 0x7489202060eba)] (acP pr_0 (aoP pr_90))
lemma pr_196 : Pr 0x30a071d5a25eb5 :=
  pc3 480527 7 28883
    [(480527, 1, 2, 9187117035387268)] (aoP pr_108)
lemma pr_197 : Pr v2 :=
  pc3 885780 8 16587
    [(2, 2, 2, 0xb8959108ed89be), (3, 2, 2, 0xdebe17f0199318), (5, 1, 2, 84035159099052358), (7, 1, 2, 0xb7e2dde4bdc9b9), (19, 1, 2, 0x6be929776f4c97), (37, 1, 2, 0xc55af8211c9516)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_7 (aoP pr_11))))))
lemma pr_198 : Pr v3 :=
  pc2 0xc4df290267d 8
    [(0xc4df290267d, 1, 3, 0x3e1c336e8724f07)] (aoP pr_187)
lemma pr_199 : Pr v4 :=
  pc3 926838 8 0
    [(2, 1, 3, 0x49249249b6db6db), (3, 2, 5, 0x61861864f3cf3cf), (11, 1, 3, 0x60ba45fb7429d63), (31, 1, 2, 0x4343c7ace62982a), (151, 1, 3, 0x84d75f73d51aba6)] (acP pr_0 (acP pr_1 (acP pr_4 (acP pr_10 (aoP pr_29)))))
lemma pr_200 : Pr 0xa68ddf17b496fbd :=
  pc2 1914069896149 8
    [(1914069896149, 1, 2, 0x8d4a22a9dcb1fd5)] (aoP pr_180)
lemma pr_201 : Pr v5 :=
  pc3 1133670 8 289032
    [(2, 1, 2, 0x565aab74adeb509), (3, 1, 3, 0xaab88a3962c6804), (5, 1, 2, 0x4729dd497e4d91d), (23, 1, 2, 0x9c2db47867500a0), (31, 1, 2, 0x79851da02705ded), (53, 1, 2, 0x25a36224eb37e8f)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_8 (acP pr_10 (aoP pr_15))))))
lemma pr_202 : Pr v6 :=
  pc3 1551550 8 777556
    [(2, 1, 3, 0xfffffffffffffff), (5, 2, 3, 0x14a36154d2453792), (7, 1, 3, 0x1936edab0ecf4b0d), (11, 1, 3, 0x29d8c1b1b17e3d8), (13, 1, 3, 0x627ae8841121318), (31, 1, 3, 0x960d1a9d29693d)] (acP pr_0 (acP pr_2 (acP pr_3 (acP pr_4 (acP pr_5 (aoP pr_10))))))
lemma pr_203 : Pr v7 :=
  pc3 2018580 8 260857
    [(2, 2, 2, 0x37c542e748794cca), (3, 1, 2, 0x3871c61019d01c75), (5, 1, 2, 0x58466b85fb710d50), (17, 1, 2, 0x140889f220893b95), (1979, 1, 2, 0xc295bcded23a872)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_6 (aoP pr_60)))))
lemma pr_204 : Pr v8 :=
  pc3 2851206 8 876116
    [(2, 1, 3, 0x4210a5295ad6bdef), (3, 1, 5, 0x27c75f22561de4bd), (17, 1, 2, 0x110c8cafd560b524), (27953, 1, 3, 0x6230799f54ac4e64)] (acP pr_0 (acP pr_1 (acP pr_6 (aoP pr_81))))
lemma pr_205 : Pr v9 :=
  pc3 4874880 8 3327832
    [(2, 7, 11, 0x7ebadf07710f1f40), (3, 1, 2, 0xae096965504e0790), (5, 1, 5, 0x9e13b83e312f8d78), (2539, 1, 2, 0x606fbd4c3a20d951)] (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_62))))
lemma pr_206 : Pr v10 :=
  pc3 10304860 9 8357968
    [(2, 2, 2, 0x8fd478bf4d164376), (5, 1, 2, 0xa45fe41733b37f16), (29, 1, 2, 0x617bc7310837038f), (109, 1, 2, 0xee87278bd39ed64f), (163, 1, 2, 0xf3790db6a09c9822)] (acP pr_0 (acP pr_2 (acP pr_9 (acP pr_25 (aoP pr_30)))))
lemma pr_207 : Pr v11 :=
  pc3 3871654 9 2265164
    [(2, 1, 2, 0x114c59f4d11578a81), (1935827, 1, 2, 0x151c399223c798907)] (acP pr_0 (aoP pr_123))
lemma pr_208 : Pr v12 :=
  pc3 40028820 9 35869740
    [(2, 2, 2, 0x4925048d58427aaa9a), (3, 1, 2, 0x163da0c86fc1b46d8), (5, 1, 2, 0x69002ce444fbd10a4c), (13, 1, 2, 0xf97ce3e2caaa80b54), (19, 1, 2, 0x626ec3a2d55d7cd3d0), (37, 1, 2, 0x4df12704a8478970aa), (73, 1, 2, 0x1735a25a54213dec46)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_5 (acP pr_7 (acP pr_11 (aoP pr_19)))))))
lemma pr_209 : Pr v13 :=
  pc3 66751984 10 55712120
    [(2, 4, 3, 0x61002b3d2f3f3ddc9b8), (13, 1, 2, 0xae32c7cf66894002ceb), (320923, 1, 2, 0x2d3a91f5c4b9511ee34)] (acP pr_0 (acP pr_5 (aoP pr_106)))
lemma pr_210 : Pr v14 :=
  pc3 57395520 10 46538506
    [(2, 6, 11, 0x6e401fcefcffd5e1ae0), (3, 3, 2, 0x310b89958ac4ed395f1), (5, 1, 2, 0xa285e5748bacfcda82c), (7, 1, 5, 0x91328efc6769d8cd96b), (13, 1, 2, 0x5dbdd6dede5ad1974b6), (73, 1, 2, 0x9a29b04417fbaf2272b)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_5 (aoP pr_19))))))
lemma pr_211 : Pr v15 :=
  pc3 516099056 11 297417194
    [(2, 4, 7, 0x155bbd3d9ef8936db5928), (11, 1, 2, 0x1842d2d5b7fb14e947015), (17, 1, 2, 0x352f5d117c85b0714560), (181, 1, 2, 0x10567b008e63f395aaceb), (953, 1, 2, 0x1eabb4c6bfa7e006d1cf6)] (acP pr_0 (acP pr_4 (acP pr_6 (acP pr_31 (aoP pr_48)))))
lemma pr_212 : Pr v16 :=
  pc3 288121674 11 60104579
    [(2, 1, 2, 0x80447ed238f0580538319), (3, 1, 5, 0x16c95d9311c096e3b5594), (53, 1, 2, 0xfd486d31e0ec142614852), (906043, 1, 2, 0xd207080f163a132cba4b0)] (acP pr_0 (acP pr_1 (acP pr_15 (aoP pr_112))))
lemma pr_213 : Pr v17 :=
  pc3 992079843 11 109531063
    [(3, 1, 2, 0x161f0d33cd91422e9a7b17), (1607, 1, 2, 0x1d86ba764b1d4ebf40e87c), (205783, 1, 2, 0x17331d66dae769fa438267)] (acP pr_1 (acP pr_56 (aoP pr_101)))
lemma pr_214 : Pr v18 :=
  pc2 v11 11
    [(v11, 1, 2, 0x5bed256a055e3919a37eed)] (aoP pr_207)
lemma pr_215 : Pr v19 :=
  pc3 1643853930 12 887181316
    [(2, 1, 3, 0xffffffffffffffffffffff), (3, 1, 3, 0x1a32fc218e31125fcdcd14a), (5, 1, 3, 0xa267b26049224e97bcfcd3), (17, 1, 3, 0x1d82a9444f6253b8d5f4c7e), (23, 1, 3, 0x1cd8ddaedc2034889f06354), (353, 1, 3, 0x308601e0ca9a5e0ad9b749), (397, 1, 3, 0x823aee0903a949357f893)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_6 (acP pr_8 (acP pr_39 (aoP pr_40)))))))
lemma pr_216 : Pr v20 :=
  pc3 1153521603 12 840574466
    [(3, 2, 3, 0x4a2b80228f6b1611eec6cf1), (13, 1, 2, 0x3d7d36402c9e47861a54ea4), (29, 1, 2, 0x8792648adb9ad76e378fef), (109, 1, 2, 0x258d41b22903e9c2cf91fca), (3119, 1, 2, 0x3d7bc1bc3d5aca265b92b72)] (acP pr_1 (acP pr_5 (acP pr_9 (acP pr_25 (aoP pr_66)))))
lemma pr_217 : Pr v21 :=
  pc3 2072529900 12 1966954158
    [(2, 2, 2, 0x48b6aca141fb6a2b1f8d5e2), (3, 2, 11, 0x3d9c121d085ada21f8ee886), (5, 2, 2, 0x6316bc3dea2416db3417163), (7, 1, 3, 0x90e68ecc1d378243398d7bc), (61, 1, 2, 0x252216b34e0dffda69fd62d), (5393, 1, 2, 0x672c5f6a7146fb6f6e31c38)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_17 (aoP pr_70))))))
lemma pr_218 : Pr v22 :=
  pc3 2812102482 12 23198084
    [(2, 1, 2, 0x16d430d273d246aa6dd0539d), (3, 1, 5, 0xf512e2448344364a13c4111), (7, 1, 5, 0x1fbd9fa67a979216bdd798c8), (1151, 1, 2, 0x1491da035a768f2836973671), (58171, 1, 2, 0x13344591b809f7fbd40712f4)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_51 (aoP pr_88)))))
lemma pr_219 : Pr v23 :=
  pc3 13014175140 13 5044483216
    [(2, 2, 2, 0x72c95bd86321e38cb6ce6682e), (3, 2, 2, 0xc0d2ed54016168726166dfa3d), (5, 1, 2, 0x9dbcc20b2ba4f64215a2f14ef), (29, 1, 2, 0x2f6d18b14564b5a073d3d77d), (67, 1, 2, 0xf1a5caea83c167ac383ecb3f), (127, 1, 2, 0x753e7728faffc7e634df75fe9), (293, 1, 2, 0x5fc04ca75dd4a1f1a094c96d1)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_9 (acP pr_18 (acP pr_26 (aoP pr_35)))))))
lemma pr_220 : Pr v24 :=
  pc2 v20 13
    [(v20, 1, 2, 0x17d81367c7de9e5751899aed2c)] (aoP pr_216)
lemma pr_221 : Pr v25 :=
  pc3 163115731548 14 73650450352
    [(2, 2, 2, 0x2c47a9ad66e24d169379cf6de36), (3, 2, 2, 0x280152e05580db2e54078837504), (7, 1, 2, 0x4729c354f2ef819ddc19d8f3cbd), (11, 1, 2, 0x3eb16c6ab0bf1dd4ea340e576d), (73, 1, 2, 0x28a07ead4947d53377882e54ced), (463, 1, 2, 0x34e66870fa3c244add855e736c4), (1741, 1, 2, 0x3796dd13ef70d6d83d5546c238)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_19 (acP pr_42 (aoP pr_57)))))))
lemma pr_222 : Pr v26 :=
  pc3 186927321672 14 106391511058
    [(2, 3, 5, 0x800de072dc7befaad1080fa894c), (3, 4, 2, 0xc616519f9c1b842bab4fa8251ae), (7, 1, 2, 0x360977e796b62591f449299dbc0), (13, 1, 2, 0xfa237efce12d7aeeb588b9f54c9), (19, 1, 2, 0x3d70a3e619f509fd2b35612879e), (166841, 1, 2, 0xc8013f2f5cf934f78bec81fe602)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_7 (aoP pr_99))))))
lemma pr_223 : Pr v27 :=
  pc2 v17 15
    [(v17, 1, 2, 0x694ac5aa4e7aa5efd620054c5df51)] (aoP pr_213)
lemma pr_224 : Pr v28 :=
  pc3 333618915754403 15 26372054043505
    [(1304231, 1, 2, 0x55e109135badb8a5de713d2a536cb), (255797413, 1, 2, 0xd2b59116fff13b925d5932e9ab37)] (acP pr_117 (aoP pr_148))
lemma pr_225 : Pr v29 :=
  pc3 46540253655131 15 24865718246449
    [(1540151, 1, 2, 0x1ed18c5efd41692078aac1d7749d5), (30217981, 1, 2, 0x1e307435510414b24640b5e739444c)] (acP pr_120 (aoP pr_138))
lemma pr_226 : Pr v30 :=
  pc2 v28 16
    [(v28, 1, 2, 0x14676f8a96d90f17f89de6754f8a50c)] (aoP pr_224)
lemma pr_227 : Pr v31 :=
  pc3 0xbd3a38ac56d 16 0x99fa7dd21ae
    [(0xbd3a38ac56d, 1, 2, 0x151fe3eb05e6f3776fe01164bac08f2)] (aoP pr_186)
lemma pr_228 : Pr v32 :=
  pc2 v29 17
    [(v29, 1, 2, 0xae921735ecde323b99ad32ec0a66ffb49)] (aoP pr_225)
lemma pr_229 : Pr v33 :=
  pc3 0x2bb1d40efc3f21 18 9782206412114392
    [(0x2bb1d40efc3f21, 1, 2, 0x1d2ca4cc13f57b390022e8a627640a4eca1)] (aoP pr_194)
lemma pr_230 : Pr v34 :=
  pc2 v30 18
    [(v30, 1, 2, 0x1e7cfe7181758482425ed030a8c01cc17d72)] (aoP pr_226)
lemma pr_231 : Pr v35 :=
  pc3 561731373148572 19 433299645381796
    [(2, 2, 2, 0x32fce1cab2de9c732b41e3cca7340da04c6f2), (3, 2, 2, 0x144c4c8e9794559e9ca324d3253a9c3c60666), (11, 1, 2, 0x5f357d66482d4f54ee2e34b2f9c730754f5ae), (17, 1, 2, 0x65e9c9e85996cf36dab1a3b83eb96edd89d8a), (83441974621, 1, 2, 0x15bff419d15f4cce375a3668c6a378116b0d4)] (acP pr_0 (acP pr_1 (acP pr_4 (acP pr_6 (aoP pr_169)))))
lemma pr_232 : Pr v36 :=
  pc3 0xb798ac0bca350 20 0x88edf20de57ed
    [(2, 4, 5, 0x1576c86b84b00a7e5267550a4ddd1dc4dad6d58), (11, 1, 2, 0xbe399785e3d71874e340df6667e6d6842a4464), (61, 1, 2, 0x50b7c5b85e899fb51d7ab3e77005fe595ad6a2), (103, 1, 2, 0xcf456392d2bedfa1f3a4217d676849283f2fed), (311, 1, 2, 0x89c7a0b319d3afe5538e4aab975972e2768b65), (9391691, 1, 2, 0x171d5ab479a470074343e59f66c07f4706e19c2)] (acP pr_0 (acP pr_4 (acP pr_17 (acP pr_23 (acP pr_36 (aoP pr_130))))))
lemma pr_233 : Pr v37 :=
  prime_of_morr_cube (F := 0x8438afed44f9d6) (d := 3) (invD := 0x21a352938f01477db666634badc402a344f977826) (t1 := 0x5969be164ddb23) (t2 := 0x2acef1d6f71eb4)
    rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 3 v37 2 1 2 1 11 11 v52 0 false v53, entry 3 v37 3 1 0x2e935ea4ed643b9a5f03ebf2a1d4526be9596a65d 0x3e19d38691dafa23295a8fee2d1b188fe1cc8ddd0 11 11 v53 v54 true 0x28f717a539fe21d787394e65fb223304c285afb7, entry 3 v37 7 1 v55 v52 11 10 v60 v61 true 0x376c854e33c060b8d47b6bbb761a032b487097b2f, entry 3 v37 13 2 v55 v52 11 10 v62 v63 true 0x352c568055acdbb81534a4edc42b541f9fc242d45, entry 3 v37 53 1 v55 v52 11 10 v64 v65 true 0x26362d3579213aebeb9ce261004ab3892c8c7336f, entry 3 v37 79 1 v55 v52 11 10 v66 v67 true 0x24b1fd44527261888d20ddd0394c77369c651e745, entry 3 v37 919 1 v55 v52 11 10 v68 v69 true 0x55551d5cd00d8a7635deb1161ebb0b5814fd48c3b, entry 3 v37 1091 1 v55 v52 11 10 v70 v71 true 0xd5357ab82ad4ee1c85df73270edc0bdc6479a1a4, entry 3 v37 1249 1 v55 v52 11 10 v72 v73 true 0x22c5aa1a6e41514cdc11381cc1591ce1e45a3cb35] rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_15 (acP pr_20 (acP pr_47 (acP pr_49 (aoP pr_52))))))))) rfl ⟨⟨ltB rfl, ltB rfl⟩, ⟨ltB rfl, ltB rfl⟩⟩
lemma pr_234 : Pr v74 :=
  pc2 v31 21
    [(v31, 1, 2, 0x8a9e18db12288ad770f79d15cab5d455ede431a33)] (aoP pr_227)
lemma pr_235 : Pr v75 :=
  pc3 0xcf3be57be60250 21 5363306005629056
    [(2, 4, 19, 0x2177c646b3e96f5584157609c753d0f726385390b8), (3, 2, 2, 0xb272819974da00077680d5cecef758e0ba0173203), (5, 2, 2, 0xaa565bbe9a4ed32e68b127031d79ecc96f265896d), (11, 1, 2, 0x2787cf2ac9f3baa3a3996fc85f169d8b835cee08c1), (41, 1, 2, 0x169c2d3e66bd601423464daedef646f53c4bf2271c), (35927061463, 1, 2, 0x2ae48ee2d13f742559a4965e9f126ac09ef65db6ec)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_4 (acP pr_12 (aoP pr_165))))))
lemma pr_236 : Pr v76 :=
  pc3 0x2eb6fd035f14ca0 22 0x1eb8ceb56691516
    [(2, 5, 17, 0x863458a437c34fe29761d893d41031700042dbdc9d0), (3, 1, 2, 0xa3f78625dbcfcebe83417d04b3e59fb6bfddd70152b), (7, 1, 2, 0x5c51a5dbc146bda2f5725774a19b49b6b56cec75593), (11, 1, 2, 0x6dc0ab88f5fcf5508fa8fd9fc4bcaa02819c5efe897), (19, 1, 2, 0x20a21fc6960f0f040ecf71fb13df8f4064bbfa9b8a8), (127, 1, 2, 0x59a809053ddb622179587dafa65822e3ea350efdcc), (11794919231, 1, 2, 0x5a78149301da5e47444f2880eafb5501cf4d61b2291)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_7 (acP pr_26 (aoP pr_164)))))))
lemma pr_237 : Pr v77 :=
  pc3 0x6ee2ad1ebae87e3 22 9033887823163338
    [(3, 1, 2, 0x133d94890b911709aad7854b92c02d997ea5e18b983a), (13, 1, 2, 0x18b84348d4e93146b29141099d55759c3de677c32742), (0x2d7dd0dea893e5, 1, 2, 0xc62c17592662529a7499a72c5d88eaa37c1935ebf6e)] (acP pr_1 (acP pr_5 (aoP pr_195)))
lemma pr_238 : Pr v78 :=
  pc2 v32 23
    [(v32, 1, 2, 0x58e8d46033005c3964183f02428462d990f32b3aacb37)] (aoP pr_228)
lemma pr_239 : Pr v79 :=
  pc3 0x1f1a14d207ca78c8 23 0x16671e4781e57184
    [(2, 3, 23, 0x2ef05c36bb2afb491b2351834d8a80497098f6a6b5e1fc), (3, 5, 5, 0x33face24b707f8ca4ae274dbf269ed3cdb1aae8f7607be), (7, 1, 2, 0x2aafab2bdad2dd47ec7bbaf0a837b25ba96ebe24da46b5), (11, 1, 5, 0x1f5c551a50fe03fdcb600f2f799be564f7a69e76a03ced), (17, 1, 2, 0x2a7578173aa14926c8237deab5381dc3ee40134db7baa9), (37, 1, 2, 0x1c95d3f995914a83458738cfe739d1c88242e169591c5d), (97, 1, 2, 0x2e92a508b8d9647b0bcde00d672b2675c2fe9c533ed7d0), (1123, 1, 2, 0x5a3acf5de1183528d22d5bba77e0aff994f9dbe65449c2), (218513, 1, 2, 0x5b69f08bc7a018bffde3d8b9b906815033f21b3e06c8e8)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_6 (acP pr_11 (acP pr_22 (acP pr_50 (aoP pr_102)))))))))
lemma pr_240 : Pr v80 :=
  pc3 0x750ff95d85f71cf6 24 0x47c9c355240207da
    [(2, 1, 3, 0x887f67d35c0f18463aecfd39566adbe22b5eefd1d958dab), (3, 1, 2, 0x1b28074d7aad4584c3f1d75cb1918ccf088fb10c6056d75), (7, 1, 2, 0x580eba6367c05041762d6252d665c9e905f3e88380ee6ca), (23, 1, 2, 0xdda05ddaac6683aab5fd747fe15ebce71734832c607c0d8), (43, 2, 2, 0x10c593e4f2ca1c8ebd0c0ccf8f2c81c96a63f8e81f069637), (1453, 1, 2, 0xa4bb6ea94a56a222582ff01870f3cc24172c27b3dfca3d8), (3250255669, 1, 2, 0xb7bc1ea06249d385aaee95622390eff02dd83f2b1189c45)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_8 (acP pr_13 (acP pr_54 (aoP pr_159)))))))
lemma pr_241 : Pr v81 :=
  pc3 0x2f6d00e9e8432bec8 25 0x1127a7d85e7fba123
    [(2, 3, 17, 0x92654e260c93d6db453baa43485ddde3a2946b21b8458545c), (3, 1, 2, 0x9fe68e6c70f9bd921e164289d4fb51a205967ef996aa56788), (5, 1, 7, 0x5f4311f6959dd2bc8097330f8caaddb06b6d64a5491d0d48b), (13, 1, 2, 0xbd522f1f323207fb9415de2209301270572cd288a2cddd1fd), (19, 1, 2, 0xbf98fd63aee9865811fef9cd5392e424c540c5c2a8b72b973), (37, 1, 2, 0xae62e88c43b3e1259212e645518df29a3bad21b6bddccb2a3), (223, 2, 2, 0x64b2f75174011a9c9b942a623d89becfd5d9c2b0119ab3b2c), (1002593101, 1, 2, 0x8fb9d58bf1b539f7389d092dc3d410c33577ba1b59550322f)] (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_5 (acP pr_7 (acP pr_11 (acP pr_32 (aoP pr_155))))))))
lemma pr_242 : Pr v82 :=
  prime_of_morr_sq (F := v36) (d := 5) (invD := 0x12379db7711c20eb149b1c5c073a6202e98ac78a84ede6569f813) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 5 v82 v36 1 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec47616 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec47617 14 4 v83 v84 true 0x10b754894d7b61318b909157c8ddf042d5d5d649592d784fe272d] rfl (aoP pr_232) rfl
lemma pr_243 : Pr v85 :=
  pc3 0xcc0bf14b9bc27a704d 27 0x9e88f78f304ad0f35a
    [(3, 1, 2, 0x5a358cc07cd0ea2428de100f56f7da3f795907eab4c6d9b9fdf9e5), (31, 1, 2, 0x80f8401f5fc3868df06de243776e3d70afd64378455bb23d381be), (2957, 1, 2, 0x2a5e5f257d373c73bc5e0b9abaaecfab0d68920991778214114e64), (0x30a071d5a25eb5, 1, 2, 0x29ec0378fa1c521d351adf13d336d8d3bd7f998589f94ac74f9176)] (acP pr_1 (acP pr_10 (acP pr_65 (aoP pr_196))))
lemma pr_244 : Pr v86 :=
  pc3 0x14f65d8bdf3e2e52572 27 0x471d0b2008b4aff2bf
    [(2, 1, 3, 0x5bf87f32ceac26c9e14e1ff65274b38daec263deed2585ddadd3a3), (5, 1, 2, 0x6d5c071dcce5cfe442f3b7d5bedcc62b69d33b6ac3c68ec6dbec4b), (19, 1, 2, 0x9788371862f97501dff9a9c05f109b85686e585669df8a08adfd54), (17807, 1, 2, 0x30a0243146151f331232f349a365d1537188aea97d17ad42be2d14), (29583121, 1, 2, 0xa1e75328e87d415d63703896cd407ae388d546fb56fe3ee593b62), (61814681, 1, 2, 0x3c623237317263e48f785db6f247cb8296f1c4d2b4ce791341763c)] (acP pr_0 (acP pr_2 (acP pr_7 (acP pr_77 (acP pr_137 (aoP pr_142))))))
lemma pr_245 : Pr v87 :=
  prime_of_morr_sq (F := v86) (d := 11) (invD := 0x2e8b52ed482016b44835cfc4622c1fd32a8a4fd7541f2e8e57057c3d19e) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 11 v87 v86 1 0x19996d9c1ade72e327b732459c651180f0ff45833b112667e30fd1219b06 0x19996d9c1ade72e327b732459c651180f0ff45833b112667e30fd1219b07 15 2 v88 v89 true 0x1dbc69cc875b02bd43aef947ce0e4f22229747fb3c3a140002a1588f0359] rfl (aoP pr_244) rfl
lemma pr_246 : Pr v90 :=
  pc3 0xd39c46c19a4209484a4b 30 0xa33188a3b24af4105210
    [(3, 1, 2, 0x46915de0d781d28bffdbc5fbade41df8b099d45eaf8f12f688719c1e7127), (5, 2, 2, 0x2b5b680a7a49393c37f0a0229c734d463787c8ce2a0eb3c10db84175d5a0), (77787881659, 1, 2, 0x2b1039963cb9a03a3ff3329716d977dc023d462f0cf4b370d22e9adefaca), (171286683251, 1, 2, 0xb422e12f7ebfd4a7fddef7c2c6c1ece23953183f97933e4ab602347817)] (acP pr_1 (acP pr_2 (acP pr_168 (aoP pr_171))))
lemma pr_247 : Pr v91 :=
  pc2 v82 34
    [(v82, 1, 2, 0x2a01f091b4dcec3708e44b4efb8420d4611529ea288e48251595bee2e88d1c5b7d4)] (aoP pr_242)
lemma pr_248 : Pr v92 :=
  pc3 0x12e43bd13259ec2b501dbf6a 35 0x113d2cb91456cdfe6d018c93
    [(2, 1, 2, 0x61ef533a26c7c8ad77fb934b77ec808708c28aed203341462558a2cdc428b50b2bcf1), (3, 1, 2, 0x5198617f62783c4d39615953f1a1cb8138320ec870eb197f7c68d0ac0dd04d0f9a3af), (151, 1, 2, 0xd48cd9da49a83cf7fa0b63f7fea63f893ad4fbb6f5fc6158b639f83636b2b6b730b9), (504608960771, 1, 2, 0x83cf15d89efb8391c6a62e1490936c1c23bd9421ca13836b355a3f28abed656c38277), (0xba1954f38bb, 1, 2, 0x8c8987143e93d3dd3e7bd45b2d54b22773fbb6946845842c5b76dd28a81b839bbb5a8)] (acP pr_0 (acP pr_1 (acP pr_29 (acP pr_175 (aoP pr_185)))))
lemma pr_249 : Pr v93 :=
  prime_of_morr_sq (F := v90) (d := 3) (invD := 0xaf684cd49c3df607c1da84579f4c2b65ccd9c3f47afe504171364a3be5cdf8e132c4d4b9b5) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 3 v93 v90 1 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168d 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168e 19 4 v94 v95 true 0x5dc69942ad5bf7e6e9c708ebfc99883fa01ee11b13cf8d62d03345dafb707046e813b78fd] rfl (aoP pr_246) rfl
lemma pr_250 : Pr v96 :=
  prime_of_morr_sq (F := v91) (d := 3) (invD := 0x734c014e3c160da5ccd8067505b5a888340206b773b64ddffb597add43573eba37acdc9a536b927f7a096) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 3 v96 v91 1 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1bf 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1c0 22 5 v97 v98 true 0xed50b5d4e93204a00a9b824075251e38af7f8230a15eddfbe4b69e133f0c7cba4a0e948ca4505582be75b] rfl (aoP pr_247) rfl
lemma pr_251 : Pr v99 :=
  prime_of_morr_sq (F := v96) (d := 2) (invD := 0x25a9b3ed2e60b435490a111bf9fd772d7dfd2971ad2c6d304a7b1ac2871f5fdd946fd78fe98003bae43d4e3e) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [entry 2 v99 v96 1 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c78 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c79 22 1 v100 v101 true 0x4149c02f20fba133eb57b64034111bfa35ce0af6326680119ba9baee9a2a7df078d8a127e7f4797a3e327873] rfl (aoP pr_250) rfl
lemma pr_252 : Pr v102 :=
  prime_of_comb (F1 := 0x35efdf93227e7c08738111) (F2 := 0xbf4ada9629b380fd05126fa) (M := 0x284dbd334efddf6537ad06043968a04ddbbca0c55909a) (r0 := 0x64086f98292501976ffaa829d5db52433882a889e117) (fuel := 45) (d := 13) (invD := 0x1d7feb5c121501aa05761bcd727eb0bd7e6969aee5a8a739fafd03621167a71a0976d9d53afe84ae6cf10bd6d)
    rfl (ltB rfl) (ltB rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 0x35efdf93227e7c08738111) (a2 := 0xbf4ada9629b380fd05126fa) (u := 0xed645f791b9e537b0d17db) (v := 0x42ef7129d3a7b1545c03e) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (ltB rfl) rfl
    [(3, 1, 2, 0x2b635c551447a7cf1bfd78090eeb4d13a5a2fc197fb133a8339c34737bf111aa848077e11114d70105451994c), (5, 2, 2, 0x2270acaeb0ddb288eaae56b404ae085cd9b49cc96a28c99956a1944d152ef5e0709e610d5e2b2a7c0b524d082), (7, 2, 3, 0x2047ef581fc388e62a026b152cc62410ca87193f07f5f0521f710f27a5eb94b48cf6838e129718ea8d16304a6), (29, 1, 2, 0x95341a52dbba1093e33fb3131fad3a8c082ef2c68a13c0e5492a7680d28b21130384cea8be54f9eaecd7b1ee), (43, 1, 2, 0xb956423f1d00cf014effdf77bf3f37d63816878754dc46d7a003389c403d45da501130e6cb41ed934cc6616e), (79, 1, 2, 0xfde69363ca2a99a31441cad0d0a463c9d83f1c569e058840ed48c72ec7a44a966a9a4181a8930ef8c5a17546), (709, 1, 2, 0x3fac71436b34d75fbe6f918f8042af27146a6cc27152e862abc18b35720e9bd459cb77c558b97cc0c1817b53), (0xe70a8f998d77, 1, 2, 0x282f054f8741d9acf073de0d7dbf642ed7807883b67bd6cef24b0d371c5839b6befa8be46e4836f2fd0a88421)] rfl rfl (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_9 (acP pr_13 (acP pr_20 (acP pr_45 (aoP pr_192)))))))) rfl
    [entry 13 v102 2 1 v103 v104 23 23 v105 0 false 0x17f7ef3aceb1115a246ff696ed06ef99f6b5a5de1a9907df1bed92bfae2437c527b090fd3feecbcdb883d99e8, entry 13 v102 107 1 v106 v107 23 22 v152 v153 true 0x19be12abed1dd81273d27a7a24b0ec57058e612fa1134c3ee69cedc931008f1b16675ad64c1780f22bd361aa9, entry 13 v102 3866333 1 v106 v107 23 21 v154 v155 true 0x1cc141cc676e6c5dba80ffa441f830bcc6b18aa803a0177150e2678399baec5241923bde6190cc15d416ebbcb, entry 13 v102 7275479 1 v106 v107 23 21 v156 v157 true 0x2681452f0d75dfb58507cc772862a5cffe91b8e245c5b8a27672a6d68f3513ae6cf97aa8e1138758c293fa9f9, entry 13 v102 614671002901 1 v106 v107 23 20 v158 v159 true 0x1bc352f98fb1c7d4325e6a3f02e39176bdf559d43f3590945a40b4b13977b1e227f1adefaa937c42a38e522e5] rfl (acP pr_0 (acP pr_24 (acP pr_126 (acP pr_127 (aoP pr_177))))) rfl
    (Or.inr ⟨ltB rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)
lemma pr_253 : Pr v160 :=
  pc2 v92 46
    [(v92, 1, 2, 0xc201d16766de480dda7682089ce277e91447e4795dcace74c489b066d5598078cf05e324be90cb460d91342633e)] (aoP pr_248)
lemma pr_254 : Pr v161 :=
  pc3 0xde936dcd2490301e51964ead86b210e96e 51 0x9d2024650cbcd1af6698c784737fa29594
    [(2, 1, 3, 0x11bbf15673c3a2cc9d481ddb7ac67bd6da9d3b52d34fd048511927bcc6c02789c58d75d67d54174ff14a8d044780653718b4d7), (3, 3, 2, 0x2cf6507d830aa8e5c2fa723c75c22c8f50c83718e020c4f6aed9d5f61b8b6820fc5e9c1eb040a614c06c1cb785bd25cf7cd08), (7, 2, 2, 0xeb8fe6f538de702173e11aed48dc5015d934fe1684a6f7aa87f29c9c8c85d125f09dec9c7f47876aaad733ebd8fc24b96593f), (13, 1, 2, 0x1aac8f1cd4e70baf05a901e29abb960774b4191c0d5281365fa4958e52e05260c65921b0d781dae8e11e3939a98bd33c87dfa3), (19, 1, 2, 0x206516d0687588fed4474e0a6ca23ed447193ca179b61f39d954e9ecfe188dc9ac033be8747cfe58f888a0713060d7f37cdbe5), (23, 1, 2, 0xf795eea7395474f4f609bff9ccb562a0f8fa39370372a4995c6b15c93e51e1186b76c8485c20228bccf4dfd3154771ed298dc), (37, 1, 2, 0x8f2fff7b989b7c9a48db58341c36bfa0fe74ff41b4ee6981077a0fba458f342b0bc0c5179ed0b59f3600aaaaf731b44e0635), (47, 1, 2, 0x2005fedfd9d85bbd2744cd6a357a3a3effaa4ff0393fa37a9773cf872881c04147ed22d1dbb88968887fb14baa0bc6f64b87de), (6163, 1, 2, 0x168e8573f6e547adb2bdd54d09f6025a6ad65b4651254e18109d2f9bec491482a13615e563276c9f19065804dd1fa251cbfca), (626752201, 1, 2, 0xb27dfc5787b4fdb0aab49950a4759f6156b312f7ad2ff74f45322197ba376937b7c773a31a7ee858671d49356672a92be4a62), (0xa68ddf17b496fbd, 1, 2, 0x21cf190b3d773e291a30c8c7fdf7b26225f9b372fef6af5218a4b9ce5d72f561761bfcbddfba323fd914ff63fcc726d89db3a2)] (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_7 (acP pr_8 (acP pr_11 (acP pr_14 (acP pr_72 (acP pr_153 (aoP pr_200)))))))))))
lemma pr_255 : Pr v162 :=
  pc2 v99 56
    [(v99, 1, 2, 0x281b01e559515a3234e67658d6a634d36da6db12cd7b35b4f0abedce316e76f5b42d0c5a79a1647586df612cfa5ed99a0a2841419d4fcd90)] (aoP pr_251)
lemma pr_256 : Pr v163 :=
  prime_of_comb (F1 := 0x3ace16eca8385503f9e13d1a921d2d) (F2 := 0x4926b2e9a60cc927a7ee25f30368) (M := 0x10cda839dac105b27b5f5364691f58b27fb36959bef8b909e1b46a6148) (r0 := 0x4b7074aeedc0627430ba634b40cd10ea4f72d22b2de21f81ffdb63bdf) (fuel := 57) (d := 3) (invD := 0xa05cd940daa2c6b234acd76cb8605fb3cdaf4d169ab5d4df20a472c5ee4c5e496262213967a91f9125ea9cc52c26c5578c45fc749ac4e94745)
    rfl (ltB rfl) (ltB rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 0x3ace16eca8385503f9e13d1a921d2d) (a2 := 0x4926b2e9a60cc927a7ee25f30368) (u := 0xa4351e6ca788d5c9c13a85f710b) (v := 0x8400f54953f9f61558f83a60ec7f6) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (ltB rfl) rfl
    [(5, 2, 2, 0x4adae5a0229484c86b3c5b3242f7c38203a5d498cd54145ee02f9b72c089a6609855860a9da657f5d7985db8fbfd7a3c6f3aa9ce9470d1ece2), (7, 2, 2, 0xcea6f517f22bf6fd06f3f82315e9af53f454aad7ffd3560e3c91b1159bebf84808bb431e1f2a580b02e7d60d370d79b6ff1b64b6a17251221d), (13, 1, 2, 0x36de40d4644c043ef4e53bd2100326207e928a8b512eb4fd4289eebf5b36d4d5f3aeaae3fcf52c585d0cc468bcf5ceac6902f54f5c99fe42cb), (17, 1, 2, 0x6a60afbc4917a6a908a2fc56918a1c9bf62c5da35df29dfaa6aea03f68f7d74411f2ff0544cc474c3aa17e3a01c6ad5092660c00c89ddd4779), (31, 2, 2, 0x2921ed73c7ffe4b39e05878b4b63d45dfffd95a594cc607a6a118006cdd0f71b83e874cb824a9cfbae1d30f16492f1703f75fc7b2c22de91ae), (97, 1, 2, 0xd1f70c771407d3938a702bdaed6f59eca7d4727b760d87c11d4ff80cfe351cae7ec423eaa0f7be794a1cd8ce27497230e4ba36f4366e7cb3de), (696438947153, 1, 2, 0xa9ddbd8ef8bb0e3adabd6fd5167e4aa8d305889a0405f2f23127fc680174a64f4307f5fb9ed7844fddf683ad707a0ccbf99ebe361ca4c98a7c), (0xfcce6105b99, 1, 2, 0x1239a5d006c4c6cd4e356fbc2521a7831660236891c301c6185b00d65ef5591791bf398bc94faca7e4bef9be99fbdd43c2df187390d9906db4)] rfl rfl (acP pr_2 (acP pr_3 (acP pr_5 (acP pr_6 (acP pr_10 (acP pr_22 (acP pr_178 (aoP pr_188)))))))) rfl
    [entry 3 v163 2 3 v164 v165 29 29 v165 0 false 0x7845a2f0a3fa1505a781a1918a4847c6da4379d0f4085fa7587b561472b946b709c998eb0dbed7acdc6ff593e11d1401a9347d577413aef573, entry 3 v163 47 1 v164 v165 29 29 v222 v223 true 0xeef365cab844e7b031f5ab359e241d6941bba1f126dcac8aab3899207d667ed5b0f9f11300d9e1d771eb81425dfaa978ba882aa6e1a46dfb72, entry 3 v163 2521 1 v164 v165 29 28 v224 v225 true 0xbf56b5f292081531a490458ea41eae59bc6cbc192f5b0ffa94d732de1746429f8bca893c2505e0fb93bf525dd073e72a4eb6cb0f98dc39e3fa, entry 3 v163 13896143 1 v164 v165 29 28 v226 v227 true 0x4964887a1683b8d1879ca45037a0ea6765c916a6632e9533b31b99ba90e264d7c4d483f7d19b20115505d43854c1f84984aa73820b8dbab8b6, entry 3 v163 208125523 1 v164 v165 29 27 v228 v229 true 0x36b4db2b638b94cc0ba6218790e7d603b5a2f5c24784be8ba3aa9a8831e08f10a655b77ca96e078869f42c14fd8f31a90dd08b465f23659a23, entry 3 v163 541203384023 1 v164 v165 29 27 v230 v231 true 0x17e48b929125f482a0c406092804cda2f796f03343f2b463d2e3865954c329214d66a6e2843efc7e03b2ca51dff29bf649661438684f23cde4] rfl (acP pr_0 (acP pr_14 (acP pr_61 (acP pr_133 (acP pr_146 (aoP pr_176)))))) rfl
    (Or.inr ⟨ltB rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)

-- ### 7. Witnesses for `2 ≤ n ≤ 100`

set_option maxHeartbeats 18000000 in
lemma main_proof : OMA.R_oeis_a250201_R1.H1 := by
  intro n hn2 hn100
  interval_cases n
  · exact wcP 2 2 [(1, 1), (2, 3)] pr_1
  · exact wcP 3 2 [(1, 1), (3, 7)] pr_3
  · exact wcP 4 2 [(1, 1), (2, 3), (4, 5)] pr_2
  · exact wcP 5 2 [(1, 1), (5, 31)] pr_10
  · exact wcP 6 2 [(1, 1), (2, 3), (3, 7), (6, 3)] pr_1
  · exact wcP 7 2 [(1, 1), (7, 127)] pr_26
  · exact wcP 8 2 [(1, 1), (2, 3), (4, 5), (8, 17)] pr_6
  · exact wcP 9 2 [(1, 1), (3, 7), (9, 73)] pr_19
  · exact wcP 10 2 [(1, 1), (2, 3), (5, 31), (10, 11)] pr_4
  · exact wcP 11 6 [(1, 1), (11, 313968931)] pr_150
  · exact wcP 12 2 [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (12, 13)] pr_5
  · exact wcP 13 2 [(1, 1), (13, 8191)] pr_74
  · exact wcP 14 2 [(1, 1), (2, 3), (7, 127), (14, 43)] pr_13
  · exact wcP 15 2 [(1, 1), (3, 7), (5, 31), (15, 151)] pr_29
  · exact wcP 16 2 [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257)] pr_34
  · exact wcP 17 2 [(1, 1), (17, 131071)] pr_96
  · exact wcP 18 3 [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577)] pr_43
  · exact wcP 19 2 [(1, 1), (19, 524287)] pr_109
  · exact wcP 20 3 [(1, 1), (2, 5), (4, 13), (5, 211), (10, 55), (20, 4621)] pr_69
  · exact wcP 21 4 [(1, 1), (3, 37), (7, 14197), (21, 8352709)] pr_128
  · exact wcP 22 2 [(1, 1), (2, 3), (11, 2047), (22, 683)] pr_44
  · exact wcP 23 6 [(1, 1), (23, v5)] pr_201
  · exact wcP 24 2 [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (8, 17), (12, 13), (24, 241)] pr_33
  · exact wcP 25 4 [(1, 1), (5, 781), (25, 1440528320401)] pr_179
  · exact wcP 26 2 [(1, 1), (2, 3), (13, 8191), (26, 2731)] pr_63
  · exact wcP 27 2 [(1, 1), (3, 7), (9, 73), (27, 262657)] pr_105
  · exact wcP 28 3 [(1, 1), (2, 5), (4, 13), (7, 2059), (14, 463), (28, 369181)] pr_107
  · exact wcP 29 3 [(1, 1), (29, 68629840493971)] pr_189
  · exact wcP 30 2 [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (10, 11), (15, 151), (30, 331)] pr_38
  · exact wcP 31 2 [(1, 1), (31, v0)] pr_156
  · exact wcP 32 2 [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257), (32, 65537)] pr_91
  · exact wcP 33 2 [(1, 1), (3, 7), (11, 2047), (33, 599479)] pr_110
  · exact wcP 34 2 [(1, 1), (2, 3), (17, 131071), (34, 43691)] pr_85
  · exact wcP 35 4 [(1, 1), (5, 781), (7, 14197), (35, 0x60d5d85bb3b5)] pr_190
  · exact wcP 36 5 [(1, 1), (2, 9), (3, 61), (4, 41), (6, 21), (9, 27721), (12, 481), (18, 11721), (36, 196917841)] pr_145
  · exact wcP 37 40 [(1, 1), (37, v81)] pr_241
  · exact wcP 38 2 [(1, 1), (2, 3), (19, 524287), (38, 174763)] pr_100
  · exact wcP 39 3 [(1, 1), (3, 19), (13, 1586131), (39, 134473349011)] pr_170
  · exact wcP 40 2 [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (20, 205), (40, 61681)] pr_89
  · exact wcP 41 7 [(1, 1), (41, v27)] pr_223
  · exact wcP 42 2 [(1, 1), (2, 3), (3, 7), (6, 3), (7, 127), (14, 43), (21, 2359), (42, 5419)] pr_71
  · exact wcP 43 5 [(1, 1), (43, v23)] pr_219
  · exact wcP 44 3 [(1, 1), (2, 5), (4, 13), (11, 175099), (22, 35839), (44, 2414250301)] pr_157
  · exact wcP 45 3 [(1, 1), (3, 19), (5, 211), (9, 1009), (15, 3571), (45, 204521695561)] pr_173
  · exact wcP 46 2 [(1, 1), (2, 3), (23, 8388607), (46, 2796203)] pr_125
  · exact wcP 47 13 [(1, 1), (47, v77)] pr_237
  · exact wcP 48 3 [(1, 1), (2, 5), (3, 19), (4, 13), (6, 7), (8, 97), (12, 61), (16, 6817), (24, 5521), (48, 41432641)] pr_140
  · exact wcP 49 2 [(1, 1), (7, 127), (49, v1)] pr_183
  · exact wcP 50 14 [(1, 1), (2, 27), (5, 166531), (10, 33671), (25, 0x303f3811eba3fb23a431), (50, v13)] pr_209
  · exact wcP 51 4 [(1, 1), (3, 37), (17, 17050729021), (51, v7)] pr_203
  · exact wcP 52 22 [(1, 1), (2, 43), (4, 925), (13, 0x1c7f270ac47549b), (26, 0x2420fa64e0eaaf), (52, v25)] pr_221
  · exact wcP 53 3 [(1, 1), (53, v16)] pr_212
  · exact wcP 54 3 [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577), (27, 397760329), (54, 377604937)] pr_151
  · exact wcP 55 13 [(1, 1), (5, 122461), (11, 0xf446556b35), (55, v35)] pr_231
  · exact wcP 56 2 [(1, 1), (2, 3), (4, 5), (7, 127), (8, 17), (14, 43), (28, 3277), (56, 15790321)] pr_134
  · exact wcP 57 34 [(1, 1), (3, 3367), (19, 0xaf52c8652c10518f1560d19f), (57, v78)] pr_238
  · exact wcP 58 5 [(1, 1), (2, 9), (29, 0xa14f07d736b90be55), (58, v10)] pr_206
  · exact wcP 59 3 [(1, 1), (59, v22)] pr_218
  · exact wcP 60 5 [(1, 1), (2, 9), (3, 61), (4, 41), (5, 2101), (6, 21), (10, 461), (12, 481), (15, 229741), (20, 263761), (30, 362581), (60, 179265994321)] pr_172
  · exact wcP 61 2 [(1, 1), (61, v6)] pr_202
  · exact wcP 62 2 [(1, 1), (2, 3), (31, v0), (62, 715827883)] pr_154
  · exact wcP 63 34 [(1, 1), (3, 3367), (7, 9904907167), (9, 4248740233), (21, 0x1c154f416ca27257), (63, v79)] pr_239
  · exact wcP 64 9 [(1, 1), (2, 17), (4, 145), (8, 10657), (16, 59823937), (32, 0x7954fe21e3e81), (64, v24)] pr_220
  · exact wcP 65 2 [(1, 1), (5, 31), (13, 8191), (65, 0x8425296b5bdf)] pr_191
  · exact wcP 66 17 [(1, 1), (2, 33), (3, 817), (6, 273), (11, 0xf2b8c3487b1), (22, 1571638859153), (33, 0x21cebac26c8daeab14c31), (66, v15)] pr_211
  · exact wcP 67 7 [(1, 1), (67, v80)] pr_240
  · exact wcP 68 3 [(1, 1), (2, 5), (4, 13), (17, 129009091), (34, 25854247), (68, 0x48ec17528a16d)] pr_193
  · exact wcP 69 2 [(1, 1), (3, 7), (23, 8388607), (69, 0x924925b6db7)] pr_184
  · exact wcP 70 3 [(1, 1), (2, 5), (5, 211), (7, 2059), (10, 55), (14, 463), (35, 115160837611), (70, 392943879511)] pr_174
  · exact wcP 71 18 [(1, 1), (71, v93)] pr_249
  · exact wcP 72 9 [(1, 1), (2, 17), (3, 217), (4, 145), (6, 73), (8, 10657), (9, 1166833), (12, 5473), (18, 420337), (24, 32950081), (36, 211834943713), (72, v14)] pr_210
  · exact wcP 73 47 [(1, 1), (73, v161)] pr_254
  · exact wcP 74 4 [(1, 1), (2, 7), (37, 0x3fff9c0452c5d4aab8d), (74, v12)] pr_208
  · exact wcP 75 20 [(1, 1), (3, 1141), (5, 723901), (15, 21292360261), (25, 0x1150f990816208312a93751), (75, v76)] pr_236
  · exact wcP 76 3 [(1, 1), (2, 5), (4, 13), (19, 1161737179), (38, 232557151), (76, v2)] pr_197
  · exact wcP 77 2 [(1, 1), (7, 127), (11, 2047), (77, v3)] pr_198
  · exact wcP 78 2 [(1, 1), (2, 3), (3, 7), (6, 3), (13, 8191), (26, 2731), (39, 9588151), (78, 22366891)] pr_136
  · exact wcP 79 8 [(1, 1), (79, v87)] pr_245
  · exact wcP 80 2 [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (16, 257), (20, 205), (40, 61681), (80, 4278255361)] pr_161
  · exact wcP 81 4 [(1, 1), (3, 37), (9, 6553), (27, 74266677577), (81, v26)] pr_222
  · exact wcP 82 17 [(1, 1), (2, 33), (41, 0xb0228ef104d7ea59d8998664432cd0523ac7937691), (82, v37)] pr_233
  · exact wcP 83 6 [(1, 1), (83, v85)] pr_243
  · exact wcP 84 14 [(1, 1), (2, 27), (3, 547), (4, 365), (6, 183), (7, 42664987), (12, 33853), (14, 6228223), (21, 39604980363859), (28, 41231186880157), (42, 46092033680239), (84, v21)] pr_217
  · exact wcP 85 2 [(1, 1), (5, 31), (17, 131071), (85, v8)] pr_204
  · exact wcP 86 2 [(1, 1), (2, 3), (43, 8796093022207), (86, 2932031007403)] pr_181
  · exact wcP 87 80 [(1, 1), (3, 18961), (29, 0x31618c235916ada61e386d8961ec1e860959925e8bbcf1), (87, v102)] pr_252
  · exact wcP 88 18 [(1, 1), (2, 35), (4, 613), (8, 188497), (11, 29996513771599), (22, 2815437325339), (44, 0x728962fde319492d6b04d), (88, v75)] pr_235
  · exact wcP 89 2 [(1, 1), (89, v19)] pr_215
  · exact wcP 90 2 [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (9, 73), (10, 11), (15, 151), (18, 57), (30, 331), (45, 14709241), (90, 18837001)] pr_135
  · exact wcP 91 4 [(1, 1), (7, 14197), (13, 65514541), (91, v34)] pr_230
  · exact wcP 92 4 [(1, 1), (2, 7), (4, 25), (23, 70274600998837), (46, 0x927b3e8fc9d), (92, v18)] pr_214
  · exact wcP 93 2 [(1, 1), (3, 7), (31, v0), (93, v4)] pr_199
  · exact wcP 94 12 [(1, 1), (2, 23), (47, 0x1624f97eabdaadd2be260c56063f60c4427903e8b9d), (94, v74)] pr_234
  · exact wcP 95 34 [(1, 1), (5, 6300031), (19, 0xaf52c8652c10518f1560d19f), (95, v160)] pr_253
  · exact wcP 96 4 [(1, 1), (2, 7), (3, 37), (4, 25), (6, 13), (8, 337), (12, 193), (16, 72097), (24, 51361), (32, 4338014017), (48, 3908032321), (96, v9)] pr_205
  · exact wcP 97 26 [(1, 1), (97, v163)] pr_256
  · exact wcP 98 2 [(1, 1), (2, 3), (7, 127), (14, 43), (49, v1), (98, 4363953127297)] pr_182
  · exact wcP 99 175 [(1, 1), (3, 91351), (9, 84708293380201), (11, 0x3cfccc7170a8cce9c08f), (33, 0x1ec50e0a3cc15bb9b678e415a1932c6f1b8a07), (99, v162)] pr_255
  · exact wcP 100 11 [(1, 1), (2, 21), (4, 221), (5, 61051), (10, 12431), (20, 162612781), (25, 0x5753baabbb37791bd1), (50, 0x18937925af9e799c11), (100, v33)] pr_229

end A250201H1Proof

theorem OMA.solution : OMA.R_oeis_a250201_R1.H1 :=
  A250201H1Proof.main_proof
