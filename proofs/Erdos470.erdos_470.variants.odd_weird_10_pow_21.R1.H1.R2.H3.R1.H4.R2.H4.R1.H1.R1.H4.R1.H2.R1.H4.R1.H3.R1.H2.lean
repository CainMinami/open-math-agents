import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
Fang, Theorem 1.1. Nine distinct primes, exact exponent 9 at 3, divisible by 5, no factor 7.

Order the nine prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
open Nat renaming
  mul_le_mul → mB,
  mul_le_mul_left → mL,
  mul_le_mul_right → mR,
  pow_le_pow_left → pL,
  pow_le_pow_right → pR,
  le_of_succ_le → lS,
  le_self_pow → lP,
  mul_lt_mul_of_pos_right → ltR,
  mul_lt_mul_of_pos_left → ltL,
  mem_properDivisors → mP,
  lt_of_mul_lt_mul_right → ltM

open List renaming not_mem_nil → nnL, forall_mem_cons → fC

open Nat renaming properDivisors → pDiv, odd_iff → odN, not_le → nlN, not_lt → ntN, mod_eq_zero_of_dvd → mzD
open List renaming nodup_cons → ndCons

open Nat renaming Prime → pN, dvd_of_mem_primeFactors → dP
namespace WeirdNineWithFive9
open Bool renaming and_eq_true → aT
open List renaming mem_cons → iC
open Finset renaming sum_insert → sI, sdiff_subset → dS

open List renaming all_eq_true → lT
open Bool renaming false_or → fOr, or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mulP, le_mul_of_pos_right → leMul, dvd_of_mod_eq_zero → dvdMod

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

variable {p a b n A q B w P S e R T U V t k i j m u v N lo r s d f g h x y X : ℕ}

abbrev Intervals := List (ℕ × ℕ)

abbrev Nats := List ℕ

abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e <;> simp [sigmaPE]

lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [sigmaPE, Finset.sum_range_succ, *]

lemma sum_divisors_prime_pow_eq_sigmaPE (hp : pN p) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    conv_lhs => rw [sigmaPE, ih]
    rw [sigmaPE, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sum_divisors_mul_coprime (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sum_div_split (hn : 0 < n) :
    totalD n = (∑ d ∈ pDiv n, d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma abundant_total (h : n.Weird) : 2*n < totalD n := by
  have a : n < ∑ y ∈ pDiv n, y := h.1
  have hn : n ≠ 0 := by rintro rfl; simp at a
  have := sum_div_split (Nat.pos_of_ne_zero hn)
  omega

lemma pseudoperfect_of_complement (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ pDiv n)
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, pDiv n \ T, dS, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def ValidIvs (S : Finset ℕ) (ivs : Intervals) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : Intervals → Intervals
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : Intervals}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, ValidIvs] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [ValidIvs, fC] at hacc
    rw [pushIv]
    split <;> simp only [ValidIvs, fC]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

def mergeIvsRev : ℕ → Intervals → Intervals → Intervals → Intervals
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : Intervals),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [mergeIvsRev, ValidIvs, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [mergeIvsRev]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine validIvs_pushIv ?_ ha | skip
    all_goals
      simp only [ValidIvs, fC] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def mergeIvs (xs ys : Intervals) : Intervals :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : Intervals}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : Intervals) (x : ℕ) : Intervals :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : Finset ℕ} {ivs : Intervals} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : Intervals}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def subsetSumIvs : Nats → Intervals
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

lemma validIvs_subsetSumIvs : ∀ (l : Nats), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (ndCons.mp h).1)
      (validIvs_subsetSumIvs xs (ndCons.mp h).2)

def containedB (ivs' ivs : Intervals) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : Intervals} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (lT.mp hc iv hiv)
  simp only [aT, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

lemma combine (hq : pN q) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ pDiv B) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [mP]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (leD hB dx).trans_lt (by simpa using ltR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := mP.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, ltL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

lemma sig_mul_pow (hq : pN q) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 87) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ totalD A → ∃ U ⊆ pDiv A, ∑ d ∈ U, d = t

-- The geometric bound leaves this list of possible third primes.
def choices : Nats := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def holes : ℕ → Nats
  | 11 => [2,7,22]
  | 13 => [2,7,11]
  | 17 => [2,7,11]
  | 19 => [2,7,11,26]
  | 23 => [2,7,11,22,34]
  | 29 => [2,7,11,22,26,67]
  | 31 => [2,7,11,22,26,38]
  | 37 => [2,7,11,22,26,34,71]
  | 41 => [2,7,11,22,26,34,38,67,79]
  | 43 => [2,7,11,22,26,34,38]
  | 47 => [2,7,11,22,26,34,38]
  | 53 => [2,7,11,22,26,34,38,79]
  | 59 => [2,7,11,22,26,34,38]
  | 61 => [2,7,11,22,26,34,38,83]
  | 67 => [2,7,11,22,26,34,38]
  | 71 => [2,7,11,22,26,34,38,67]
  | 73 => [2,7,11,22,26,34,38,67,71]
  | 79 => [2,7,11,22,26,34,38,67,71]
  | 83 => [2,7,11,22,26,34,38,67,71,79]
  | 89 => [2,7,11,22,26,34,38,67,71,79,83]
  | _ => [2,7,11,22,26,34,38,67,71,79,83]

def bad (w b : ℕ) : Bool := (holes w).contains b

def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

def short (w : ℕ) : Nats := [1,3,5,9,15,27,45,w,3*w,5*w]

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (98415*w % d = 0 ∧ d < 1082565)) &&
    (List.range 87).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

lemma small_table : choices.all smallOK = true := by
  rw [List.all_eq_true]
  intro w hw
  simp only [choices, iC, nnL, orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma small_row (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 98415*w % d = 0 ∧ d < 1082565) ∧
    ∀ b < 87, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

lemma shift_ok (hw : w ∈ choices) (b : ℕ) (hb : b < 87) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

lemma small_rep (hw : w ∈ choices) (hP0 : 98415*w ∣ B) (hB : 1082565 ≤ B)
    (hb : b < 87) (hbad : bad w b = false) :
    ∃ V ⊆ pDiv B, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ pDiv B := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dvdMod h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (subsetSumIvs (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (validIvs_subsetSumIvs _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core (hw : w ∈ choices) (hA : 1082565 ≤ A) (hP0 : 98415*w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ totalD A)
    (h2 : totalD A + 174 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 87) q
  have hml := Nat.mod_lt (t - 87) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 87 ≤ a ∧ a ≤ 3 * q + 86 ∧
      (b < 87 → bad w b = false) ∧ q * b + 87 ≤ t := by
    by_cases hbad : (t - 87) / q < 87 ∧ bad w ((t - 87) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 87) / q) ≤ q * 2 := mL q hb3
      have hqb : q * shf w ((t - 87) / q) ≤ q * ((t - 87) / q) := mL q hb2
      have hsub : q * ((t - 87) / q - shf w ((t - 87) / q)) =
          q * ((t - 87) / q) - q * shf w ((t - 87) / q) := Nat.mul_sub _ _ _
      exact ⟨87 + (t - 87) % q + q * shf w ((t - 87) / q), (t - 87) / q - shf w ((t - 87) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨87 + (t - 87) % q, (t - 87) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 87) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ pDiv B, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 87 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * totalD B < q * (b + 87 + B) :=
        ltL (by omega) hq.pos
      have e2 : q * (totalD A + B) ≤ q * (totalD B + A) :=
        mL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

lemma step (hw : w ∈ choices) (hA : 1082565 ≤ A) (hP0 : 98415*w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ totalD A)
    (h2 : totalD A + 174 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := mulP (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := leMul A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : totalD (A * q ^ (j + 1)) =
        totalD A + q * totalD (A * q ^ j) := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ totalD A := by omega
    have hmono : totalD A + A * q ^ j ≤ (totalD (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : totalD A * q ^ j ≤ totalD A * sigmaPE q j :=
        mL _ hXY
      have k2 : (totalD A - A) * 1 ≤ (totalD A - A) * q ^ j :=
        mL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ totalD A * q ^ j := mR _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact mulP hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        totalD A + q * totalD (A * q ^ j)
    · exact half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1770/1000 -/

lemma grow' (hw : w ∈ choices) (hA : 1082565 ≤ A) (hP0 : 98415*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * totalD A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 173 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 174 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1770 * A) ≤ q * (1000 * totalD A) := mL q hr
    have k2 : 13 * totalD A ≤ q * totalD A := mR _ hlo
    have k3 : q * 1082565 ≤ q * A := mL q hA
    have e1 : q * (1770 * A) = 1770 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1770 * (A * q ^ e) = (1770 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

lemma grow (hw : w ∈ choices) (hA : 1082565 ≤ A) (hP0 : 98415*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * totalD A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

def descB : Nats → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : Nats}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, aT, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma nodup_of_descB : ∀ {l : Nats}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine ndCons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, aT] at h
      exact nodup_of_descB h.2

def mergeD : Nats → Nats → Nats
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : Nats) : ℕ → Nats
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : Intervals) : Nats := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L859-L870 (via LTS Wiki)
lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [sI (λ h ↦ hv (ht h)), hs]
    omega

-- The sorted tail of small divisors supplies an initial interval.
-- A larger divisor may extend it whenever the translated interval touches it.
def buildInterval : Nats → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 300 then containedB [(87,high)] (subsetSumIvs (x::xs))
    else decide (87+x ≤ high-x+1) && buildInterval xs (high-x)

lemma buildInterval_ok {xs : Nats} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 87 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [buildInterval] at hc
  | cons x xs ih =>
    rw [buildInterval] at hc
    split at hc
    · exact validIvs_contained (validIvs_subsetSumIvs _ hd) hc _ (List.mem_singleton_self _)
    · rw [aT] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := ndCons.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact subsetSumIntervalInsert (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (of_decide_eq_true htouch) t ht (by omega)

def baseOK (P S : ℕ) (fs : Intervals) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 174) ||
    buildInterval ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 87)) &&
  decide (1770 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : Intervals} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1770 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ((divsS fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ pDiv P := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (lT.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dvdMod h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · obtain ⟨U,hu,hs⟩ := buildInterval_ok ((nodup_of_descB hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

lemma ndvd_mul2 (hq : pN q) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndvd_pow (hq : pN q) (hp : pN p) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure Covered (w A S : ℕ) : Prop where
  lower : 1082565 ≤ A
  member : w ∈ choices
  factor : 98415*w ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * totalD A

lemma extend (h : Covered w A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 13 ≤ p := by omega) (hsize : 5*p+300 ≤ A := by omega) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (leMul _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

lemma small_gap (hc : w ∈ choices) (hn : 1082565 ≤ n) (hd : 98415*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ pDiv n, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ pDiv n, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 87 with h | h
    · apply small_rep hc hd hn h
      by_contra he
      have hb : e ∈ holes w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11

def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok (hq : pN q) (hl : 13 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 13 → ¬ q ∣ i :=
    λ _ h k d ↦ k.not_ge (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
lemma wide_ok (hq : pN q) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wide
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i :=
    λ _ h k d ↦ k.not_ge (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, aT] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || x % t != 0 || (2*A*R+t) % S != 0 ||
    gN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

def residueTest (A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  let n := (t * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ 128) && (2*A*w % S == t % S) &&
    scan (λ j ↦ reject A S t (S*(j+1)-m)) n)

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clean_mul (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clean_power (hp : pN p) (h : 13 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
        · left
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
    exact aux.imp And.left And.right

lemma residue_false (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / gN (2*A) S)
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : gN wheel R = 1 := hw.1
    have H := ntN.mpr (mL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      mzD (dvd_mul_right t R), mzD (dvd_mul_right S T),
      decide_eq_false H, fOr, ← h, Nat.mul_div_cancel_left _ hs, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, mzD hg, bne_self_eq_false, fOr,
    aT, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mulP ht hr
  have hlim := mL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (t * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scan_ok hscan (i := k-1) (by omega)
  change reject A S t (S*(k-1+1)-m) = true at hj
  rw [sC hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

def first (i w j k b : ℕ) := 19683 * 5^i * w^j * k^b
def firstSum (i w j k b : ℕ) :=
  29524 * sigmaPE 5 i * sigmaPE w j * sigmaPE k b

def seed (i w j : ℕ) := 19683 * 5^i * w^j
def seedSum (i w j : ℕ) := 29524 * sigmaPE 5 i * sigmaPE w j

def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,9),(5,i),(w,j)]

lemma seed_sum (hw : pN w) (hw0 : 11 ≤ w) (i j : ℕ) :
    totalD (seed i w j) = seedSum i w j := by
  have h5 : pN 5 := by decide
  have hnw : ¬ w ∣ 19683 * 5^i := by
    rw [show (19683 : ℕ) = 3^9 by decide]
    exact ndvd_mul2 hw (ndvd_pow hw (by decide : pN 3) (by omega))
      (ndvd_pow hw h5 (by omega))
  have hpow : totalD (19683 : ℕ) = 29524 := by
    rw [show (19683 : ℕ) = 3^9 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : pN 3)]
    decide
  rw [seed, seedSum, sig_mul_pow hw hnw j, sig_mul_pow (A := 19683) h5 (by decide) i, hpow]

lemma seed_free (hw : pN w) (hw0 : 11 ≤ w) (hp : pN p)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ seed i w j := by
  unfold seed
  rw [show (19683 : ℕ) = 3^9 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : pN 3) (by omega))
    (ndvd_pow hp (by decide : pN 5) (by omega)))
    (ndvd_pow hp hw (by omega))

lemma first_sum (hw : pN w) (hw0 : 11 ≤ w)
    (hk : pN k) (hk0 : w < k) (i j b : ℕ) :
    totalD (first i w j k b) = firstSum i w j k b := by
  change totalD (seed i w j * k^b) = seedSum i w j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

lemma start_covered (hw : pN w) (hw0 : 11 ≤ w) (hmem : w ∈ choices)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (seed i w j) (seedSum i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 98415*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 19683) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < seed i w j := by unfold seed; positivity
  exact ⟨(mL 98415 hw0).trans (leD hpos hd),hmem,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest A S t

def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The final upper bound is always checked in expand.
def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

def afterQ (t q A S : ℕ) : Bool :=
  cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ below X Y 2 (r+2) || cut X Y t 2 (r+2))

def afterP (t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ t)

def row (w k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes w).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP t))

def startRow (i w j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^6) || below A S 6 (w+2) ||
    expand A S 6 (max 13 (w+2)) (row w)

def rowsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ startRow i w (j+1)) 7

def initial (w i j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^6) || below A S 6 (w+2) || trial i w j

def seedsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ initial w i (j+1)) 7

def seedBlock (w : ℕ) : Bool :=
  scan (λ i ↦ seedsFor w (i+1)) 11

def searchBlock (w : ℕ) : Bool :=
  scan (λ i ↦ rowsFor w (i+1)) 11

lemma scan_intro {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, aT]
    exact ⟨h n (by omega), ih (λ i hi ↦ h i (by omega))⟩

-- Separate kernel declarations keep the interval computations independent.

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock_ok (hm : w ∈ choices) : seedBlock w = true := by
  simp only [choices, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold seedBlock
    apply scan_intro
    intro i hi
    change i < 11 at hi
    interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock_ok (hm : w ∈ choices) : searchBlock w = true := by
  simp only [choices, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold searchBlock
    apply scan_intro
    intro i hi
    change i < 11 at hi
    interval_cases i <;> decide +kernel

lemma deficient_prefix (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dvd_mul_right _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

lemma cut_false
    (hA : Covered w A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 1082565) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  have hsm := leLt (mL A hpow) hc
  simp only [cut, decide_eq_false (nlN.mpr hsm), decide_eq_false (nlN.mpr hdef), hn,
    orB]

lemma geom_bound (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

def RatioCap (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p := by omega) :
    RatioCap v 1 (p^e) (sigmaPE p e) :=
  ⟨hv, by simpa only [pow_one] using lS (geom_bound hv hp e)⟩

lemma capMul (p e : ℕ) {v n N T : ℕ} (b : RatioCap v n N T) (hp : v ≤ p := by omega) :
    RatioCap v (n+1) (p^e * N) (sigmaPE p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (geom_bound b.1 hp e)) b.2 using 1 <;> ring

lemma capLt (b : RatioCap v n N T) (h : 2*A*N < S*T) :
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact decide_eq_false (nlN.mpr (ltM bound))

lemma capAdd (b : RatioCap v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

lemma lower_ok (he : 1 ≤ e)
    (h : S * sigmaPE p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (sigmaPE_ge_pow p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ sigmaPE p (e+1) := by
      rw [sigmaPE, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (sigmaPE_ge_pow p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma expand_ok {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 13 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := odN.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outside, decide_eq_false (nlN.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, fOr] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 7 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (ntN.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [sC he] at hd

-- At 101 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
-- Close the short prime-free intervals encountered in the increasing list.
lemma jump (l m : ℕ) (hp : pN p) (h : l ≤ p := by omega)
    (gap : ∀ x, x < m → l ≤ x → ¬ pN x := by decide +kernel) : m ≤ p :=
  le_of_not_gt (λ t ↦ gap p t h hp)

lemma geom (l p e : ℕ) (hp : l ≤ p := by omega) (h : 2 ≤ l := by decide) :
    (l-1) * sigmaPE p e ≤ l * p^e := lS (geom_bound h hp e)

set_option maxHeartbeats 1800000 in
lemma first_choices
    (hw : pN w) (hw0 : 11 ≤ w) (_hk : pN k)
    (hp : pN p) (_hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) :
    w ∈ choices := by
  have hwLimit : w < 101 := by
    by_contra! hz
    have hk103 : 103 ≤ k := by omega
    have hp107 := jump 105 107 hp
    have hq109 : 109 ≤ q := by omega
    have hr113 := jump 111 113 hr
    have hs127 := jump 115 127 hs
    have hu131 := jump 129 131 hu
    have t5 := geom 5 5 i
    have tw := geom 101 w j
    have tk := geom 103 k b
    have tp := geom 107 p d
    have tq := geom 109 q e
    have tr := geom 113 r f
    have ts := geom 127 s g
    have tu := geom 131 u h
    have hprod := (mB (mB (mB (mB (mB (mB (mB t5 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 16866034968287232000 * (firstSum i w j k b * sigmaPE p d * sigmaPE q e *
        sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
        33671893195850896580 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold firstSum first
      convert mL (19683*29524) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 101 → 11 ≤ n → pN n → n ∈ choices) w hwLimit hw0 hw

lemma holes_pos (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (lT.mp (lT.mp h w hw) t ht)

lemma choose
    (hm : w ∈ choices) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : pN k) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^6 < 10^21)
    (hp : first i w j k b * (17*19*23*29*31) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false) :
    trial i w j = true ∧ k < 800 ∧ row w k (first i w j k b) (firstSum i w j k b) = true := by
  have hlim : seed i w j * (13*17*19*23*29*31) < 10^21 := by
    rw [show 13*17*19*23*29*31 = 13*(17*19*23*29*31) by decide, ← mulA]
    exact leLt (mR _ (mL (seed i w j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h5 := lP (by omega : i ≠ 0) 5
  have h11 := hw0.trans (lP (by omega : j ≠ 0) w)
  have hi' : i ≤ 11 := by
    by_contra! h
    have hlow := mB (mL 19683
      (pR (by decide : 0 < 5) h)) h11
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 7 := by
    by_contra! h
    have hlow := mB (mL 19683 h5)
      ((pL hw0 8).trans (pR (by omega : 0 < w) h))
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 7 := by
    by_contra! h
    have ha := mB (mL 19683 h5) h11
    have h13 := (pL hks 8).trans (pR hk.pos h)
    have hm := mR (17*19*23*29*31) (mB ha h13)
    exact absurd (leLt hm hp) (by decide)
  have hseed : 1082565 ≤ seed i w j := mB (mL 19683 h5) h11
  have hmax : k < 800 := by
    by_contra! h
    exact absurd (leLt (mB hseed (pL h 6)) hcap) (by decide)
  have hdef : seedSum i w j < 2*seed i w j := by
    have hh : seedSum i w j * k^b ≤ firstSum i w j k b :=
      mL _ (sigmaPE_ge_pow k b)
    have hlt : seedSum i w j * k^b < 2*seed i w j * k^b := by
      rw [mulA 2]
      exact leLt hh hnext
    exact ltM hlt
  have hlow := leLt (mL (seed i w j) (pL hkw 6)) hcap
  have hinit : ¬ (2*seed i w j ≤ seedSum i w j ∨ 10^21 ≤ seed i w j * (w+2)^6) := by omega
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hh := scan_ok (scan_ok (searchBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  simp only [sC hi, sC hj, initial, startRow,
    decide_eq_false (nlN.mpr hlim), decide_eq_false hinit,
    geo (w+2) (by omega) hkw, fOr] at hs hh
  exact ⟨hs,hmax,expand_ok hh hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

lemma next_data (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma no_row
    (hp : pN p) (hq : pN q) (hr : pN r)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hrow : row w k (first i w j k b) (firstSum i w j k b) = true) (ht : t ∈ holes w)
    (h5 : first i w j k b * p^5 < 10^21)
    (h4 : first i w j k b * p^d * q^4 < 10^21)
    (h3 : first i w j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (firstSum i w j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (firstSum i w j k b * sigmaPE p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 3 v = false)
    (g2 : below (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 (r+2) = false)
    (h0 : cut (first i w j k b) (firstSum i w j k b) t 5 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (firstSum i w j k b * sigmaPE p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  have hbr := lT.mp hrow t ht
  simp only [h0, fOr] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hr' := next_data (p := r) (by omega) h3'
  have hpc := expand_ok hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP, h1, fOr] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ, h2, fOr] at hqc
  have hrc := expand_ok hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [g2, h3', fOr, Bool.false_eq_true] at hrc

lemma more (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 5500000 in
lemma ruled_out
    (hw' : pN w) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : pN k) (hks : 13 ≤ k)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact seed_free hw' hw0 (by assumption) (by omega) i j
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have B₀ : 14073345 ≤ A := mB (mB (mL 19683
    (lP (by omega : i ≠ 0) 5)) (hw0.trans (lP (by omega : j ≠ 0) w)))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lP (by omega) _
  have hqe : q ≤ q^e := lP (by omega) _
  have hrf : r ≤ r^f := lP (by omega) _
  have hsg : s ≤ s^g := lP (by omega) _
  have huh : u ≤ u^h := lP (by omega) _
  have hp17 := jump 15 17 hp
  have hq19 : 19 ≤ q := by omega
  have hr23 := jump 21 23 hr
  have hs29 := jump 25 29 hs
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := hs29.trans hsg
  have wu := (show 31 ≤ u by omega).trans huh
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have L₁ : u^1 ≤ u^h := by simpa using huh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hmin : (max 17 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (pL hp0 5).trans L₅
  have hbound := leLt (mL (first i w j k b) hmin) hlt
  have hcap6 : seed i w j * k^6 < 10^21 := by
    rw [show seed i w j * k^6 = seed i w j * k * k^5 by ring]
    exact leLt (mB (mL _ (lP
      (by omega : b ≠ 0) k)) (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have hbig := abundant_total (n:=A*p^d*q^e*r^f*s^g*u^h) (by simpa only [A,mulA] using hw)
  rw [sig_mul_pow hu freeu, sig_mul_pow hs frees, sig_mul_pow hr freer,
    sig_mul_pow hq freeq, sig_mul_pow hp freep] at hbig
  unfold A at hbig
  rw [first_sum hw' hw0 hk (by omega)] at hbig
  have hmem := first_choices hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false := by
    intro v hv hvk
    refine capLt (capMul k b (capMul p d (capMul q e (capMul r f (capMul s g (capLast u h hv)))))) ?_
    simpa only [seed,seedSum,first,firstSum,mulA] using hbig
  have hminProd : first i w j k b * (17*19*23*29*31) < 10^21 := by
    rw [show (17*19*23*29*31 : ℕ) = 17*(19*(23*(29*31))) by decide]
    exact leLt (mL _ (mB wp
      (mB wq (mB wr (mB ws wu))))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact ltLe (by decide : 1 < 17^5)
        ((pL hp17 5).trans L₅))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := leLt (mL (first i w j k b)
    (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  obtain ⟨hor,hk800,hrow⟩ := choose hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered hw' hw0 hmem (by omega : 1 ≤ i) hj hor
  have h0 : Covered w A (firstSum i w j k b) := extend hseed hk (seed_free hw' hw0 hk (by omega) i j)
    b (by omega) (leT (show 5*k+300 ≤ 1082565 by omega) hseed.lower)
  have defBound : d + (e+f) ≤ 8 := by
    by_contra! H
    have t := pR (by decide : 0 < 17) H
    rw [pow_add, pow_add] at t
    have l : 17^9 ≤ p^d * (q^e * r^f) := t.trans (by gcongr <;> omega)
    have b := mB B₀ (mB l (mB ws wu))
    rw [mulA (p^d), mulA (q^e)] at b
    exact absurd (leLt b hlt) (by decide)
  have hc5 : A * p^5 < 10^21 :=
    leLt (mL _ L₅) (by simpa only [A,mulA] using hlt)
  have Mp := bound 2100 B₀ hc5
  have h1 := extend h0 hp freep d
  have B₁ : 239246865 ≤ A * p^d := mB B₀ wp
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have Mq := bound 6000 B₁ hc4
  have h2 := extend h1 hq freeq e
  have B₂ : 4545690435 ≤ A * p^d * q^e := mB B₁ wq
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have Mr := bound 30000 B₂ hc3
  have h3 := extend h2 hr freer f
  have B₃ : 104550880005 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Ms := bound 800000 B₃ hc2
  have h4 := extend h3 hs frees g
  have B₄ : 3031975520145 ≤ A * p^d * q^e * r^f * s^g := mB B₃ ws
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    leLt (mL _ L₁) (by simpa only [A,mulA] using hlt)
  have Mu := bound 16000000000 B₄ hc1
  have h5 := extend h4 hu freeu h

  obtain ⟨t,ht,hex⟩ := small_gap h5.member h5.lower h5.factor
    (by simpa only [A,mulA] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := holes_pos hmem ht
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp (by omega) d) wqrsu
  refine no_row hp hq hr hp0 hq1 hr0 hd he hf (by omega) (by omega) (by omega) hrow ht
    hc5 hc4 hc3
    (λ v hv hvp ↦ capAdd (capMul p d (capMul q e (capMul r f (capMul s g (capLast u h hv))))) ht0 ?_)
    (λ v hv hvq ↦ capAdd (capMul q e (capMul r f (capMul s g (capLast u h hv)))) ht0 ?_)
    (λ v hv hvr ↦ capAdd (capMul r f (capMul s g (capLast u h hv))) ht0 ?_)
    (capAdd (capMul s g (capLast u h (v:=r+2) (by omega))) ht0 ?_)
    (cut_false h0 ht0 hmin ?_ wpqrsu ?_ ?_)
    (cut_false h1 ht0 ((pL hq1 4).trans L₄) ?_ wqrsu ?_ ?_)
    (cut_false h2 ht0 ((pL hr0 3).trans L₃) ?_ wrsu ?_ ?_)
    (cut_false h3 ht0 ((pL hs0 2).trans L₂) ?_ wsu ?_ ?_)
  all_goals (simp only [A,mulA] at heq ⊢; assumption)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def primeCoordinates (n : ℕ) : Intervals :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mem_primeCoordinates :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

lemma primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

lemma primeCoordinates_prime_pos {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

lemma primeCoordinates_odd (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (dP (mem_primeCoordinates.mp hx).1)

lemma primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

lemma primeCoordinates_prod (hn : n ≠ 0) :
    ((primeCoordinates n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma next_pair {x y : ℕ × ℕ} {l : Intervals}
    (hp : (x::y::l).Pairwise (λ u v ↦ u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (λ u v ↦ u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := odN.mp hx
  have := odN.mp hy
  exact ⟨by omega,h2⟩

lemma first_of_pairwise {x y : ℕ × ℕ} {l : Intervals}
    (h : (x::l).Pairwise (λ u v ↦ u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases List.mem_cons.mp hm with rfl | ht
  · rfl
  · exact False.elim (ntN.mpr hy ((List.pairwise_cons.mp h).1 y ht))

lemma data_of_mem (ho : Odd n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 7 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := dP (mem_primeCoordinates.mp hx).1
  exact λ heq ↦ h7 (heq ▸ h)

end WeirdNineWithFive9

open WeirdNineWithFive9

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := odN.mp ho; omega
  have h3m : (3,9) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h5m : (5,n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := odN.mp oz; omega
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (first_of_pairwise hpw h3m h3z)
  obtain ⟨h5y, t1⟩ := next_pair hpw oz oy
  have m5 := (List.mem_cons.mp h5m).resolve_left (by simp)
  have hy5 : y = 5 := (Prod.mk.inj (first_of_pairwise t1 m5 h5y)).1
  subst y
  obtain ⟨hl0, t2⟩ := next_pair t1 oy ol
  obtain ⟨hk0, t3⟩ := next_pair t2 ol ok
  obtain ⟨hp0, t4⟩ := next_pair t3 ok op
  obtain ⟨hq0, t5⟩ := next_pair t4 op oq
  obtain ⟨hr0, t6⟩ := next_pair t5 oq or
  obtain ⟨hs0, t7⟩ := next_pair t6 or os
  obtain ⟨hu0, _⟩ := next_pair t7 os ou
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ pN z) l h hl0 nl hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^9 = 19683 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw hdef
