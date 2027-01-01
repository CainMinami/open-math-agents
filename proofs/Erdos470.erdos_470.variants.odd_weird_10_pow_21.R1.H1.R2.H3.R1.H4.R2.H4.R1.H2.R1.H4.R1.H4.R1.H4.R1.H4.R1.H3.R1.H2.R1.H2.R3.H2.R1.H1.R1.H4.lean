import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ·13ʲ with 17 and five primes from 19, or with six primes from 19.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of five small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2457.
open Nat renaming not_le → nL, le_mul_of_pos_right → lR, mul_mod → mM
open Bool renaming and_eq_true → aT, false_or → fO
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

open List renaming forall_mem_cons → fC

namespace E47029
variable {A P a z S X i j v k b p x q y B n r N s u d e R f T g U h t V : ℕ}

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, mod_eq_zero_of_dvd → mD, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
-- sigmaPE = ψ, totalD = σ, ValidIvs = IV, firstSum = fS, seedSum = sS, Covered = CV.
open Bool renaming or_eq_true → orT, false_eq_true → fT
open List renaming map_cons → mapC, map_nil → map0
open Nat renaming Prime → pN
open Finset renaming sum_insert → sI, sdiff_subset → dS

lemma gapP (a b : ℕ) {p : ℕ} (h : pN p) (u : a ≤ p := by lia)
    (v : ∀ n, n < b → a ≤ n → ¬ pN n := by decide +kernel) :
    b ≤ p := by
  by_contra! e
  exact v p e u h

open Bool renaming or_self → orB
open Nat renaming gcd → gN, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, dvd_of_mod_eq_zero → dM

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

abbrev σ (n : ℕ) := ∑ d ∈ n.divisors, d

def ψ (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => ψ p e + p ^ (e + 1)

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e <;> simp [ψ]

lemma sigmaPE_eq_sum (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP (hp : pN p) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma ψn (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    conv_lhs => rw [ψ, ih]
    rw [ψ, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sdM (h : Nat.Coprime a b) :
    σ (a * b) = σ a * σ b := by
  simpa [σ, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sdS (hn : 0 < n) :
    σ n = (∑ d ∈ (pD n), d) + n := by
  rw [σ, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma abundant_total (h : n.Weird) : 2*n < σ n := by
  have a : n < ∑ y ∈ pD n, y := h.1
  have hn : n ≠ 0 := by rintro rfl; simp at a
  have := sdS (Nat.pos_of_ne_zero hn)
  omega

lemma ppC (hn : 0 < n)
    (hAb : 2 * n < σ n)
    {T : Finset ℕ} (hT : T ⊆ (pD n))
    (hsum : ∑ d ∈ T, d = σ n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sdS hn
  refine ⟨hn, (pD n) \ T, dS, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

abbrev IVs := List (ℕ × ℕ)
abbrev Ns := List ℕ
abbrev FS := Finset ℕ

def IV (S : FS) (ivs : IVs) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : IVs → IVs
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : FS} {iv : ℕ × ℕ} {acc : IVs}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : IV S acc) :
    IV S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, IV] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [IV, fC] at hacc
    rw [pushIv]
    split <;> simp only [IV, fC]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by lia) (by lia)
    · exact ⟨hiv, hacc⟩

-- Process the two lists in order of their left endpoints. When two
-- intervals meet, pushIv joins them at the head of the accumulator.
def mergeIvs (xs ys : IVs) :=
  (((xs ++ ys).insertionSort (λ a b ↦ a.1 ≤ b.1)).foldl (λ acc iv ↦ pushIv iv acc) []).reverse

lemma validIvs_mergeIvs {S : FS} {xs ys : IVs}
    (hx : IV S xs) (hy : IV S ys) : IV S (mergeIvs xs ys) := by
  simp only [mergeIvs, IV, List.mem_reverse]
  refine List.foldlRecOn (motive := IV S) _ _ (by simp [IV]) ?_
  intro _ h y u
  simp only [List.mem_insertionSort, List.mem_append] at u
  exact validIvs_pushIv (u.elim (hx y) (hy y)) h

def stepIvs (ivs : IVs) (x : ℕ) : IVs :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : FS} {ivs : IVs} (hAB : A ⊆ B) (h : IV A ivs) :
    IV B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : FS} {x : ℕ} {ivs : IVs}
    (hx : x ∉ S) (h : IV S ivs) :
    IV (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by lia) (by lia)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def ssI : Ns → IVs
  | [] => [(0, 0)]
  | x :: xs => stepIvs (ssI xs) x

lemma vss : ∀ (l : Ns), l.Nodup → IV l.toFinset (ssI l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [ssI, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (nC.mp h).1)
      (vss xs (nC.mp h).2)

def containedB (ivs' ivs : IVs) :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma vct {S : FS} {ivs ivs' : IVs} (hv : IV S ivs)
    (hc : containedB ivs' ivs = true) : IV S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [aT, dT] at h0
  exact hv iv0 hiv0 t (by lia) (by lia)

open Finset in
lemma combine (hq : pN q) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : FS} (hU : U ⊆ A.divisors) (hV : V ⊆ pD B) :
    ∃ T ⊆ pD (q * B), ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (q * ·), ?_, ?_⟩
  · rw [union_subset_iff, image_subset_iff]
    refine ⟨λ _ h ↦ mP.mpr ?_, λ _ h ↦ mP.mpr ?_⟩
    · have d := (Nat.mem_divisors.mp (hU h)).1.trans hAB
      exact ⟨d.trans (dvd_mul_left _ _), (leD hB d).trans_lt (by simpa using ltR hq.one_lt hB)⟩
    have d := mP.mp (hV h)
    exact ⟨Nat.mul_dvd_mul_left _ d.1, ltL d.2 hq.pos⟩
  rw [sum_union, sum_image (λ _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hq.pos), mul_sum]
  rw [disjoint_left]
  intro _ h v
  obtain ⟨x, _, rfl⟩ := mem_image.mp v
  exact hqA ((dR q x).trans (Nat.mem_divisors.mp (hU h)).1)

lemma sMP (hq : pN q) (hqA : ¬ q ∣ A) (j : ℕ) :
    σ (A * q ^ j) = σ A * ψ q j := by
  rw [sdM
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sdP hq]

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ σ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

def holes : Ns := [2, 5, 6, 15, 18]

def bad (b : ℕ) := holes.contains b
def rep : ℕ → Ns
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [1, 13]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 7, 13]
  | 22 => [9, 13]
  | 23 => [3, 7, 13]
  | 24 => [1, 3, 7, 13]
  | 25 => [3, 9, 13]
  | 26 => [1, 3, 9, 13]
  | _ => []

def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2457 % x = 0 ∧ x < 2457 := by decide

lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

lemma small_rep {B b : ℕ} (hP0 : 2457 ∣ B) (hB : 2457 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [mP]
    exact ⟨dvd_trans (dM hx'.1) hP0, by lia⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

lemma half_core (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ σ A)
    (h2 : σ A + 54 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 27 ≤ t ∧ t < q*b + 3*q + 27 ∧
      (b < 27 → bad b = false) := by
    generalize (t-27)/q = d at hdm
    by_cases h : d < 27 ∧ bad d = true
    · obtain ⟨e,i,j⟩ := shift_ok _ h.1 h.2
      have := mL q i
      have := mL q j
      refine ⟨d-shf d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by lia,by lia,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by lia) (by lia)
  have hV : ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      have g := mL q hmono
      refine Nat.le_of_mul_le_mul_left ?_ hq.pos
      simp only [Nat.mul_add] at g ⊢
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs,hUs,hVsum]; omega⟩

lemma step (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ σ A)
    (h2 : σ A + 54 * q + q * A ≤ q * σ A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := ψlb q j
    have hBpos : 0 < A * q ^ j := mU (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := lR A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sMP hq hqA j
    have hσN : σ (A * q ^ (j + 1)) =
        σ A + q * σ (A * q ^ j) := by
      rw [sMP hq hqA (j + 1), ψn, hσB]; ring
    have hsA := sdS (show 0 < A by omega)
    have hAσ : A ≤ σ A := by omega
    have hmono : σ A + A * q ^ j ≤ (σ (A * q ^ j)) + A := by
      rw [hσB]
      have := mL (σ A) hXY
      have k2 := mL (σ A - A) hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have := mR (q ^ j) hAσ
      omega
    have hsN := sdS (show 0 < A * q ^ (j + 1) by rw [hN]; exact mU hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    have smallHalf := half_core hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        σ A + q * σ (A * q ^ j)
    · exact smallHalf t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := smallHalf
        (σ A + q * (σ (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

lemma grow (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 54 * q + q * A ≤ q * σ A := by
    have r := mL q hr
    rw [Nat.mul_left_comm q,Nat.mul_left_comm q] at r
    have := mR (σ A) hlo
    have := mL q hA
    omega
  refine ⟨step hA hP0 hq hqA hP (by omega) h2 e, ?_⟩
  rw [sMP hq hqA e, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact (mR _ hr).trans (mL _ (ψlb q e))

def descB : Ns → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : Ns}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, aT, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma dbN : ∀ {l : Ns}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine nC.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, aT] at h
      exact dbN h.2

def mDv : Ns → Ns → Ns
  | [], ys => ys
  | x :: xs, ys =>
    let b := Nat.blt x
    ys.takeWhile b ++ x :: mDv xs (ys.dropWhile b)

def ppowD (p : ℕ) (L : Ns) : ℕ → Ns
  | 0 => L
  | a + 1 => mDv (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : IVs) : Ns := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

def baseOK (P S : ℕ) (fs : IVs) :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (ssI ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : IVs} (hS : σ P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * σ P := by
  unfold baseOK at hok
  simp only [aT, orT] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact ofT hr⟩
  have hv : IV (pD P)
      (ssI ((divsS fs).filter (λ d ↦ decide (d < P)))) := by
    refine validIvs_sub ?_ (vss _ ((dbN hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := ofT (List.all_eq_true.mp hdv d hd)
    have h5 := ofT (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dM h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := ofT hc
    omega
  · exact vct hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

lemma ndM {q a b : ℕ} (hq : pN q) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndP {q p e : ℕ} (hq : pN q) (hp : pN p) (hne : q ≠ p := by omega) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure CV (A S : ℕ) : Prop where
  lower : 2457 ≤ A
  factor : 2457 ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * σ A

lemma extend (h : CV A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 13 ≤ p := by omega) (hsize : 4*p+61 ≤ A := by omega) :
    CV (A * p^e) (S * ψ p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap (hn : 2457 ≤ n) (hd : 2457 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact ppC (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13

def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok (hq : pN q) (hl : 17 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  simp only [wheel, hq.dvd_mul, not_or]
  repeat' apply And.intro
  all_goals exact λ h ↦ (leD (by decide) h).not_gt (lt_of_lt_of_le (by decide) hl)

set_option maxHeartbeats 750000 in
lemma wide_ok (hq : pN q) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  simp only [wide, hq.dvd_mul, not_or]
  repeat' apply And.intro
  all_goals exact λ h ↦ (leD (by decide) h).not_gt (lt_of_lt_of_le (by decide) hl)

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scanOK {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, aT] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- An exact two-prime cofactor supplies a small divisor. If its
-- exponent is one, its successor divides the required divisor sum.
def extra (lo R T : ℕ) :=
  let cap := 2*T/(T-R)
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    scan (λ j ↦
      let r := lo+j
      R % r != 0 || (R % (r^2) != 0 && T % (r+1) != 0)) (cap+1-lo)

def reject (lo A S t x : ℕ) :=
  let R := x / t
  decide (t * (10^21 / A) < x) || gN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

def rtB (lo A S t : ℕ) :=
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  let n := (t * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ 128) && (2*A*w % S == t % S) &&
    scan (λ j ↦ reject lo A S t (S*(j+1)-m)) n)

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clM (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clP (hp : pN p) (i : ℕ) (h : 17 ≤ p := by omega) :
    Clean (p^i) (ψ p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ ψ p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ ψ p i % 4 = 0) := by
      induction i with
      | zero => simp [ψ]
      | succ i ih =>
        rw [pow_succ, ψn]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
        · left
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
    exact aux.imp And.left And.right

lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) (hxtra : extra lo R T = false) : rtB lo A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / gN (2*A) S)
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject lo A S t (t * R) = false := by
    have hcop : gN wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bF,
      dF H, fO, ← h, Nat.mul_div_cancel_left _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : rtB lo A S t = true := by simpa using he
  simp only [rtB, mD hg, bF, fO,
    aT, beq_iff_eq, dT] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dR S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mU ht hr
  have hlim := mL t hcap
  obtain ⟨_|k,hk⟩ := hdiv
  · rw [Nat.mul_zero] at hk
    omega
  have hj := scanOK hscan (i := k) (by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hs, Nat.mul_comm _ S]
    omega)
  simp [← hk, m, w, hre] at hj

def P0 (i j k b : ℕ) := 27 * 7^i * 13^j * k^b
def fS (i j k b : ℕ) :=
  40 * ψ 7 i * ψ 13 j * ψ k b

def sd (i j : ℕ) := 27 * 7^i * 13^j
def sS (i j : ℕ) := 40 * ψ 7 i * ψ 13 j

def trial (i j : ℕ) := baseOK (sd i j) (sS i j) [(3,3),(7,i),(13,j)]

lemma seed_sum (i j : ℕ) : σ (sd i j) = sS i j := by
  have h7 : pN 7 := by decide
  have h13 : pN 13 := by decide
  have h13' : ¬13 ∣ 27 * 7^i := ndM h13 (by decide) (ndP h13 h7 (by decide))
  have h27 : σ (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sdP (by decide : pN 3)]
    decide
  rw [sd, sS, sMP h13 h13' j, sMP (A := 27) h7 (by decide) i, h27]

lemma sdF (hp : pN p) (hl : 17 ≤ p) (i j : ℕ) :
    ¬ p ∣ sd i j := by
  unfold sd
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndM hp (ndM hp (ndP hp (by decide : pN 3))
    (ndP hp (by decide : pN 7)))
    (ndP hp (by decide : pN 13))

lemma S0 (hk : pN k) (hk0 : 17 ≤ k) (i j b : ℕ) :
    σ (P0 i j k b) = fS i j k b := by
  change σ (sd i j * k^b) = sS i j * ψ k b
  rw [sMP hk (sdF hk hk0 i j) b, seed_sum]

lemma start_covered (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    CV (sd i j) (sS i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 2457 ∣ sd i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 13 (by omega : j ≠ 0))
  have hpos : 0 < sd i j := by unfold sd; positivity
  exact ⟨leD hpos hd,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || rtB (if m = 2 then p else 0) A S t

def bl (A S m v : ℕ) := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) :=
  decide (10^21 ≤ A * n^m) || bl A S m n

-- The final upper bound is always checked in expand.
def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) :=
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

-- If the three remaining primes each occur once, the cofactor sum
-- is zero or two modulo three. The three congruences force one.
def blocked (A S t v : ℕ) :=
  decide (10^21 ≤ A * v^4) && decide (A % 27 = 0) &&
    ((t == 18 && S % 27 == 18) || (t == 6 && S % 9 == 6) || (t == 2 && S % 3 == 2))

-- Partition the finite search so that each kernel computation
-- handles just one set of prefixes. The choice lemma assigns every
-- possible tuple to a set before any case can be discarded.
def gate0 (z i j : ℕ) :=
  if i ≠ 1 then z == i%9 else if j ≠ 2 then z == 9 else decide (10 ≤ z)

def gate1 (z k : ℕ) :=
  if z < 10 then true else if k = 19 then decide (13 ≤ z) else
    z == (if k = 17 then 10 else if k = 23 then 11 else 12)

def gate2 (z p : ℕ) :=
  if z < 13 then true else if p = 31 then decide (17 ≤ z) else z == 13 + p/2%4

def gate3 (z q : ℕ) :=
  if z < 17 then true else z == 17 + q/2%16

def afterQ (z t q A S : ℕ) :=
  !gate3 z q || blocked A S t (q+2) || cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ bl X Y 2 (r+2) || cut X Y t 2 (r+2))

def afterP (z t p A S : ℕ) :=
  let l := max 37 (p+2)
  !gate2 z p || cut A S t 4 l || expand A S 4 l (afterQ z t)

def row (z k A S : ℕ) :=
  let l := max 29 (k+2)
  !gate1 z k || holes.all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP z t))

def startRow (z i j : ℕ) :=
  let A := sd i j
  let S := sS i j
  !gate0 z i j || decide (10^21 ≤ A * (17*29*37*41*43*47)) ||
    (bl A S 6 129 && expand A S 6 17 (row z))

def table (z : ℕ) :=
  scan (λ i ↦ scan (λ j ↦ startRow z (i+1) (j+1)) 8) 10

def seedsFor (i : ℕ) :=
  scan (λ j ↦ decide (10^21 ≤ sd i (j+1) * (17*29*37*41*43*47)) || trial i (j+1)) 8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
lemma baseData (z : ℕ) (h0 : 1 ≤ z) (hz : z < 11) : seedsFor z = true := by
  interval_cases z <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
lemma allRows (z : ℕ) (hz : z < 33) : table z = true := by
  interval_cases z <;> decide +kernel

lemma dfp (hp : 0 < A) (hR : 1 < R)
    (h : σ A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  omega

lemma cutF {A S t R T m p : ℕ}
    (hA : CV A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 2457) hA.lower
  have hdef := dfp hp hR hA.total hd
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mL A hpow) hc
  simp only [cut, dF (nL.mpr hsm), dF (nL.mpr hdef), hn,
    orB]

lemma gB {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * ψ p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [ψ, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [ψn, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * ψ p e) * p := by ring
      _ ≤ p + ((u-1) * ψ p e) * p := aR (by omega) _
      _ = ((u-1) * ψ p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

def RC (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma cL (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p := by omega) :
    RC v 1 (p^e) (ψ p e) :=
  ⟨hv, by simpa only [pow_one] using lS (gB hv hp e)⟩

lemma cM (p e : ℕ) {v n N T : ℕ} (b : RC v n N T) (hp : v ≤ p := by omega) :
    RC v (n+1) (p^e * N) (ψ p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (gB b.1 hp e)) b.2 using 1 <;> ring

lemma capLt (b : RC v n N T) (h : 2*A*N < S*T) :
    bl A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact dF (nL.mpr (ltM bound))

lemma capAdd (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : bl A S n v = false :=
  capLt b (by omega)

lemma extra_two_false {lo r s f g : ℕ} (hr : pN r)
    (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) :
    extra lo (r^f * s^g) (ψ r f * ψ s g) = false := by
  let R := r^f * s^g
  let T := ψ r f * ψ s g
  have hr2 := hr.two_le
  have hprod := mB (lS (gB hr2 le_rfl f))
    (lS (gB hr2 hrs g))
  have hmul : (r-1)^2*T ≤ r^2*R := by
    unfold T R
    convert hprod using 1 <;> ring
  have heq : (r-1)^2 + 2*r = r^2+1 := by
    have h1 : r-1+1 = r := by omega
    nlinarith
  have hsub : r*T ≤ r*R + 2*T := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r*(r*T) = r^2*T := by ring
      _ ≤ ((r-1)^2 + 2*r)*T := mR T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert aR hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : extra lo R T = true := by simpa using h
  simp only [extra, aT, dT] at hh
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hx := scanOK hsn (i := r-lo) (by omega)
  simp only [Nat.add_sub_of_le hr0, mD hdiv, bF,
    fO, aT] at hx
  rcases Nat.eq_or_lt_of_le hf with he | he
  · have hd : r+1 ∣ T := by
      have h1 : ψ r f = r+1 := by rw [← he]; simp [ψ, add_comm]
      unfold T
      rw [h1]
      exact dR _ _
    simpa only [mD hd, bF, fT] using hx.2
  · have hd : r^2 ∣ R := (pow_dvd_pow r he).mul_right _
    simpa only [mD hd, bF, fT] using hx.1

lemma smaller_sum {A R X : ℕ} (ha : 0 < A) (hr : 1 < R)
    (hd : ∀ x ∈ (A * R).properDivisors, x.Deficient) (hx : X ∣ A) :
    σ X < 2*X := by
  have hh : X < A * R := leLt (leD ha hx)
    (by simpa using ltL hr ha)
  have hxdef := hd X (mP.mpr ⟨hx.mul_right R,hh⟩)
  have hsum := sdS (Nat.pos_of_dvd_of_pos hx ha)
  unfold Nat.Deficient at hxdef
  omega

-- The product 2457*k*p is already nondeficient if p ≤ 23.
-- After that, q < 37 leaves only p = 29 and q = 31.
set_option maxHeartbeats 1800000 in
lemma early
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hk : pN k) (hp : pN p) (hq : pN q)
    (hk0 : 17 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hR : 1 < R)
    (hdef : ∀ x ∈ (P0 i j k b * p^d * q^e * R).properDivisors, x.Deficient) :
    29 ≤ p ∧ 37 ≤ q := by
  have hA : 0 < P0 i j k b * p^d * q^e := by
    have := hk.pos; have := hp.pos; have := hq.pos
    unfold P0
    positivity
  have hbase : 2457 ∣ sd i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 13 (by omega : j ≠ 0))
  have hpair : P0 1 1 k 1 * p^1 ∣ P0 i j k b * p^d :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul hbase (pow_dvd_pow k hb)) (pow_dvd_pow p hd)
  have hp' : ¬ p ∣ P0 1 1 k 1 :=
    ndM hp (sdF hp (by omega) 1 1) (ndP hp hk)
  have hq' : ¬ q ∣ P0 1 1 k 1 * p^1 :=
    ndM hq (ndM hq (sdF hq (by omega) 1 1)
      (ndP hq hk)) (ndP hq hp)
  have hkp : 4480*(k+1)*(p+1) < 2*(2457*k*p) := by
    have hu := smaller_sum hA hR hdef (hpair.mul_right (q^e))
    rw [sMP hp hp' 1, S0 hk hk0] at hu
    simpa only [fS,P0,ψ,Nat.zero_add,pow_one, Nat.add_comm 1 k,Nat.add_comm 1 p] using hu
  have hp29 : 29 ≤ p := by
    by_contra! h
    have hp23 := (by decide +kernel : ∀ n, n < 29 → pN n → n ≤ 23) p h hp
    have hk19 := (by decide +kernel : ∀ n, n < 22 → pN n → n ≤ 19)
      k (by omega) hk
    nlinarith [mB hk19 hp23, mR p hk19, mL k hp23]
  refine ⟨hp29,?_⟩
  by_contra! h
  have hkpq : 4480*(k+1)*(p+1)*(q+1) < 2*(2457*k*p*q) := by
    have hu := smaller_sum hA hR hdef (Nat.mul_dvd_mul hpair (pow_dvd_pow q he))
    rw [sMP hq hq' 1, sMP hp hp' 1, S0 hk hk0] at hu
    simpa only [fS,P0,ψ,Nat.zero_add,pow_one, Nat.add_comm 1 k,
      Nat.add_comm 1 p,Nat.add_comm 1 q] using hu
  have hq31 := (by decide +kernel : ∀ n, n < 37 → 31 ≤ n → pN n → n = 31)
    q h (by omega) hq
  have hpEq : p = 29 := by omega
  rw [hpEq,hq31] at hkpq
  omega

lemma mod_three (hp : pN p) (hl : 17 ≤ p) :
    ψ p 1 % 3 = 0 ∨ ψ p 1 % 3 = 2 := by
  have hnd : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  simp only [ψ,Nat.zero_add,pow_one]
  omega

lemma blocked_false {A S t lo r s u f g h : ℕ}
    (hr : pN r) (hs : pN s) (hu : pN u) (hl : 17 ≤ lo)
    (hr0 : lo ≤ r) (hs0 : lo ≤ s) (hu0 : lo ≤ u)
    (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hc : A * (r^f * (s^g * u^h)) < 10^21)
    (heq : S * (ψ r f * (ψ s g * ψ u h)) =
      2*A * (r^f * (s^g * u^h)) + t) :
    blocked A S t lo = false := by
  by_contra hn
  have hb : blocked A S t lo = true := by simpa using hn
  simp only [blocked, aT, orT, beq_iff_eq, dT] at hb
  obtain ⟨⟨hsize,ha⟩,hres⟩ := hb
  have hlr := hr0.trans (lP (by omega : f ≠ 0) _)
  have hls := hs0.trans (lP (by omega : g ≠ 0) _)
  have hlu := hu0.trans (lP (by omega : h ≠ 0) _)
  have hbad : ¬ lo^4 ≤ r^f * (s^g * u^h) :=
    λ hle ↦ (Nat.not_lt.mpr (hsize.trans (mL _ hle))) hc
  have hf1 : f = 1 := by
    by_contra! hne
    have hsq := (pL hr0 2).trans (pR hr.pos (by omega : 2 ≤ f))
    apply hbad
    rw [show lo^4 = lo^2 * (lo * lo) by ring]
    exact mB hsq (mB hls hlu)
  have hg1 : g = 1 := by
    by_contra! hne
    have hsq := (pL hs0 2).trans (pR hs.pos (by omega : 2 ≤ g))
    apply hbad
    rw [show lo^4 = lo * (lo^2 * lo) by ring]
    exact mB hlr (mB hsq hlu)
  have hh1 : h = 1 := by
    by_contra! hne
    have hsq := (pL hu0 2).trans (pR hu.pos (by omega : 2 ≤ h))
    apply hbad
    rw [show lo^4 = lo * (lo * lo^2) by ring]
    exact mB hlr (mB hls hsq)
  subst f; subst g; subst h
  let T := ψ r 1 * (ψ s 1 * ψ u 1)
  have ht : T % 3 = 0 ∨ T % 3 = 2 := by
    unfold T
    rw [mM, mM (ψ s 1)]
    rcases mod_three hr (hl.trans hr0) with hr3 | hr3 <;>
      rcases mod_three hs (hl.trans hs0) with hs3 | hs3 <;>
      rcases mod_three hu (hl.trans hu0) with hu3 | hu3 <;>
      rw [hr3,hs3,hu3] <;> decide
  have hmod : S*T % 27 = t % 27 := by
    unfold T
    rw [heq, Nat.add_mod, mM (2*A), mM 2 A, ha]
    simp
  rcases hres with (⟨ht18,hS⟩ | ⟨ht6,hS⟩) | ⟨ht2,hS⟩
  · rw [mM S T, hS] at hmod
    omega
  · have h9 : S*T % 9 = t % 9 := by omega
    rw [mM S T, hS] at h9
    omega
  · have h3 : S*T % 3 = t % 3 := by omega
    rw [mM S T, hS] at h3
    omega

lemma lower_ok (he : 1 ≤ e)
    (h : S * ψ p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (ψlb p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ ψ p (e+1) := by
      rw [ψ, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact aR (ψlb p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma expOK {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outside, dF (nL.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scanOK ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bF, fO] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 7 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scanOK hx (i := e-1) (by omega)
  rwa [sC he] at hd

lemma choice_of_table (i j k p q : ℕ) :
    ∃ z, z < 33 ∧ gate0 z i j = true ∧ gate1 z k = true ∧
      gate2 z p = true ∧ gate3 z q = true := by
  by_cases hi : i ≠ 1
  · refine ⟨i%9, ?_⟩
    simp [gate0,gate1,gate2,gate3,hi, show i%9 < 10 by omega,
      show i%9 < 13 by omega, show i%9 < 17 by omega]
    omega
  by_cases hj : j ≠ 2
  · exact ⟨9,by simp [gate0,gate1,gate2,gate3,hi,hj]⟩
  by_cases hk : k = 19
  · by_cases hp : p = 31
    · refine ⟨17+q/2%16, ?_⟩
      simp [gate0,gate1,gate2,gate3,hi,hj,hk,hp]
      omega
    · refine ⟨13+p/2%4, ?_⟩
      simp [gate0,gate1,gate2,gate3,hi,hj,hk,hp]
      omega
  · by_cases h17 : k = 17
    · exact ⟨10,by simp [gate0,gate1,gate2,gate3,hi,hj,h17]⟩
    by_cases h23 : k = 23
    · exact ⟨11,by simp [gate0,gate1,gate2,gate3,hi,hj,h23]⟩
    exact ⟨12,by simp [gate0,gate1,gate2,gate3,hi,hj,hk,h17,h23]⟩

lemma choose (hz : z < 33) (hg : gate0 z i j = true)
    (hk : pN k) (hks : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : sd i j * k^6 < 10^21)
    (hp : P0 i j k b * (29*37*41*43*47) < 10^21)
    (hnext : fS i j k b < 2 * P0 i j k b)
    (hsize : P0 i j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → bl (sd i j) (sS i j) 6 v = false) :
    trial i j = true ∧ k < 129 ∧ row z k (P0 i j k b) (fS i j k b) = true := by
  have hlim : sd i j * (17*29*37*41*43*47) < 10^21 := by
    rw [show 17*29*37*41*43*47 = 17*(29*37*41*43*47) by decide, ← mulA]
    exact leLt (mR _ (mL (sd i j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h7 := lP (by omega : i ≠ 0) 7
  have h13 := lP (by omega : j ≠ 0) 13
  have hi' : i ≤ 10 := by
    by_contra! h
    have hlow := mB (mL 27
      (pR (by decide : 0 < 7) h)) h13
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 8 := by
    by_contra! h
    have hlow := mB (mL 27 h7)
      (pR (by decide : 0 < 13) h)
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 7 := by
    by_contra! h
    have ha := mB (mL 27 h7) h13
    have h17 := (pL hks 8).trans (pR hk.pos h)
    have hm := mR (29*37*41*43*47) (mB ha h17)
    exact absurd (leLt hm hp) (by decide)
  have hs := scanOK (baseData i hi (by omega)) (i := j-1) (by omega)
  simp only [sC hj, dF (nL.mpr hlim), fO] at hs
  have hh := scanOK (scanOK (allRows z hz) (i := i-1) (by omega)) (i := j-1) (by omega)
  rw [sC hi, sC hj] at hh
  simp only [startRow, hg, Bool.not_true, dF (nL.mpr hlim), fO,
    aT] at hh
  have hmax : k < 129 := by
    by_contra! h
    exact Bool.false_ne_true ((geo 129 (by decide) h).symm.trans hh.1)
  exact ⟨hs,hmax,expOK hh.2 hk hks hks hcap (by decide) geo hb hb' hnext hsize⟩

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma no_row
    (hkG : gate1 z k = true) (hpG : gate2 z p = true) (hqG : gate3 z q = true)
    (hp : pN p) (hq : pN q) (hr : pN r)
    (hp0 : max 29 (k+2) ≤ p) (hq0 : max 37 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hrow : row z k (P0 i j k b) (fS i j k b) = true) (ht : t ∈ holes)
    (h5 : P0 i j k b * p^5 < 10^21)
    (h4 : P0 i j k b * p^d * q^4 < 10^21)
    (h3 : P0 i j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → bl (P0 i j k b) (fS i j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → bl (P0 i j k b * p^d)
      (fS i j k b * ψ p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → bl (P0 i j k b * p^d * q^e)
      (fS i j k b * ψ p d * ψ q e) 3 v = false)
    (g2 : bl (P0 i j k b * p^d * q^e * r^f)
      (fS i j k b * ψ p d * ψ q e * ψ r f) 2 (r+2) = false)
    (hb3 : blocked (P0 i j k b * p^d * q^e)
      (fS i j k b * ψ p d * ψ q e) t (q+2) = false)
    (h0 : cut (P0 i j k b) (fS i j k b) t 5 (max 29 (k+2)) = false)
    (h1 : cut (P0 i j k b * p^d) (fS i j k b * ψ p d) t 4 (max 37 (p+2)) = false)
    (h2 : cut (P0 i j k b * p^d * q^e)
      (fS i j k b * ψ p d * ψ q e) t 3 (q+2) = false)
    (h3' : cut (P0 i j k b * p^d * q^e * r^f)
      (fS i j k b * ψ p d * ψ q e * ψ r f) t 2 (r+2) = false) :
    False := by
  simp only [row, hkG, Bool.not_true, fO] at hrow
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [h0, fO] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hr' := next_data (p := r) (by omega) h3'
  have hpc := expOK hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP, hpG, Bool.not_true, h1, fO] at hpc
  have hqc := expOK hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ, hqG, Bool.not_true, h2, hb3, fO] at hqc
  have hrc := expOK hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [g2, h3', fO, fT] at hrc

lemma more (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 5500000 in
lemma deny
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : pN k) (hks : 17 ≤ k)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : P0 i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (P0 i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (P0 i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := P0 i j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A P0
    and_intros
    all_goals
      repeat' first
        | exact sdF (by assumption) (by omega) i j
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndM (by assumption) ?_ ?_
  have B₀ : 41769 ≤ A := mB (mB (mL 27
    (lP (by omega : i ≠ 0) 7)) (lP (by omega : j ≠ 0) 13))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd := lP (by omega : d ≠ 0) p
  have hqe := lP (by omega : e ≠ 0) q
  have hrf := lP (by omega : f ≠ 0) r
  have hsg := lP (by omega : g ≠ 0) s
  have huh := lP (by omega : h ≠ 0) u
  have hR : 1 < r^f * (s^g * u^h) := ltLe (hr.one_lt.trans_le hrf)
    (lR _ (mU (pow_pos hs.pos _) (pow_pos hu.pos _)))
  obtain ⟨hp29,hq37⟩ := early hi hj hb hd he hk hp hq hks hkp hq0 hR
    (by simpa only [mulA] using hdef)
  have hr41 := gapP 39 41 hr
  have hu47 := gapP 45 47 hu
  have wp := hp29.trans hpd
  have wq := hq37.trans hqe
  have wr := hr41.trans hrf
  have ws := (show 43 ≤ s by omega).trans hsg
  have wu := hu47.trans huh
  have hp0 := max_le hp29 hkp
  have hq1 := max_le hq37 hq0
  have L₁ := pR hu.pos hh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hmin := (pL hp0 5).trans L₅
  have hsize1 := leLt (mL A ((pL (show k ≤ p by omega) 5).trans L₅)) hlt
  have hcap6 : sd i j * k^6 < 10^21 := by
    rw [pow_succ' k 5, ← mulA]
    exact leLt (mR _ (mL _ (lP (by omega : b ≠ 0) k))) hsize1
  have hbig := abundant_total (n:=A*p^d*q^e*r^f*s^g*u^h) (by simpa only [A,mulA] using hw)
  rw [sMP hu freeu, sMP hs frees, sMP hr freer, sMP hq freeq, sMP hp freep] at hbig
  unfold A at hbig
  rw [S0 hk (by omega)] at hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → bl (sd i j) (sS i j) 6 v = false := by
    intro v hv hvk
    refine capLt (cM k b (cM p d (cM q e (cM r f (cM s g (cL u h hv))))) hvk) ?_
    simpa only [sd,sS,P0,fS,mulA] using hbig
  have hminProd := leLt (mL A (mB wp (mB wq (mB wr (mB ws wu))))) hlt
  have hsum1 := dfp (show 0 < A by omega)
    (ltLe (by decide : 1 < 29^5) ((pL hp29 5).trans L₅))
    (S0 hk hks i j b) hdef
  obtain ⟨z,hz,hiG,hkG,hpG,hqG⟩ := choice_of_table i j k p q
  obtain ⟨hor,hk129,hrow⟩ := choose hz hiG hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered (by omega : 1 ≤ i) hj hor
  have h0 : CV A (fS i j k b) := extend hseed hk (sdF hk (by omega) i j) b
    (by omega) (leT (show 4*k+61 ≤ 2457 by omega) hseed.lower)
  have E : d + (e + f) < 9 := by
    by_contra! hc
    have v := mB (pR (by decide : 0 < 29) hc) (mB ws wu)
    simp only [pow_add,mulA] at v
    exact absurd (leLt (mB B₀ (v.trans (by gcongr <;> omega))) hlt) (by decide)
  have hc5 := leLt (mL A L₅) hlt
  have Mp := bound 2100 B₀ hc5
  have h1 := extend h0 hp freep d
  have B₁ := mB B₀ wp
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have Mq := bound 6000 B₁ hc4
  have h2 := extend h1 hq freeq e
  have B₂ := mB B₁ wq
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have Mr := bound 30000 B₂ hc3
  have h3 := extend h2 hr freer f
  have B₃ := mB B₂ wr
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Ms := bound 800000 B₃ hc2
  have h4 := extend h3 hs frees g
  have B₄ := mB B₃ ws
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    leLt (mL _ L₁) (by simpa only [A,mulA] using hlt)
  have Mu := bound 16000000000 B₄ hc1
  have h5 := extend h4 hu freeu h

  obtain ⟨t,ht,hex⟩ := small_gap h5.lower h5.factor
    (by simpa only [A,mulA] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := by
    simp only [holes,List.mem_cons,List.not_mem_nil,orF] at ht
    omega
  have wsu := clM (clP hs g) (clP hu h)
  have wrsu := clM (clP hr f) wsu
  have wqrsu := clM (clP hq e) wrsu
  have wpqrsu := clM (clP hp d) wqrsu
  refine no_row hkG hpG hqG hp hq hr hp0 hq1 hr0 hd he hf (by omega) (by omega) (by omega) hrow ht
    hc5 hc4 hc3
    (λ v hv hvp ↦ capAdd (cM p d (cM q e (cM r f (cM s g (cL u h hv)))) hvp) ht0 ?_)
    (λ v hv hvq ↦ capAdd (cM q e (cM r f (cM s g (cL u h hv))) hvq) ht0 ?_)
    (λ v hv hvr ↦ capAdd (cM r f (cM s g (cL u h hv)) hvr) ht0 ?_)
    (capAdd (cM s g (cL u h (by omega) (by omega)) hs0) ht0 ?_)
    (blocked_false hr hs hu (by omega) hr0 (by omega) (by omega) hf hg hh
      ?_ ?_)
    (cutF h0 ht0 hmin ?_ wpqrsu ?_ ?_ (by simp [extra]))
    (cutF h1 ht0 ((pL hq1 4).trans L₄) ?_ wqrsu ?_ ?_ (by simp [extra]))
    (cutF h2 ht0 ((pL hr0 3).trans L₃) ?_ wrsu ?_ ?_ (by simp [extra]))
    (cutF h3 ht0 ((pL hs0 2).trans L₂) ?_ wsu ?_ ?_
      (extra_two_false hs hs0 (by omega : s ≤ u) hg))
  all_goals
    simp only [A,mulA] at heq ⊢
    assumption

end E47029

open E47029

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4 := by
  constructor
  · intro xs ys hm _
    obtain ⟨hx,ht,hl⟩ := hm
    rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,j⟩, _ | ⟨⟨a4,b⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,hj⟩,⟨hk,rfl,hb⟩⟩ := hx
    subst h1
    rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
      _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons,List.foldr_nil] at ht
    obtain ⟨hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
    suffices H : ∀ n : ℕ, n = P0 i j 17 b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
        n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
      apply H
      simp only [P0,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]
      ring
    rintro n rfl hlt hw hdef
    exact deny hi hj hb hk (by decide : 17 ≤ 17) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
      hd he hf hg hh hlt hw hdef
  · intro xs ys hm _
    obtain ⟨hx,ht,hl⟩ := hm
    rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,j⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,hj⟩⟩ := hx
    subst h1
    rcases ys with _ | ⟨⟨k,b⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
      _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons,List.foldr_nil] at ht
    obtain ⟨hk0,-,hk,-,hb,hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
    suffices H : ∀ n : ℕ, n = P0 i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
        n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
      apply H
      simp only [P0,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]
      ring
    rintro n rfl hlt hw hdef
    exact deny hi hj hb hk (by omega : 17 ≤ k) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
      hd he hf hg hh hlt hw hdef
