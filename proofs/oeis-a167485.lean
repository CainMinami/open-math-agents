import OMAStatements.S_oeis_a167485

-- Credit: @JohannesDav

namespace A167485Research
open Nat renaming mul_le_mul_left → mL, mul_le_mul_right → mR, le_of_mul_le_mul_left → cL, Prime → PN, two_pow_pos → p₂, mod_add_div → modDiv, divisors → ds₀, sqrt → nS₁, mul_comm → mc, zero_le → zL, mod_lt → m₂
open List renaming mem_cons_of_mem → tm, mem_cons_self → hm₀
open Finset renaming sum_insert → sI, subset_insert → iS, mem_sort → ms, Ioc → oc

open Finset renaming mem_sdiff → md, mem_filter → mf, mem_image → mi, mem_image_of_mem → iM, mem_insert → mι, mem_singleton → m₁
open Finset renaming card_le_card → cM, disjoint_left → dL

open Nat Finset
abbrev Pool := Finset ℕ
abbrev Nums := List ℕ
abbrev Pairs := List (ℕ × ℕ)

def Attains (F : Pool) (n : ℕ) : Prop :=
  ∃ V ⊆ F, ∑ p ∈ V, p = n

lemma append_fresh {F : Pool} {p n : ℕ} (hp : p ∉ F)
    (h : Attains F n) : Attains (insert p F) (n+p) := by
  have ⟨s, hs, he⟩ := h
  exact ⟨insert p s, insert_subset_insert _ hs, by
    rw [sI (hp <| hs ·), he, add_comm]⟩

lemma extend_interval {F : Pool} {lo hi p : ℕ} (_hlo : lo ≤ hi)
    (hr : ∀ n, lo ≤ n → n ≤ hi → Attains F n) (hp : p ∉ F)
    (hgap : lo+p ≤ hi+1) : ∀ n, lo ≤ n → n ≤ hi+p → Attains (insert p F) n := by
  intro n hn htop
  by_cases small : n ≤ hi
  · have ⟨s, hs, he⟩ := hr n hn small
    exact ⟨s, hs.trans (iS _ _), he⟩
  · simpa only [(by omega : n-p+p = n)] using
      append_fresh hp (hr (n-p) (by omega) (by omega))

open Real

def dyadPrimes (n : ℕ) : Pool := (Ioc n (2*n)).filter PN

lemma cb_band (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(nS₁ (2*n)) * 4^(2*n/3) *
      (2*n)^(dyadPrimes n).card := by
  let S := (range (2*n+1)).filter PN
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have h1 : ∏ p ∈ S, f p = ∏ p ∈ range (2*n+1), f p := by
    apply prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, factorization_eq_zero_of_not_prime _ h]
  rw [← n.prod_pow_factorization_centralBinom, ← h1,
    ← prod_filter_mul_prod_filter_not S (· ≤ n)]
  apply Nat.mul_le_mul
  · let T := S.filter (· ≤ n)
    change ∏ p ∈ T, f p ≤ _
    rw [← prod_filter_mul_prod_filter_not T (· ≤ nS₁ (2*n))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod' λ p _ ↦ (?_ : f p ≤ 2*n)).trans ?_
      · exact pow_factorization_choose_le (by omega)
      rw [prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
      calc
        _ ≤ (Icc 1 (nS₁ (2*n))).card := cM λ p hp ↦ by
          have ⟨h,h'⟩ := mf.mp hp
          exact mem_Icc.mpr ⟨(mf.mp (mf.mp h).1).2.one_lt.le,h'⟩
        _ = _ := by simp
    · let B := (T.filter λ p ↦ ¬ p ≤ nS₁ (2*n))
      have hB : ∏ p ∈ B, f p = ∏ p ∈ B.filter (· ≤ 2*n/3), f p := by
        symm
        apply prod_subset (filter_subset ..)
        intro p hp hnot
        have hl : ¬ p ≤ 2*n/3 := λ h ↦ hnot (mf.mpr ⟨hp,h⟩)
        have hp' := (mf.mp (mf.mp hp).1).2
        have h3 : 2*n < 3*p := by omega
        simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp' h3]
      change ∏ p ∈ B, f p ≤ _
      rw [hB]
      refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      apply le_trans (prod_le_prod' λ p hp ↦ (?_ : f p ≤ p))
      · apply prod_le_prod_of_subset_of_one_le'
        · intro p hp
          have ⟨hp,hle⟩ := mf.mp hp
          have ⟨h,_⟩ := mf.mp hp
          have ⟨h,_⟩ := mf.mp h
          exact mf.mpr ⟨mem_range.mpr (by omega), (mf.mp h).2⟩
        · intro p hp _
          exact (mf.mp hp).2.one_lt.le
      · have ⟨hb,_⟩ := mf.mp hp
        have ⟨ht,hgt⟩ := mf.mp hb
        have ⟨hs,_⟩ := mf.mp ht
        apply le_trans (pow_right_mono₀ (mf.mp hs).2.one_lt.le ?_) (pow_one p).le
        exact factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hgt))
  · refine (prod_le_prod' λ p _ ↦ (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (by omega)
    rw [prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
    apply cM
    intro p hp
    have ⟨hs,hp'⟩ := mf.mp hp
    have ⟨hr,hpr⟩ := mf.mp hs
    exact mf.mpr ⟨mem_Ioc.mpr ⟨by omega,by simpa using hr⟩,hpr⟩

lemma exponent_room {k : ℕ} (hk : 24 ≤ k) :
    6 * (k + (k+1)*nS₁ (2*(2^k))) ≤ 2^k := by
  let j := k/2
  have hj : 12 ≤ j := by dsimp [j]; omega
  have hr : ∀ a : ℕ, 12 ≤ a → 18*(2*a+2) ≤ 2^a := by
    intro a ha
    induction a, ha using le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  have hsmall : 18*(k+1) ≤ 2^j := le_trans (by dsimp [j]; omega) (hr j hj)
  have hl : (2^j)^2 ≤ (2^k : ℕ) := by
    rw [← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hh : 2*(2^k) ≤ ((2:ℕ)*2^j)^2 := by
    rw [← _root_.pow_succ', ← _root_.pow_succ', ← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hs := sqrt_le' (2*2^k)
  have hs' : nS₁ (2*2^k) ≤ 2*2^j := by nlinarith
  have hp : 1 ≤ (2:ℕ)^j := one_le_pow _ _ (by decide)
  calc
    6*(k+(k+1)*nS₁ (2*2^k)) ≤ 6*(k+(k+1)*(2*2^j)) := by gcongr
    _ ≤ (18*(k+1))*(2^j) := by nlinarith [mL (k+1) hp]
    _ ≤ (2^j)^2 := by rw [pow_two]; gcongr
    _ ≤ _ := hl

/-- Explicit lower bound on the number of primes between consecutive powers of two. -/
lemma dyad_prime_count {k : ℕ} (hk : 24 ≤ k) :
    2^k ≤ 2*(k+1)*(dyadPrimes (2^k)).card := by
  let n : ℕ := 2^k
  let c := (dyadPrimes n).card
  have hn : 4 ≤ n := by
    change 2^2 ≤ (2:ℕ)^k
    exact pow_right_mono₀ (by decide) (by omega)
  have hb := cb_band n (by omega)
  have hlow := four_pow_lt_mul_centralBinom n (by omega)
  have hh := hlow.trans_le (mL n hb)
  have h2 : 2*n=2^(k+1) := by simp [n,_root_.pow_succ']
  change 4^n < n*((2*n)^nS₁ (2*n) * 4^(2*n/3) * (2*n)^c) at hh
  rw [h2] at hh
  conv at hh =>
    lhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  conv at hh =>
    rhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
        show n=2^k by rfl,←pow_add]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have room := exponent_room hk
  change 6 * (k + (k+1)*nS₁ (2*n)) ≤ n at room
  rw [← h2] at he
  change n ≤ 2*(k+1)*c
  nlinarith [Nat.div_mul_le_self (2*n) 3]




/-- A dyadic reserve of at least t=2^j primes, all in (3t,32jt]. -/
lemma reserve_prime_count {j : ℕ} (hj : 24 ≤ j) :
    ∃ S : Pool, 2^j ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ 3*2^j < p ∧ p ≤ 32*j*2^j := by
  let b := j.log2
  let m := 2^(j+b+4)
  refine ⟨dyadPrimes m, ?_, ?_⟩
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hpos : 0 < m := pow_pos (by decide) _
  have hbig := dyad_prime_count (k := j+b+4) (by omega)
  change m ≤ _*(dyadPrimes m).card at hbig
  have hupper : b ≤ j := log2_le_self _
  have hnext := Nat.lt_log2_self (n := j)
  change j < 2^(b+1) at hnext
  rw [pow_succ] at hnext
  have hn : 2*(j+b+4+1) ≤ 16*(2^b) := by omega
  have hden := mR (2^j) hn
  exact cL ((hden.trans hpow.ge).trans hbig) (by omega)
  intro p hp
  have ⟨hr,hpr⟩ := mf.mp hp
  have ⟨ha,hb⟩ := mem_Ioc.mp hr
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hlow : 3 ≤ 16*2^b := by have := p₂ b; omega
  have hu : 2^b ≤ j := log2_self_le (by omega)
  refine ⟨hpr,lt_of_le_of_lt ((mR _ hlow).trans hpow.ge) ha, ?_⟩
  calc
    p ≤ 2*m := hb
    _ = 32*2^b*2^j := by rw [hpow]; ring
    _ ≤ _ := by gcongr

/-- Sum of the late primes in (4u,8u], at scale u=2^k. -/
lemma tail_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (k+3)*∑ p ∈ dyadPrimes (4*2^k), p := by
  let u := 2^k
  let A := dyadPrimes (4*u)
  have hu : 0 < u := pow_pos (by decide) _
  have h := dyad_prime_count (k := k+2) (by omega)
  have hpow : 2^(k+2) = 4*u := by simp [u,pow_add,mc]
  rw [hpow] at h
  change 4*u ≤ 2*(k+3)*A.card at h
  have hsum : A.card*(4*u) ≤ ∑ p ∈ A, p := by
    rw [← sum_const_nat (m := 4*u) (s := A) (f := λ _ ↦ 4*u) (by simp)]
    exact Finset.sum_le_sum λ p hp ↦ (mem_Ioc.mp (mf.mp hp).1).1.le
  change u^2 ≤ (k+3)*∑ p ∈ A, p
  calc
    u^2 ≤ (2*(k+3)*A.card)*u := by rw [pow_two]; gcongr; omega
    _ ≤ (k+3)*(A.card*(4*u)) := by ring_nf; omega
    _ ≤ _ := mL _ hsum


/-- Quantitative bridge for finite certificate scales: choose an integral dyadic
band above all base primes and below the square of their common lower bound. -/
lemma dyad_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (2*(k+1)) * ∑ p ∈ dyadPrimes (2^k), p := by
  let n : ℕ := 2^k
  let A := dyadPrimes n
  have h := dyad_prime_count hk
  have hs : A.card*n ≤ ∑ p ∈ A, p := by
    rw [← sum_const_nat (m := n) (s := A) (f := λ _ ↦ n) (by simp)]
    exact Finset.sum_le_sum λ p hp ↦ (mem_Ioc.mp (mf.mp hp).1).1.le
  calc
    (2^k)^2 ≤ (2*(k+1)*A.card)*n := by rw [pow_two]; exact mR n h
    _ = (2*(k+1))*(A.card*n) := Nat.mul_assoc _ _ _
    _ ≤ _ := mL _ hs


abbrev scaleT (j : ℕ) := 2^j
abbrev scaleU (j : ℕ) := scaleT j * scaleT j
abbrev scaleH (j : ℕ) := 2*j+1
abbrev scaleD (j : ℕ) := scaleT j / (8*scaleH j)
abbrev scaleBins (j : ℕ) := 16*scaleH j
abbrev scaleM (j : ℕ) := 512*scaleT j*scaleH j
abbrev scaleStart (j : ℕ) :=
  1 + 2*scaleU j*scaleM j + scaleT j*(32*j*scaleT j)

lemma scale_growth {j : ℕ} (hj : 34 ≤ j) :
    32768*(scaleH j)^3 < scaleT j := by
  induction j, hj using le_induction with
  | base => decide
  | succ j hj ih =>
    change _ < 2^(j+1)
    rw [pow_succ (2:ℕ) j]
    have hpoly : (scaleH (j+1))^3 ≤ 2*(scaleH j)^3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
      dsimp [scaleH]
      nlinarith only [zL a,zL (a^2),zL (a^3)]
    change 32768 * (scaleH j)^3 < 2^j at ih
    omega

lemma scale_params {j : ℕ} (hj : 34 ≤ j) :
    1 ≤ scaleH j ∧ 16*scaleH j ≤ scaleT j ∧ 32*j < scaleT j := by
  have h := scale_growth hj
  have h1 : 1 ≤ scaleH j := by simp only [scaleH]; omega
  have hh : scaleH j ≤ (scaleH j)^3 := Nat.le_self_pow (by decide) _
  have h32 : 32*j ≤ 16*scaleH j := by dsimp [scaleH]; omega
  omega

lemma scaleD_pos {j : ℕ} (hj : 34 ≤ j) : 0 < scaleD j := by
  have ⟨h,h1,_⟩ := scale_params hj
  exact Nat.div_pos (by omega) (by positivity)

lemma scaleD_sandwich {j : ℕ} (hj : 34 ≤ j) :
    scaleT j ≤ 16*scaleH j*scaleD j ∧ 8*scaleH j*scaleD j ≤ scaleT j := by
  let m := 8*scaleH j
  have hm : 0 < m := by dsimp [m,scaleH]; positivity
  have hD := scaleD_pos hj
  have hlow : scaleD j*m ≤ scaleT j := Nat.div_mul_le_self _ _
  have hrem : scaleT j % m < m := m₂ _ hm
  have hdecomp : scaleT j%m + m*scaleD j = scaleT j := modDiv _ _
  have hMD : m ≤ m*scaleD j := Nat.le_mul_of_pos_right _ hD
  change (scaleT j ≤ 16*scaleH j*scaleD j) ∧ _
  dsimp [m] at hlow hrem hdecomp hMD
  constructor <;> nlinarith

lemma scale_bins_cover {j : ℕ} (hj : 34 ≤ j) : scaleT j ≤ scaleD j * scaleBins j := by
  simpa [scaleBins, mc] using (scaleD_sandwich hj).1

lemma scale_band_enough {j : ℕ} (hj : 34 ≤ j) :
    scaleT j*scaleD j + scaleBins j*scaleM j < (dyadPrimes (scaleU j)).card := by
  let t := scaleT j
  let h := scaleH j
  let D := scaleD j
  let K := (dyadPrimes (scaleU j)).card
  have hp : 0 < t := p₂ _
  have hh : 0 < h := (scale_params hj).1
  have hg : 32768*h^3 < t := scale_growth hj
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul, pow_add]
  have hK := dyad_prime_count (k := 2*j) (by omega)
  rw [← hU] at hK
  change t*t ≤ 2*h*K at hK
  have hD : 8*h*D ≤ t := (scaleD_sandwich hj).2
  change t*D + (16*h)*(512*t*h) < K
  by_contra! hn
  have hK' := mL (2*h) hn
  have hD' := mR t hD
  have hg' := Nat.mul_lt_mul_of_pos_right hg hp
  nlinarith only [hK,hK',hD',hg']

lemma scale_prime_range {j : ℕ} (hj : 34 ≤ j) : 32*j*scaleT j < scaleU j :=
  Nat.mul_lt_mul_of_pos_right (scale_params hj).2.2 (p₂ _)

lemma scale_offsets {j d : ℕ} (hj : 34 ≤ j) (hd : scaleD j ≤ d) :
    8*scaleU j + d*(32*j*scaleT j) ≤ d*scaleM j := by
  let t := scaleT j
  let h := scaleH j
  have hD := (scaleD_sandwich hj).1
  have ht : t ≤ 16*h*d := hD.trans (mL _ hd)
  have hg := mR t ht
  have hjh : j ≤ h := by dsimp [h,scaleH]; omega
  have hjh' := mR t (mL d hjh)
  change 8*(t*t)+d*(32*j*t) ≤ d*(512*t*h)
  nlinarith only [hg,hjh',zL (d*t*h)]

lemma scaleStart_overlap {j : ℕ} (hj : 34 ≤ j) :
    scaleStart (j+1) ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  let t := scaleT j
  let h := scaleH j
  have ht : 1 ≤ t := p₂ _
  have hh : 2 ≤ h := by dsimp [h,scaleH]; omega
  have hh' : j+1 ≤ h := by dsimp [h,scaleH]; omega
  have ht' : scaleT (j+1) = 2*t := by simp [scaleT,t,_root_.pow_succ']
  have hh2 : scaleH (j+1) = h+2 := by dsimp [h,scaleH]; omega
  have hstart : scaleStart (j+1) ≤ 32768*t^3*h := by
    dsimp only [scaleStart,scaleM,scaleU]
    rw [ht',hh2]
    have a : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
    have b := mL (t^2) hh'
    have c := mR h a
    have d := mL (t^3) (by omega : 2 ≤ h)
    have e : 1 ≤ t^3 := one_le_pow _ _ ht
    nlinarith only [a,b,c,d,e]
  have h2 : 2*h^2 ≤ h^3 := by rw [pow_succ h 2]; nlinarith [mL (h^2) hh]
  have hg : 32768*h^3 < t := scale_growth hj
  have hhg : 32768*h*(h+2) ≤ t := by nlinarith [sq_nonneg (h:ℤ),mL h hh]
  have hsm : (h+2)*scaleStart (j+1) ≤ (t*t)^2 := by
    have a := mL (h+2) hstart
    have b := mL (t^3) hhg
    nlinarith only [a,b]
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul,pow_add]
  have hm := tail_prime_mass (k := 2*j) (by omega)
  rw [← hU] at hm
  change (t*t)^2 ≤ (h+2)*_ at hm
  exact cL (hsm.trans hm) (by omega)

lemma scaleStart_at_base : scaleStart 34 < 10^36 := by decide

/-- Locate the dyadic band for each integer above the finite bridge. -/
lemma exists_covering_scale {n : ℕ} (hn : scaleStart 34 ≤ n) :
    ∃ j : ℕ, 34 ≤ j ∧ scaleStart j ≤ n ∧
      n ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  by_contra! h
  have retained : ∀ j ≥ 34, scaleStart j ≤ n := by
    intro j hj
    induction j, hj using le_induction with
    | base => exact hn
    | succ j hj ih => exact (scaleStart_overlap hj).trans (h j hj ih).le
  have hr := retained (n+34) (by omega)
  let j := n+34
  have hl : j ≤ scaleStart j := by
    have ht : 1 ≤ scaleT j := p₂ _
    have h1 : j ≤ j*scaleT j := Nat.le_mul_of_pos_right _ ht
    have h2 : j*scaleT j ≤ scaleT j*(32*j*scaleT j) := by
      calc
        j*scaleT j ≤ 32*(j*scaleT j) := by omega
        _ = 32*j*scaleT j := by ring
        _ ≤ scaleT j*(32*j*scaleT j) := Nat.le_mul_of_pos_left _ ht
    exact h1.trans (h2.trans (Nat.le_add_left _ _))
  change n+34 ≤ scaleStart (n+34) at hl
  omega


/-- Bucket by position and residue; assign each non-minimum to the minimum of its bucket. -/
lemma frequent_gap {s : Pool} {u t D l M : ℕ} (ht : 0 < t) (hD : 0 < D)
    (hband : ∀ x ∈ s, u ≤ x ∧ x < u+t*t) (hwidth : t ≤ D*l)
    (hmany : t*D + l*M < s.card) :
    ∃ d A, D ≤ d ∧ d < t ∧ M ≤ A.card ∧ A ⊆ s ∧
      (A.image (· + d)) ⊆ s ∧ Disjoint A (A.image (· + d)) := by
  classical
  let E := λ x : ℕ => ((x-u)/t,x%D)
  let G := λ k : ℕ × ℕ => sInf {x : ℕ | x ∈ s ∧ E x = k}
  have spec (x) (hx : x ∈ s) : G (E x) ∈ s ∧ E (G (E x)) = E x :=
    sInf_mem (s := {z : ℕ | z ∈ s ∧ E z = E x}) ⟨x,hx,rfl⟩
  have le_piv (x) (hx : x ∈ s) : G (E x) ≤ x :=
    Nat.sInf_le (show x ∈ {z : ℕ | z ∈ s ∧ E z = E x} from ⟨hx,rfl⟩)
  let keys := (range t) ×ˢ (range D)
  let bases := (s.image E).image G
  have hsub : s.image E ⊆ keys := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mi.mp hk
    have ⟨h1,h2⟩ := hband x hx
    apply mem_product.mpr
    exact ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega)),
      mem_range.mpr (m₂ _ hD)⟩
  have bc : bases.card ≤ t*D := calc
    _ ≤ (s.image E).card := Finset.card_image_le
    _ ≤ keys.card := cM hsub
    _ = _ := by simp [keys]
  have bs : bases ⊆ s := by
    intro x hx
    obtain ⟨_,hk,rfl⟩ := mi.mp hx
    obtain ⟨v,hv,rfl⟩ := mi.mp hk
    exact (spec v hv).1
  let rest := s \ bases
  have rc : l*M < rest.card := by
    have := card_sdiff_add_card_eq_card bs
    dsimp [rest]; omega
  let gap := λ x ↦ x/D - G (E x)/D
  have facts (x) (hx : x ∈ rest) :
      x = G (E x) + D*gap x ∧ 0 < gap x ∧ D*gap x < t := by
    have ⟨hx,hout⟩ := md.mp hx
    let p := G (E x)
    have hpk := spec x hx
    have hp := hband p hpk.1
    have hxb := hband x hx
    have hlt : p < x := lt_of_le_of_ne (le_piv x hx) (by
      intro e; apply hout; rw [← e]; exact iM _ (iM E hx))
    have heq : p%D = x%D := congrArg Prod.snd hpk.2
    have hbin : (p-u)/t = (x-u)/t := congrArg Prod.fst hpk.2
    have hdiv : p/D ≤ x/D := Nat.div_le_div_right hlt.le
    have hid : x = p + D*gap x := by
      change x = p + D*(x/D-p/D)
      rw [Nat.mul_sub]
      have e1 := modDiv x D
      have e2 := modDiv p D
      have e3 := mL D hdiv
      omega
    have hb1 := modDiv (p-u) t
    have hb2 := modDiv (x-u) t
    rw [hbin] at hb1
    have hb3 := m₂ (x-u) ht
    refine ⟨hid, ?_, by omega⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero, Nat.add_zero] at hid
    omega
  have maps (x) (hx : x ∈ rest) : gap x ∈ Icc 1 l := by
    have f := facts x hx
    have hl := lt_of_lt_of_le f.2.2 hwidth
    exact mem_Icc.mpr ⟨f.2.1,(Nat.lt_of_mul_lt_mul_left hl).le⟩
  have ⟨j,hj,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show (Icc 1 l).card*M < rest.card by simpa using rc)
  let S := rest.filter (λ x ↦ gap x = j)
  have hS : M < S.card := hbig
  have props (x) (hx : x ∈ S) : x = G (E x) + D*j ∧ D*j<t ∧ G (E x) ∈ bases := by
    have ⟨hr,hj⟩ := mf.mp hx
    have f := facts x hr
    rw [hj] at f
    exact ⟨f.1,f.2.2,iM _ (iM E (md.mp hr).1)⟩
  let A := S.image (λ x ↦ G (E x))
  have eqim : A.image (· + D*j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha,rfl⟩ := mi.mp hx
      obtain ⟨z,hz,rfl⟩ := mi.mp ha
      rwa [← (props z hz).1]
    · intro hx
      exact mi.mpr ⟨_,iM _ hx,(props x hx).1.symm⟩
  have ⟨z,hz⟩ := card_pos.mp (by omega : 0 < S.card)
  refine ⟨D*j,A, Nat.le_mul_of_pos_right _ (mem_Icc.mp hj).1, (props z hz).2.1, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_image_le (f := (· + D*j)) (s := A); rw [eqim] at this; omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mi.mp hx
    exact bs (props z hz).2.2
  · rw [eqim]; exact λ _ hx ↦ (md.mp (mf.mp hx).1).1
  · rw [eqim]; apply dL.mpr
    intro x hx hsx
    obtain ⟨z,hz,rfl⟩ := mi.mp hx
    exact (md.mp (mf.mp hsx).1).2 (props z hz).2.2


def subsetResidues (d : ℕ) (S : Pool) : Finset (ZMod d) :=
  S.powerset.image λ (T : Pool) => ∑ p ∈ T, (p : ZMod d)

lemma mem_subsetResidues {d : ℕ} {S : Pool} {x : ZMod d} :
    x ∈ subsetResidues d S ↔ ∃ T ⊆ S, ∑ p ∈ T, (p : ZMod d) = x := by
  simp [subsetResidues]

lemma subsetResidues_mono (d : ℕ) {S T : Pool} (h : S ⊆ T) :
    subsetResidues d S ⊆ subsetResidues d T := by
  intro x hx
  obtain ⟨U,hU,rfl⟩ := mem_subsetResidues.mp hx
  exact mem_subsetResidues.mpr ⟨U,hU.trans h,rfl⟩

lemma translate_mem {d p : ℕ} {S : Pool} (hp : p ∉ S) {x : ZMod d}
    (hx : x ∈ subsetResidues d S) : x+p ∈ subsetResidues d (insert p S) := by
  obtain ⟨T,hT,rfl⟩ := mem_subsetResidues.mp hx
  refine mem_subsetResidues.mpr ⟨insert p T, insert_subset_insert _ hT, ?_⟩
  rw [sI (λ h ↦ hp (hT h)), add_comm]

lemma grow_residues {d p : ℕ} [NeZero d] {S : Pool}
    (hp : p ∉ S) (hunit : p.Coprime d) (hne : subsetResidues d S ≠ univ) :
    subsetResidues d S ⊂ subsetResidues d (insert p S) := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨subsetResidues_mono d (iS _ _), ?_⟩
  intro heq
  apply hne
  apply eq_univ_of_forall
  intro x
  have hall (n : ℕ) : (n : ZMod d) * p ∈ subsetResidues d S := by
    induction n with
    | zero => exact mem_subsetResidues.mpr ⟨∅,empty_subset _,by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, heq]
      exact translate_mem hp ih
  let u := ZMod.unitOfCoprime p hunit
  have hh := hall ((x * (↑u⁻¹ : ZMod d)).val)
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hunit] at hh
  change x * (↑u⁻¹ : ZMod d) * ↑u ∈ subsetResidues d S at hh
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hh

lemma residue_lower_bound {d : ℕ} [NeZero d] (S : Pool)
    (hc : ∀ p ∈ S, p.Coprime d) :
    min d (S.card+1) ≤ (subsetResidues d S).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetResidues]
  | @insert p S hp ih =>
    obtain hcp := hc p (mem_insert_self _ _)
    obtain h := ih λ q hq ↦ hc q (mem_insert_of_mem hq)
    rw [card_insert_of_notMem hp]
    by_cases heq : subsetResidues d S = univ
    · have hg := cM (subsetResidues_mono d (iS p S))
      rw [heq,Finset.card_univ,ZMod.card] at hg
      omega
    · have hg := card_lt_card (grow_residues hp hcp heq)
      omega

/-- An attained integer representative of any residue, selected from the unused pool. -/
lemma representative_of_coprime {d : ℕ} (hd : 0 < d) (S : Pool)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ) :
    ∃ T ⊆ S, (∑ p ∈ T, p) ≡ n [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  have hg := residue_lower_bound S hc
  have heq : subsetResidues d S = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    simpa [ZMod.card,min_eq_left hn] using hg
  have hm : (n : ZMod d) ∈ subsetResidues d S := heq ▸ mem_univ _
  have ⟨T,hT,ht⟩ := mem_subsetResidues.mp hm
  exact ⟨T,hT,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ht)⟩

/-- A full progression in one pool and representatives from a disjoint pool
fill all the intermediate values once there is room for the correction sum. -/
lemma interval_of_progression_coprime {d B M : ℕ} (hd : 0 < d)
    (P S : Pool) (hdis : Disjoint P S) (hc : ∀ p ∈ S, p.Coprime d)
    (hcard : d ≤ S.card+1)
    (hprog : ∀ j ≤ M, ∃ U ⊆ P, ∑ p ∈ U, p = B + d*j)
    (n : ℕ) (hlo : B + (∑ p ∈ S, p) ≤ n) (hhi : n ≤ B+d*M) :
    ∃ W ⊆ P ∪ S, ∑ p ∈ W, p = n := by
  have ⟨T,hT,hmod⟩ := representative_of_coprime hd S hc hcard (n-B)
  have hsum : (∑ p ∈ T, p) ≤ ∑ p ∈ S, p := sum_le_sum_of_subset hT
  have ⟨j,hj⟩ := (modEq_iff_dvd' (by omega)).mp hmod
  have hmul : d*j ≤ d*M := by omega
  have hle := cL hmul hd
  have ⟨U,hU,hu⟩ := hprog j hle
  refine ⟨U ∪ T, union_subset_union hU hT, ?_⟩
  rw [sum_union (hdis.mono hU hT),hu]
  omega

/-- Take one element from each disjoint pair at distance d. Switching any j
pairs to their right endpoints realizes the corresponding progression term. -/
lemma fixed_pairs_progression (A : Pool) (d : ℕ)
    (hpair : Disjoint A (A.image (·+d))) (j : ℕ) (hj : j ≤ A.card) :
    ∃ U ⊆ A ∪ A.image (·+d), (∑ p ∈ U, p) = (∑ p ∈ A, p) + d*j := by
  have ⟨T,hT,hcard⟩ := exists_subset_card_eq hj
  have hsub : T.image (·+d) ⊆ A.image (·+d) := image_subset_image hT
  refine ⟨(A \ T) ∪ T.image (·+d), union_subset_union sdiff_subset hsub, ?_⟩
  rw [sum_union (hpair.mono sdiff_subset hsub), sum_image]
  · have hs : (∑ p ∈ A \ T, p) + ∑ p ∈ T, p = ∑ p ∈ A, p := sum_sdiff hT
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
    rw [← add_assoc, hs]
    change _ + j*d = _ + d*j
    rw [mc j d]
  · intro a _ b _ h; exact Nat.add_right_cancel h

lemma interval_of_disjoint_pairs (A S : Pool) (d : ℕ) (hd : 0 < d)
    (hpairs : Disjoint A (A.image (·+d))) (hdis : Disjoint (A ∪ A.image (·+d)) S)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ)
    (hlo : (∑ p ∈ A, p) + ∑ p ∈ S, p ≤ n)
    (hhi : n ≤ (∑ p ∈ A, p) + d*A.card) :
    ∃ W ⊆ (A ∪ A.image (·+d)) ∪ S, ∑ p ∈ W, p = n :=
  interval_of_progression_coprime hd _ _ hdis hc hn (fixed_pairs_progression A d hpairs) n hlo hhi

/-- Append any disjoint finite family whose members each fit the initial width. -/
lemma cover_union_small {P : Pool} {lo hi : ℕ} (hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n)
    (T : Pool) (hd : Disjoint P T) (hgap : ∀ p ∈ T, lo+p ≤ hi+1) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ T, p → Attains (P ∪ T) n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hP
  | @insert p T hp ih =>
    have ih' := ih (hd.mono_right (iS _ _))
      (λ q hq ↦ hgap q (mem_insert_of_mem hq))
    have hpf : p ∉ P := λ h ↦ dL.mp hd h (mem_insert_self _ _)
    have hp' : p ∉ P ∪ T := by simp [hp,hpf]
    have hnew := extend_interval (by omega : lo ≤ hi + ∑ q ∈ T, q) ih' hp'
      (by have := hgap p (mem_insert_self _ _); omega)
    simpa only [union_insert, sI hp, add_assoc,
      add_left_comm, add_comm] using hnew

abbrev primeTail (α τ : ℕ) := (oc α τ).filter PN

lemma primeTail_mem {α τ p : ℕ} :
    p ∈ primeTail α τ ↔ α < p ∧ p ≤ τ ∧ p.Prime := by
  simp [primeTail, and_assoc]

lemma primeTail_succ {α τ : ℕ} :
    primeTail α (τ+1) = if α < τ+1 ∧ (τ+1).Prime
      then insert (τ+1) (primeTail α τ) else primeTail α τ := by
  ext p
  split
  · rename_i h
    simp only [primeTail_mem,mι]
    by_cases h' : p = τ+1
    · subst p; simp [h.1,h.2]
    · constructor
      · rintro ⟨hp,hl,hp'⟩; exact Or.inr ⟨hp,by omega,hp'⟩
      · rintro (he | ⟨hp,hl,hp'⟩)
        · exact False.elim (h' he)
        · exact ⟨hp,by omega,hp'⟩
  · rename_i h
    simp only [primeTail_mem]
    constructor
    · rintro ⟨hp,hl,hp'⟩
      have hneq : p ≠ τ+1 := by rintro rfl; exact h ⟨hp,hp'⟩
      exact ⟨hp,by omega,hp'⟩
    · rintro ⟨hp,hl,hp'⟩; exact ⟨hp,by omega,hp'⟩

/-- Append every prime through top, even when this exceeds the initial width.
Each appended prime pays for the next one, by Bertrand's postulate. -/
lemma tail_primes_cover {P : Pool} {α lo hi : ℕ} (hold : 0 < α)
    (hpool : ∀ p ∈ P, p ≤ α) (_hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n) (hw : lo+2*α ≤ hi+1) (τ : ℕ) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ (oc α τ).filter PN, p →
      Attains (P ∪ (oc α τ).filter PN) n := by
  suffices aux : (∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ primeTail α τ, p →
      Attains (P ∪ primeTail α τ) n) ∧
      (∀ q ∈ primeTail α τ, lo+2*q ≤ hi + (∑ p ∈ primeTail α τ, p) + 1) by
    exact aux.1
  induction τ with
  | zero => simpa [primeTail] using hP
  | succ τ ih =>
    rw [primeTail_succ]
    split
    · rename_i h
      have hf : τ+1 ∉ primeTail α τ := λ hm ↦ by
        have := (primeTail_mem.mp hm).2.1; omega
      have hfP : τ+1 ∉ P := λ hm ↦ by have := hpool _ hm; omega
      have hgap : lo + (τ+1) ≤ hi + (∑ p ∈ primeTail α τ, p) + 1 := by
        by_cases hs : τ+1 ≤ 2*α
        · omega
        have ⟨q, hqprime, hqgt, hqle⟩ := exists_prime_lt_and_le_two_mul
          (τ/2) (by omega)
        have hm := primeTail_mem.mpr (show α < q ∧ q ≤ τ ∧ q.Prime from
          ⟨by omega, by omega, hqprime⟩)
        have := ih.2 q hm; omega
      have hf' : τ+1 ∉ P ∪ primeTail α τ := by simp [hf,hfP]
      have hcov := extend_interval (by omega : lo ≤ hi + ∑ p ∈ primeTail α τ, p) ih.1 hf' hgap
      rw [sI hf, union_insert]
      refine ⟨?_, ?_⟩
      · simpa only [add_assoc,add_comm,add_left_comm] using hcov
      · intro q hq
        rcases mι.mp hq with rfl | hq
        · omega
        · have := ih.2 q hq; omega
    · exact ih

lemma filter_prefix (xs : Nums) (c : ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ j, xs.take j = xs.filter (· < c) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    have ⟨hall,ht⟩ := List.pairwise_cons.mp hs
    by_cases hx : x < c
    · have ⟨j,hj⟩ := ih ht
      exact ⟨j+1, by simp [hx,hj]⟩
    · refine ⟨0, ?_⟩
      have he : xs.filter (· < c) = [] := List.filter_eq_nil_iff.mpr
        λ z hz ↦ by have := hall z hz; simp; omega
      simp [hx,he]

lemma prime_mem_of_dvd {s : Pool} (hs : ∀ p ∈ s, PN p)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  have ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
  have he : q = p := ((Nat.dvd_prime (hs _ hp)).mp hqp).resolve_left hq.ne_one
  exact he ▸ hp

/-- The beginning of the sorted divisor list of a product of distinct primes
whose largest member is below the square of their common lower bound. -/
lemma prime_subset_prefix (s : Pool) (b : ℕ) (hb : 2 ≤ b)
    (hs : ∀ p ∈ s, PN p ∧ b ≤ p ∧ p < b*b) :
    ∃ j, ((((∏ p ∈ s, p).divisors.sort (· ≤ ·)).take j).sum) = 1 + ∑ p ∈ s, p := by
  let m := ∏ p ∈ s, p
  have hm : 0 < m := Finset.prod_pos (λ p hp ↦ (hs p hp).1.pos)
  have prime_mem {q : ℕ} (hq : q.Prime) (h : q ∣ m) := prime_mem_of_dvd (λ p hp ↦ (hs p hp).1) hq h
  have hset : m.divisors.filter (· < b*b) = insert 1 s := by
    ext d
    simp only [mf, mem_divisors, mι, hm.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd,hsmall⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      have ⟨q,hq,hqd⟩ := exists_prime_and_dvd h1
      have ⟨v,he⟩ := hqd
      have hqm : q ∣ m := dvd_trans ⟨v,he⟩ hd
      have hqs := prime_mem hq hqm
      by_cases hv : v = 1
      · exact Or.inr (by simpa [he,hv] using hqs)
      have ⟨r,hr,hrv⟩ := exists_prime_and_dvd hv
      have hvm : v ∣ m := dvd_trans (he ▸ dvd_mul_left v q) hd
      have hrs := prime_mem hr (dvd_trans hrv hvm)
      have hvpos : 0 < v := by
        by_contra! hn
        have : d = 0 := by simp [he,Nat.eq_zero_of_le_zero hn]
        simp [this, hm.ne'] at hd
      have hrv' := Nat.le_of_dvd hvpos hrv
      have hprod := Nat.mul_le_mul (hs q hqs).2.1 (le_trans (hs r hrs).2.1 hrv')
      omega
    · rintro (rfl | h)
      · exact ⟨one_dvd _, by nlinarith⟩
      · exact ⟨dvd_prod_of_mem id h,(hs _ h).2.2⟩
  have ⟨j,hj⟩ := filter_prefix (m.divisors.sort (· ≤ ·)) (b*b) (pairwise_sort _ _)
  refine ⟨j, ?_⟩
  change ((m.divisors.sort (· ≤ ·)).take j).sum = _
  rw [hj]
  have hmulti : ((m.divisors.sort (· ≤ ·)).filter (· < b*b) : Multiset ℕ) =
      (insert 1 s).val := by
    rw [← hset]
    change Multiset.filter (· < b*b) (↑(m.divisors.sort (· ≤ ·)) : Multiset ℕ) = _
    rw [sort_eq]; rfl
  have hsum := congrArg Multiset.sum hmulti
  have h1 : 1 ∉ s := λ h ↦ (hs 1 h).1.not_dvd_one (dvd_refl _)
  simpa [h1, Multiset.sum_coe] using hsum


/-- Assemble one large-scale interval from the count estimates. The endpoints refer to
the divisor sum itself, including the initial divisor one. -/
lemma large_band_coverage {j t D l M : ℕ} (hj : 24 ≤ j) (ht : t = 2^j)
    (hD : 0 < D) (hl : t ≤ D*l)
    (hcount : t*D+l*M < (dyadPrimes (t*t)).card)
    (hwidth : 8*(t*t) + D*(32*j*t) ≤ D*M)
    (hreserve : 32*j*t < t*t) (htbig : 3 < t) (n : ℕ)
    (hnlo : 1+2*(t*t)*M+t*(32*j*t) ≤ n)
    (hnhi : n ≤ ∑ p ∈ dyadPrimes (4*(t*t)), p) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  classical
  let u := t*t
  have hu : 0 < u := Nat.mul_pos (by omega) (by omega)
  have prop {v p : ℕ} (hp : p ∈ dyadPrimes v) : p.Prime ∧ v < p ∧ p ≤ 2*v := by
    have h := mf.mp hp
    exact ⟨h.2,mem_Ioc.mp h.1⟩
  have ⟨d, A0, hdD, hdt, hM, has, hbs, hdis⟩ := frequent_gap
    (s := dyadPrimes u) (u := u+1) (by omega : 0<t) hD
    (λ x hx ↦ by have ⟨_, h1,h2⟩ := prop hx; dsimp [u] at *; omega) hl hcount
  have ⟨A,hA,ac⟩ := exists_subset_card_eq hM
  have hAA : A ⊆ dyadPrimes u := hA.trans has
  have hAB : A.image (·+d) ⊆ dyadPrimes u := (image_subset_image hA).trans hbs
  have ⟨S0,hSc,hSp⟩ := reserve_prime_count hj
  rw [← ht] at hSc hSp
  have ⟨S,hS,sc⟩ := exists_subset_card_eq (hdt.le.trans hSc)
  have ps {p} (hp : p ∈ S) := hSp p (hS hp)
  have hsdis : Disjoint (A ∪ A.image (·+d)) S := by
    apply dL.mpr
    intro x hx hy
    have hm := (union_subset hAA hAB) hx
    have hu' := (prop hm).2.1
    have hx' := (ps hy).2.2
    omega
  let P := (A ∪ A.image (·+d)) ∪ S
  let B := ∑ p ∈ A, p
  let R := ∑ p ∈ S, p
  have Rle : R ≤ d*(32*j*t) := by
    calc
      R ≤ S.card • (32*j*t) := sum_le_card_nsmul _ _ _ (λ p hp ↦ (ps hp).2.2)
      _ = _ := by simp [sc]
  have Ble : B ≤ M*(2*u) := by
    calc
      B ≤ A.card • (2*u) := sum_le_card_nsmul _ _ _ (λ p hp ↦ (prop (hAA hp)).2.2)
      _ = _ := by simp [ac]
  have hcop (p) (hp : p ∈ S) : p.Coprime d := by
    apply (ps hp).1.coprime_iff_not_dvd.mpr
    exact not_dvd_of_pos_of_lt (by omega) (by have := (ps hp).2.1; omega)
  have hbase : ∀ v, B+R ≤ v → v ≤ B+d*M → Attains P v := by
    intro v hlo hhi
    apply interval_of_disjoint_pairs A S d (by omega)
      (hdis.mono hA (image_subset_image hA)) hsdis hcop (by omega) v hlo
    simpa [ac] using hhi
  have hdwidth : R+8*u ≤ d*M := by
    have hm : 32*j*t ≤ M := by
      have hmult : D*(32*j*t) ≤ D*M := by omega
      exact cL hmult hD
    have he1 := mL (d-D) hm
    have he2 := Nat.sub_add_cancel hdD
    have e1 : (d-D)*(32*j*t) + D*(32*j*t) = d*(32*j*t) := by rw [← add_mul,he2]
    have e2 : (d-D)*M + D*M = d*M := by rw [← add_mul,he2]
    dsimp [u]; omega
  have pP {p} (hp : p ∈ P) : p.Prime ∧ 3*t < p ∧ p ≤ 2*u := by
    rcases mem_union.mp hp with h | h
    · have ⟨hp,hlo,hhi⟩ := prop ((union_subset hAA hAB) h)
      have hu' : 3*t ≤ u := mR t htbig.le
      exact ⟨hp,by omega,hhi⟩
    · have ⟨hp,hlo,hhi⟩ := ps h
      exact ⟨hp,hlo,by dsimp [u]; omega⟩
  let T := dyadPrimes (4*u)
  have hPT : Disjoint P T := by
    apply dL.mpr; intro p hp ht'
    have := (pP hp).2.2; have := (prop ht').2.1; omega
  have hstart : B+R+1 ≤ n := by
    have := mR (32*j*t) hdt.le
    rw [mc M] at Ble
    dsimp [u] at Ble; omega
  have ⟨W,hW,hval⟩ := cover_union_small (by omega : B+R≤B+d*M) hbase T hPT
    (λ p hp ↦ by have := (prop hp).2.2; omega)
    (n-1) (by omega) (by change n ≤ ∑ p ∈ T, p at hnhi; omega)
  have hW' : ∀ p ∈ W, p.Prime ∧ 3*t ≤ p ∧ p < (3*t)*(3*t) := by
    intro p hp
    have he : 8*u < (3*t)*(3*t) := by dsimp [u]; nlinarith
    rcases mem_union.mp (hW hp) with h | h
    · have ⟨hpp,hlo,hhi⟩ := pP h
      exact ⟨hpp,hlo.le,by omega⟩
    · have ⟨hpp,hlo,hhi⟩ := prop h
      have hut : 3*t ≤ u := mR t htbig.le
      exact ⟨hpp,by omega,by omega⟩
  have ⟨k,hk⟩ := prime_subset_prefix W (3*t) (by omega) hW'
  exact ⟨_,Finset.prod_pos (λ p hp ↦ (hW' p hp).1.pos), k, by rw [hk,hval]; omega⟩


lemma from_scale_start (n : ℕ) (hn : scaleStart 34 ≤ n) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  have ⟨j,hj,hlo,hhi⟩ := exists_covering_scale hn
  have hb : 3 < scaleT j := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)
    change 3<2^j
    omega
  exact large_band_coverage (j := j) (by omega) rfl (scaleD_pos hj)
    (scale_bins_cover hj) (scale_band_enough hj) (scale_offsets hj le_rfl)
    (scale_prime_range hj) hb n hlo hhi


lemma sorted_divs (m : ℕ) (hm : 0 < m) :
    (ds₀ m).sort (· ≤ ·) = (List.range (m+1)).filter (λ d ↦ d ∣ m) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact sortedLT_sort _
  · exact (List.pairwise_lt_range.filter _).sortedLT
  intro d
  simp only [ms, mem_divisors, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h,_⟩
    exact ⟨by have := Nat.le_of_dvd hm h; omega, h⟩
  · rintro ⟨_,h⟩
    exact ⟨h,hm.ne'⟩

-- Entry 100*m+j records a number and the length of its divisor prefix.
def entry (i : ℕ) := ([
    100, 101, 0, 202, 302, 0, 502, 403, 702, 1503, 1204,
    2103, 604, 903, 1302, 804, 1205, 3005, 1004, 4205, 1902, 1805,
    2005, 5703, 1404, 3606, 4603, 3006, 1206, 10205, 2902, 1605, 2104,
    4206, 6203, 8407, 2204, 3607, 3702, 1806, 2704, 6305, 2006, 5005,
    4302, 6606, 5205, 12903, 3304, 7505, 4007, 7806, 4808, 22007, 3404,
    3608, 2806, 4903, 6009, 26503, 2408, 13208, 6102, 3206, 5607, 11705,
    5407, 10007, 6702, 9009, 8409, 20103, 3008, 9805, 7007, 19006, 4809,
    21903, 4506, 14410, 5704, 12609, 10809, 23703, 4406, 18011, 12011, 7210] : Nums)[i]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma smallEntries : ∀ i : Fin 88, i.val ≠ 2 → i.val ≠ 5 →
    0 < entry i / 100 ∧
    (((List.range (entry i / 100 + 1)).filter (λ d ↦ d ∣ entry i / 100)).take (entry i % 100)).sum = i.val := by
  decide +kernel

/-- Explicit divisor-prefix witnesses for all admissible targets below 88. -/
lemma small_prefix (n : ℕ) (hn : n < 88) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((ds₀ m).sort (· ≤ ·)).take j).sum = n := by
  have ⟨pos, total⟩ := smallEntries ⟨n, hn⟩ h2 h5
  refine ⟨entry n / 100, pos, entry n % 100, ?_⟩
  rw [sorted_divs _ pos]
  exact total

def seedPick (F : Nums) (n : ℕ) :=
  ∃ s : Pool, (∀ x ∈ s, x ∈ F) ∧ ∑ x ∈ s, x = n

def pairTerms : Pairs → Nums
  | [] => []
  | (p,g)::tail => p :: (p+2*g) :: pairTerms tail

def pairBase (σ : Pairs) : ℕ := (σ.map Prod.fst).sum
def pairWidth (σ : Pairs) : ℕ := (σ.map Prod.snd).sum

def pairOK : Pairs → Bool
  | [] => true
  | (_,g)::tail => decide (g ≤ pairWidth tail + 1) && pairOK tail

lemma append_pick {l L : Nums} {p v : ℕ} (fresh : p ∉ l)
    (inc : ∀ x ∈ l, x ∈ L) (hp : p ∈ L) (h : seedPick l v) : seedPick L (p+v) := by
  have ⟨s, hs, he⟩ := h
  refine ⟨insert p s, ?_, ?_⟩
  · intro x hx
    rcases mι.mp hx with rfl | hx
    · exact hp
    · exact inc _ (hs _ hx)
  · rw [sI (λ hm ↦ fresh (hs p hm)), he]

lemma pair_sound (σ : Pairs) (hw : pairOK σ = true)
    (hd : (pairTerms σ).Nodup) :
    ∀ j ≤ pairWidth σ, seedPick (pairTerms σ) (pairBase σ + 2*j) := by
  induction σ with
  | nil =>
    intro j hj
    have hj' : j = 0 := by simpa [pairWidth] using hj
    exact ⟨∅, by simp, by simp [hj',pairBase]⟩
  | cons h tail ih =>
    have ⟨p,g⟩ := h
    simp only [pairTerms, List.nodup_cons] at hd
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    intro j hj
    have hlen : j ≤ g + pairWidth tail := hj
    have hin : ∀ x ∈ pairTerms tail, x ∈ pairTerms ((p,g)::tail) := by
      intro x hx; exact tm _ (tm _ hx)
    by_cases hsmall : j ≤ pairWidth tail
    · have h := append_pick (p:=p) (l:=pairTerms tail)
          (λ hx ↦ hd.1 (tm _ hx)) hin (by simp [pairTerms])
          (ih hw.2 hd.2.2 j hsmall)
      simpa [pairBase, add_assoc] using h
    · have hs := ih hw.2 hd.2.2 (j-g) (by omega)
      have h := append_pick hd.2.1 hin (by simp [pairTerms]) hs
      have heq : p + 2*g + (pairBase tail + 2*(j-g)) =
          pairBase ((p,g)::tail) + 2*j := by
        change _ = (p + pairBase tail) + 2*j
        omega
      simpa only [heq] using h

def finitePrimeSeed (s κ lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ V : Pool,
    (∀ p ∈ V, s ≤ p ∧ p ≤ κ ∧ p.Prime) ∧ ∑ p ∈ V, p = n

lemma bridge_sound (σ : Pairs) (q₀ s κ : ℕ)
    (hw : pairOK σ = true) (hd : (q₀ :: pairTerms σ).Nodup)
    (hodd : q₀ % 2 = 1)
    (hp : ∀ p ∈ q₀ :: pairTerms σ, s ≤ p ∧ p ≤ κ ∧ p.Prime) :
    finitePrimeSeed s κ (pairBase σ+q₀) (pairBase σ+2*pairWidth σ) := by
  intro n hlo hhi
  have ⟨hf, hd⟩ := List.nodup_cons.mp hd
  have hPick : seedPick (q₀::pairTerms σ) n := by
    by_cases par : (n-pairBase σ)%2 = 0
    · let j := (n-pairBase σ)/2
      have hj : j ≤ pairWidth σ := by dsimp [j]; omega
      have ⟨g,hg,he⟩ := pair_sound σ hw hd j hj
      exact ⟨g,λ p h ↦ tm _ (hg p h), by dsimp [j] at he; omega⟩
    · let j := (n-pairBase σ-q₀)/2
      have hj : j ≤ pairWidth σ := by dsimp [j]; omega
      have h := append_pick hf (λ x h ↦ tm q₀ h)
          (hm₀) (pair_sound σ hw hd j hj)
      have eq : q₀ + (pairBase σ + 2*j) = n := by dsimp [j]; omega
      exact eq ▸ h
  have ⟨g,hg,he⟩ := hPick
  exact ⟨g,λ p h ↦ hp p (hg p h),he⟩


def seedMask : Nums → ℕ
  | [] => 1
  | p::l => let m := seedMask l; m ||| (m <<< p)

lemma seedMask_sound (l : Nums) (hd : l.Nodup) (n : ℕ)
    (h : (seedMask l).testBit n = true) : seedPick l n := by
  induction l generalizing n with
  | nil =>
    have hn := testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨∅,by simp,by simp [hn]⟩
  | cons p l ih =>
    have ⟨hf,hd⟩ := List.nodup_cons.mp hd
    simp only [seedMask, testBit_or, Bool.or_eq_true, testBit_shiftLeft] at h
    rcases h with hy | hy
    · have ⟨s,hs,he⟩ := ih hd _ hy
      exact ⟨s,λ x hx ↦ tm _ (hs x hx), he⟩
    · have hy' : p ≤ n ∧ (seedMask l).testBit (n-p) = true := by
        simpa using hy
      have h := append_pick hf (λ x hx ↦ tm p hx) hm₀
        (ih hd _ hy'.2)
      simpa [Nat.add_sub_of_le hy'.1] using h

lemma small_seed_sound (l : Nums) (s κ lo count : ℕ) (hd : l.Nodup)
    (hp : ∀ p ∈ l, s ≤ p ∧ p ≤ κ ∧ p.Prime)
    (hok : (List.range (count+1)).all (λ k ↦ (seedMask l).testBit (lo+k)) = true) :
    finitePrimeSeed s κ lo (lo+count) := by
  intro n hlo hhi
  have hn := List.all_eq_true.mp hok (n-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at hn
  have ⟨g,hg,he⟩ := seedMask_sound _ hd n hn
  exact ⟨g, λ p h ↦ hp _ (hg p h), he⟩


/-- One sieve for a whole list: nothing in 2..k*k+1 shares a factor with its product. -/
lemma isSeed (l : Nums) (s κ k : ℕ)
    (h : 1 < s ∧ κ < k*k*(k*k) ∧ (∀ p ∈ l, s ≤ p ∧ p ≤ κ) ∧
      ∀ a < k, ((a*k+2).ascFactorial k).Coprime l.prod) :
    ∀ p ∈ l, s ≤ p ∧ p ≤ κ ∧ p.Prime := by
  intro p hp
  have ⟨hs,hc,hb,h⟩ := h
  have ⟨h1,h2⟩ := hb p hp
  refine ⟨h1,h2,by_contra λ hn ↦ ?_⟩
  have hq := minFac_sq_le_self (by omega) hn
  have hq' := minFac_prime (by omega : p ≠ 1)
  have hq2 := hq'.two_le
  have hl : p.minFac - 2 < k*k := by nlinarith [Nat.sub_le p.minFac 2]
  have hk : 0 < k := pos_of_ne_zero (by rintro rfl; simp at hc)
  refine hq'.not_dvd_one (h _ (Nat.div_lt_of_lt_mul hl) ▸ Nat.dvd_gcd ?_
    ((minFac_dvd p).trans (List.dvd_prod hp)))
  rw [ascFactorial_eq_prod_range]
  have := Nat.div_add_mod' (p.minFac-2) k
  exact (dvd_of_eq (by omega)).trans
    (dvd_prod_of_mem _ (mem_range.mpr (m₂ (p.minFac-2) hk)))

/-- Recover the bounded powers of two used as gaps in the three finite witnesses. -/
def gaps (s : ℕ) (ds : Nums) : Pairs :=
  ds.mapIdx λ i d ↦ (s + d, min (s / 4) (2 ^ (ds.length - 1 - i)))

def cert2048 := gaps 2048
  [629, 599, 545, 509, 455, 419, 389, 341, 335, 299, 131, 65, 189, 155, 63, 95, 51, 5, 105, 89, 33]

def cert1000000 := gaps 1000000
  [1369, 1303, 1177, 1081, 973, 931, 859, 847, 691, 619, 409, 609, 679, 273, 133, 213, 397, 183, 193, 3, 211, 33, 253, 249, 199, 171, 151, 117, 37]

def cert10000000000 := gaps 10000000000
  [6157, 4687, 4477, 3859, 3787, 3523, 3289, 3199, 2527, 1873, 1519, 1593, 391, 1047, 1087, 741, 319, 1377, 991, 963, 889, 999, 631, 753, 121, 1383, 2941, 207, 259, 1533, 679, 141, 403, 723, 589, 537, 19, 33, 469, 1041, 61, 597, 277]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma primeSeeds :
    finitePrimeSeed 16 64 87 215 ∧
    finitePrimeSeed 64 256 232 744 ∧
    finitePrimeSeed 2048 4096 50572 61819 ∧
    finitePrimeSeed 1000000 2000000 30014444 35038649 ∧
    finitePrimeSeed 10000000000 15001000000 440000062794 493589997281 :=
  ⟨small_seed_sound [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 64 87 128 (by decide) (isSeed _ _ _ 3 (by decide +kernel)) (by decide),
   small_seed_sound [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] 64 256 232 512 (by decide) (isSeed _ _ _ 5 (by decide +kernel)) (by decide),
   bridge_sound cert2048 2063 2048 4096 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 9 (by decide +kernel)),
   bridge_sound cert1000000 1000081 1000000 2000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 38 (by decide +kernel)),
   bridge_sound cert10000000000 10000000103 10000000000 15001000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 350 (by decide +kernel))⟩


abbrev prefixWitness (n : ℕ) :=
  ∃ m > 0, ∃ j : ℕ, (((ds₀ m).sort (· ≤ ·)).take j).sum = n

lemma prime_seed_span {s κ lo hi τ ρ : ℕ}
    (seed : finitePrimeSeed s κ lo hi)
    (hs : 2 ≤ s) (hsc : s ≤ κ) (hc' : κ < s*s)
    (ht : τ < s*s) (hlo : lo ≤ hi) (hw : lo+2*κ ≤ hi+1)
    (hmass : ρ ≤ hi + ∑ p ∈ (oc κ τ).filter PN, p)
    (n : ℕ) (hstart : 1+lo ≤ n) (hend : n ≤ ρ+1) : prefixWitness n := by
  let P := (Icc s κ).filter PN
  have hP : ∀ v, lo ≤ v → v ≤ hi → Attains P v := by
    intro v hv hv'
    have ⟨T,hT,ht⟩ := seed v hv hv'
    exact ⟨T, λ q hq ↦ mf.mpr
      ⟨mem_Icc.mpr ⟨(hT q hq).1,(hT q hq).2.1⟩,(hT q hq).2.2⟩,ht⟩
  have ⟨U,hU,hu⟩ := tail_primes_cover (by omega : 0 < κ)
    (λ q (hq : q ∈ P) => (mem_Icc.mp (mf.mp hq).1).2)
    hlo hP hw τ (n-1) (by omega) (by omega)
  have hinfo : ∀ p ∈ U, PN p ∧ s ≤ p ∧ p < s*s := by
    intro p hp
    rcases mem_union.mp (hU hp) with h | h
    · have ⟨hbound,hpr⟩ := mf.mp h
      have ⟨hl,hr⟩ := mem_Icc.mp hbound
      exact ⟨hpr,hl,by omega⟩
    · have ⟨hbound,hpr⟩ := mf.mp h
      have ⟨hl,hr⟩ := mem_Ioc.mp hbound
      exact ⟨hpr,by omega,by omega⟩
  have ⟨j,hj⟩ := prime_subset_prefix U s hs hinfo
  exact ⟨_, Finset.prod_pos (λ p hp ↦ (hinfo p hp).1.pos), j, by omega⟩

lemma mass_of_subset {α τ β : ℕ} (T : Pool)
    (h : ∀ p ∈ T, α < p ∧ p ≤ τ ∧ p.Prime) (hbound : β ≤ ∑ p ∈ T, p) :
    β ≤ ∑ p ∈ (oc α τ).filter PN, p := by
  exact hbound.trans (sum_le_sum_of_subset (λ p hp ↦
    mf.mpr ⟨mem_Ioc.mpr ⟨(h p hp).1,(h p hp).2.1⟩,(h p hp).2.2⟩))

lemma mass_of_dyad {κ τ k β : ℕ} (hk : 24 ≤ k)
    (hlo : κ ≤ 2^k) (hhi : 2*2^k ≤ τ) (hm : (2*(k+1))*β ≤ (2^k)^2) :
    β ≤ ∑ p ∈ (oc κ τ).filter PN, p := by
  apply mass_of_subset (dyadPrimes (2^k))
  · intro p hp
    have ⟨hb, hprime⟩ := mf.mp hp
    have ⟨hpl,hph⟩ := mem_Ioc.mp hb
    exact ⟨by omega,by omega,hprime⟩
  · exact cL (hm.trans (dyad_prime_mass hk)) (by omega)

lemma bridge_mass_64 :
    100 ≤ ∑ p ∈ (oc 64 255).filter PN, p := by
  apply mass_of_subset ({223} : Pool)
  · intro p hp
    obtain rfl := m₁.mp hp
    norm_num
  · decide

lemma bridge_mass_256 :
    51000 ≤ ∑ p ∈ (oc 256 4095).filter PN, p := by
  apply mass_of_subset ({3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917} : Pool)
  · intro p hp
    simp only [mι,m₁] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

lemma bridge_mass_4096 :
    30100000 ≤ ∑ p ∈ (oc 4096 4194303).filter PN, p := by
  apply mass_of_subset ({3900067,3900097,3900121,3900131,3900167,3900199,3900223,3900227} : Pool)
  · intro p hp
    simp only [mι,m₁] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

lemma finite_bridge (n : ℕ) (hn : n < 10^36) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((ds₀ m).sort (· ≤ ·)).take j).sum = n := by
  have ⟨seed16, seed64, seed2048, seed1000000, seed10000000000⟩ := primeSeeds
  by_cases h : n < 88
  · exact small_prefix n h h2 h5
  by_cases h1 : n ≤ 233
  · refine prime_seed_span seed16 ?_ ?_ ?_ (τ := 255)
      ?_ ?_ ?_ (ρ := 315)
      (by have := bridge_mass_64; omega) n (by omega) (by omega) <;> decide
  by_cases h2a : n ≤ 50573
  · refine prime_seed_span seed64 ?_ ?_ ?_ (τ := 4095)
      ?_ ?_ ?_ (ρ := 51744)
      (by have := bridge_mass_256; omega) n (by omega) (by omega) <;> decide
  by_cases h3 : n ≤ 30014445
  · refine prime_seed_span seed2048 ?_ ?_ ?_ (τ := 4194303)
      ?_ ?_ ?_ (ρ := 30161819)
      (by have := bridge_mass_4096; omega) n (by omega) (by omega) <;> decide
  by_cases h4 : n ≤ 440000062795
  · have hm := mass_of_dyad (κ := 2000000) (τ := 999999999999) (k := 38)
      (β := 440000062795) (by decide) (by decide) (by decide) (by decide)
    refine prime_seed_span seed1000000 ?_ ?_ ?_
      (τ := 999999999999) ?_ ?_ ?_ (ρ := 440000062795)
      (by omega) n (by omega) (by omega) <;> decide
  have hm := mass_of_dyad (κ := 15001000000) (τ := 99999999999999999999) (k := 65)
    (β := 10^36) (by decide) (by decide) (by decide) (by decide)
  refine prime_seed_span seed10000000000 ?_ ?_ ?_
    (τ := 99999999999999999999) ?_ ?_ ?_ (ρ := 10^36)
    (by omega) n (by omega) (by omega) <;> decide

lemma exceptional_sums (m : ℕ) (hm : 0 < m) (j : ℕ) :
    let n := ((m.divisors.sort (· ≤ ·)).take j).sum
    n ≠ 2 ∧ n ≠ 5 := by
  let L := m.divisors.sort (· ≤ ·)
  change (L.take j).sum ≠ 2 ∧ (L.take j).sum ≠ 5
  have hpos (x) (hx : x ∈ L) : 0 < x :=
    pos_of_mem_divisors ((ms _).mp hx)
  have h1 : 1 ∈ L := (ms _).mpr (mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩)
  have h4 (h : 4 ∈ L) : 2 ∈ L := by
    have hm4 := (mem_divisors.mp ((ms _).mp h)).1
    exact (ms _).mpr (mem_divisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) hm4,hm.ne'⟩)
  have ho : L.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  generalize he : L = xs at *
  cases xs with
  | nil => simp at h1
  | cons x xs =>
    have hxpos := hpos x (hm₀)
    have ⟨hxs,ho⟩ := List.pairwise_cons.mp ho
    have hx : x=1 := by
      rcases List.mem_cons.mp h1 with e | h
      · omega
      · have := hxs 1 h; omega
    subst x
    cases j with
    | zero => simp
    | succ j =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hy := hxs y hm₀
        have hys : ∀ w ∈ ys, y < w := (List.pairwise_cons.mp (by assumption : (y::ys).Pairwise (· < ·))).1
        have hy4 : y ≠ 4 := by
          rintro rfl
          have hh := h4 (by simp)
          simp at hh
          have := hys 2 hh
          omega
        cases j with
        | zero => simp
        | succ j =>
          cases ys with
          | nil => simp; omega
          | cons z zs =>
            have hz := hys z hm₀
            cases j with
            | zero => simp; omega
            | succ j => simp; omega


end A167485Research

open A167485Research in
theorem OMA.solution : type_of% @OMA.S_oeis_a167485.main := λ n ↦ by
  constructor
  · rintro ⟨m,hm,k,hk⟩
    exact hk ▸ exceptional_sums m hm k
  · rintro ⟨h2,h5⟩
    by_cases h : n < 10^36
    · exact finite_bridge n h h2 h5
    · exact from_scale_start n
        (le_trans scaleStart_at_base.le (Nat.le_of_not_gt h))
