import OMAReductions.R_oeis_a083552_R1
import Mathlib

/-!
# A083552. Removing intervening primes at the fourth logarithm

Use three fixed shifts at the least possible initial gap above 3.
The lower bound need only be unbounded after multiplication by one
logarithm. The second input is an upper sieve estimate for four primes.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a083552_R1_H2_R1
open OMA.S_oeis_a083552 Finset ArithmeticFunction Filter
open scoped ArithmeticFunction

lemma successive {x y : ℕ} (px : x.Prime) (py : y.Prime) (lt : x < y)
    (no : ∀ a : ℕ, x < a → a < y → ¬a.Prime) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  have mono := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have e := Nat.nth_count px
  have f := Nat.nth_count py
  have h : Nat.count Nat.Prime x < Nat.count Nat.Prime y := by
    rw [← mono.lt_iff_lt, e, f]; exact lt
  by_contra ne
  apply no _ _ _ (Nat.prime_nth_prime (Nat.count Nat.Prime x+1))
  · have h' := mono (Nat.lt_succ_self (Nat.count Nat.Prime x))
    rwa [e] at h'
  · have h' := mono (show Nat.count Nat.Prime x+1 < Nat.count Nat.Prime y by omega)
    rwa [f] at h'

lemma read_gaps {x g m : ℕ} (hg : 0 < g) (hm : 1 ≤ m)
    (p : x.Prime) (q : (x+g).Prime) (r : (x+(g+m*g)).Prime)
    (clear : ∀ j : ℕ, 0 < j → j < g+m*g → j ≠ g → ¬(x+j).Prime) :
    d (Nat.count Nat.Prime x+1) = g ∧ d (Nat.count Nat.Prime x+2) = m*g := by
  have pos : 0 < m*g := by positivity
  have a := successive p q (by omega) (by
    intro y h k
    simpa [Nat.add_sub_of_le h.le] using clear (y-x) (by omega) (by omega) (by omega))
  have b := successive q r (by omega) (by
    intro y h k
    simpa [Nat.add_sub_of_le (show x ≤ y by omega)] using
      clear (y-x) (by omega) (by omega) (by omega))
  have c : Nat.count Nat.Prime (x+(g+m*g)) = Nat.count Nat.Prime x + 2 := by omega
  unfold d
  rw [Nat.add_sub_cancel, show Nat.count Nat.Prime x + 2 - 1 = Nat.count Nat.Prime x + 1 by omega,
      ← c, ← a, Nat.nth_count p, Nat.nth_count q, Nat.nth_count r]
  omega

lemma avoid_small {x p : ℕ} (px : x.Prime) (hp : p.Prime) (lt : p < x) :
    ¬p ∣ x := by
  intro h
  rcases (Nat.dvd_prime px).mp h with e|e
  · exact hp.ne_one e
  · omega

/-- Every occurrence starting above 3 has a multiple of this initial gap. -/
lemma required {x g m : ℕ} (hx : 3 < x)
    (p : x.Prime) (q : (x+g).Prime) (r : (x+(g+m*g)).Prime) :
    (if m%3=1 then 6 else 2) ∣ g := by
  have a := avoid_small p Nat.prime_two (by omega)
  have b := avoid_small q Nat.prime_two (by omega)
  split
  · rename_i hm
    have c := avoid_small p Nat.prime_three hx
    have d := avoid_small q Nat.prime_three (by omega)
    have e := avoid_small r Nat.prime_three (by omega)
    have k : (m*g)%3 = g%3 := by rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]
    have h3 : 3 ∣ g := by
      have v : x%3 = 1 ∨ x%3 = 2 := by omega
      have := Nat.mod_lt g (by decide : 0 < 3)
      rcases v with v|v <;> interval_cases r' : g%3 <;> omega
    omega
  · omega

lemma not_both {p x : ℕ} (hp : 3 < p) :
    ¬(p ∣ 1+x ∧ p ∣ 2+x) ∧ ¬(p ∣ 1+x ∧ p ∣ 3+x) ∧ ¬(p ∣ 2+x ∧ p ∣ 3+x) := by
  have one : ¬p ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have two : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  refine ⟨fun h => one ?_,fun h => two ?_,fun h => one ?_⟩
  all_goals
    have e := Nat.dvd_sub h.2 h.1
    rw [Nat.add_sub_add_right] at e
    exact e

/-- The least gap passes every local obstruction for the three shifts. -/
lemma admissible (m p : ℕ) (hp : p.Prime) :
    let g := if m%3=1 then 6 else 2
    ∃ r : ℕ, ¬p ∣ r ∧ ¬p ∣ r+g ∧ ¬p ∣ r+(g+m*g) := by
  intro g
  have low := hp.two_le
  by_cases t : p ≤ 3
  · interval_cases p
    · refine ⟨1,?_⟩; unfold g; split <;> omega
    · unfold g
      split
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
  · have a := not_both (x := g) (by omega : 3 < p)
    have b := not_both (x := g+m*g) (by omega : 3 < p)
    have c (i : ℕ) (h : 1 ≤ i) (k : i ≤ 3) : ¬p ∣ i := fun d => by
      have := Nat.le_of_dvd h d; omega
    by_contra! h
    have f := h 1 (c 1 (by decide) (by decide))
    have l := h 2 (c 2 (by decide) (by decide))
    have u := h 3 (c 3 (by decide) (by decide))
    tauto

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429301 (same author's separated lemma)
lemma separated {x y : ℕ} (px : IsPrimePow x) (py : IsPrimePow y)
    (eq : x.minFac = y.minFac) (lt : x < y) : 2*x ≤ y := by
  obtain ⟨a, _, _, ha⟩ := (isPrimePow_nat_iff_bounded_log_minFac x).mp px
  obtain ⟨b, _, _, hb⟩ := (isPrimePow_nat_iff_bounded_log_minFac y).mp py
  rw [eq] at ha
  have hp := Nat.minFac_prime (show y ≠ 1 by rintro rfl; exact not_isPrimePow_one py)
  have ab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_right hp.pos h
    omega
  calc
    2*x ≤ y.minFac*x := Nat.mul_le_mul_right _ hp.two_le
    _ = y.minFac^(a+1) := by rw [ha, pow_succ, mul_comm]
    _ ≤ y.minFac^b := Nat.pow_le_pow_right hp.pos ab
    _ = y := hb.symm

lemma power_count {N j : ℕ} (hj : j ≤ N) (D : Finset ℕ)
    (hD : ∀ x ∈ D, x ∈ Ico N (2*N) ∧ IsPrimePow (x+j) ∧ ¬(x+j).Prime) :
    D.card ≤ Nat.sqrt (8*N) := by
  have one (x y : ℕ) (hx : x ∈ D) (hy : y ∈ D)
      (eq : (x+j).minFac = (y+j).minFac) : ¬x < y := by
    intro lt
    obtain ⟨xl,xu⟩ := mem_Ico.mp (hD x hx).1
    obtain ⟨yl,yu⟩ := mem_Ico.mp (hD y hy).1
    have sep := separated (hD x hx).2.1 (hD y hy).2.1 eq (by omega)
    omega
  have inj : Set.InjOn (fun x => (x+j).minFac) (D : Set ℕ) := by
    intro x hx y hy eq
    exact le_antisymm (le_of_not_gt (one y x hy hx eq.symm)) (le_of_not_gt (one x y hx hy eq))
  have maps : Set.MapsTo (fun x => (x+j).minFac) (D : Set ℕ) (Ioc 0 (Nat.sqrt (8*N)) : Finset ℕ) := by
    intro x hx
    obtain ⟨hm,_,np⟩ := hD _ hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hm
    apply mem_Ioc.mpr
    refine ⟨Nat.minFac_pos _,Nat.le_sqrt.mpr ?_⟩
    rw [← sq]
    exact (Nat.minFac_sq_le_self (by omega) np).trans (by omega)
  simpa using card_le_card_of_injOn _ maps inj

/-- The total charge for three possible prime-power exceptions is eventually ≤ N. -/
lemma negligible : ∀ᶠ N : ℕ in atTop,
    3 * (Real.log (4*N))^4 * (Nat.sqrt (8*N) : ℝ) ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop (8:ℕ) (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1/288 by norm_num)
  have t : Tendsto (fun N : ℕ => (4:ℝ)*N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [t.eventually h] with N hN
  have nonneg : (0:ℝ) ≤ 4*N := by positivity
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg nonneg] at hN
  have hlog : 72 * (Real.log (4*N))^8 ≤ N := by linarith [le_abs_self (Real.log (4*N) ^ 8)]
  have hs : (Nat.sqrt (8*N) : ℝ) ^ 2 ≤ 8*N := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (8*N)
  have hp := mul_le_mul hlog hs (sq_nonneg _) (Nat.cast_nonneg _)
  by_contra! gt
  nlinarith only [hp, pow_lt_pow_left₀ gt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)]

/-- No asymptotic hypothesis is needed to remove all proper prime powers. -/
lemma mass {N g b : ℕ} (hn : 1 < N) (hg : g ≤ N) (hb : b ≤ N)
    (small : 3 * (Real.log (4*N))^4 * (Nat.sqrt (8*N) : ℝ) ≤ N) :
    let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
    Real.log (4*N) * (∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)) ≤
      Real.log (4*N)^4 * T.card + N := by
  intro T
  let L := Real.log (4*N)
  have n : (1:ℝ) < N := by exact_mod_cast hn
  have l : 0 < L := Real.log_pos (by linarith)
  let U := (Ico N (2*N)).filter fun x =>
    IsPrimePow x ∧ IsPrimePow (x+g) ∧ IsPrimePow (x+b)
  let D := fun j : ℕ => (Ico N (2*N)).filter fun x => IsPrimePow (x+j) ∧ ¬(x+j).Prime
  have cnt (j : ℕ) (h : j ≤ N) : (D j).card ≤ Nat.sqrt (8*N) :=
    power_count h (D j) (fun _ h => mem_filter.mp h)
  have incl : U ⊆ T ∪ D 0 ∪ D g ∪ D b := by
    intro x hx
    obtain ⟨hi,p,q,r⟩ := mem_filter.mp hx
    by_cases a : x.Prime
    · by_cases e : (x+g).Prime
      · by_cases f : (x+b).Prime
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,a,e,f⟩)))
        · exact mem_union_right _ (mem_filter.mpr ⟨hi,r,f⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,q,e⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,p,a⟩)))
  have size : (U.card:ℝ) ≤ T.card + 3*(Nat.sqrt (8*N):ℝ) := by
    have := card_le_card incl
    have := card_union_le (T ∪ D 0 ∪ D g) (D b)
    have := card_union_le (T ∪ D 0) (D g)
    have := card_union_le T (D 0)
    have := cnt 0 (by omega)
    have := cnt g hg
    have := cnt b hb
    exact_mod_cast (show U.card ≤ T.card + 3*Nat.sqrt (8*N) by omega)
  have top (x : ℕ) (lo : N ≤ x) (hi : x ≤ 4*N) : Λ x ≤ L :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < x))
      (by exact_mod_cast hi))
  have bound : (∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)) ≤ (U.card:ℝ) * L^3 := by
    calc
      _ = ∑ x ∈ U, Λ x * Λ (x+g) * Λ (x+b) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro x h nh
        by_contra ne
        simp only [mul_eq_zero, not_or, ← ne_eq, vonMangoldt_ne_zero_iff] at ne
        exact nh (mem_filter.mpr ⟨h,ne.1.1,ne.1.2,ne.2⟩)
      _ ≤ ∑ _x ∈ U, L^3 := by
        apply sum_le_sum
        intro x h
        obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp h).1
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul (top x lo (by omega)) (top (x+g) (by omega) (by omega))
          vonMangoldt_nonneg l.le) (top (x+b) (by omega) (by omega)) vonMangoldt_nonneg
          (mul_self_nonneg L)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  change L * _ ≤ L^4*T.card + N
  change 3*L^4*(Nat.sqrt (8*N):ℝ) ≤ N at small
  linarith only [small,mul_le_mul_of_nonneg_left bound l.le,
    mul_le_mul_of_nonneg_left size (show 0 ≤ L^4 by positivity)]

/-- Conversely every actual prime triple contributes at least log(N)^3.
This direction does not require the upper sieve. -/
lemma reverse_mass (g b N : ℕ) (hn : 4 ≤ N) :
    let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
    Real.log (4*N)^4*T.card ≤
      8 * (Real.log (4*N) * ∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)) := by
  intro T
  have n : (4:ℝ) ≤ N := by exact_mod_cast hn
  let L := Real.log (4*N)
  have l : 0 ≤ L := Real.log_nonneg (by linarith)
  have low (y : ℕ) (hy : N ≤ y) (p : y.Prime) : L ≤ 2*Λ y := by
    have k : (4:ℝ)*N ≤ (y:ℝ)^2 := by
      rw [sq]
      have h : (N:ℝ) ≤ y := by exact_mod_cast hy
      exact mul_le_mul (n.trans h) h (by positivity) (by positivity)
    have v := Real.log_le_log (by linarith) k
    rwa [Real.log_pow,Nat.cast_ofNat,← vonMangoldt_apply_prime p] at v
  have a : (T.card:ℝ)*L^3 ≤ 8*(∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)) := by
    calc
      _ = ∑ _x ∈ T, L^3 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, 8 * (Λ x * Λ (x+g) * Λ (x+b)) := by
        apply sum_le_sum
        intro x h
        obtain ⟨i,p,q,r⟩ := mem_filter.mp h
        have z := (mem_Ico.mp i).1
        have u := low _ z p
        have v := low (x+g) (by omega) q
        have w := low (x+b) (by omega) r
        rw [pow_succ,sq]
        refine (mul_le_mul (mul_le_mul u v l (l.trans u)) w l (mul_nonneg (l.trans u) (l.trans v))).trans ?_
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg
  change L^4*T.card ≤ 8*(L*_)
  linarith only [mul_le_mul_of_nonneg_left a l]

/-- The lower input is precisely unboundedness of the normalized unweighted
prime-triple count, even if no information on the fourth shifts is available. -/
lemma triple_iff (g b : ℕ) :
    (∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      K*N < Real.log (4*N) * ∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)) ↔
    (∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
      K*N < Real.log (4*N)^4*T.card) := by
  constructor
  · intro h K Y
    obtain ⟨M,hM⟩ := eventually_atTop.mp negligible
    obtain ⟨N,hn,hg⟩ := h (K+1) (Y+M+g+b+4)
    have t := mass (by omega : 1 < N) (by omega : g ≤ N) (by omega : b ≤ N) (hM N (by omega))
    refine ⟨N,by omega,?_⟩
    dsimp only at t ⊢
    linarith only [hg,t]
  · intro h K Y
    obtain ⟨N,hn,hg⟩ := h (8*K) (Y+4)
    have t := reverse_mass g b N (by omega)
    refine ⟨N,by omega,?_⟩
    dsimp only at t hg
    linarith only [hg,t]

/-- The retained quadruples also pass every local test, so the standard
admissible-tuple version of the Selberg upper sieve suffices for H2.
Compare T. Tao, 254A Notes 4 (2015), Exercise 34. -/
lemma fourth_admissible (m j p : ℕ) (hp : p.Prime) :
    let g : ℕ := if m%3=1 then 6 else 2
    let b := g+m*g
    2 ∣ j → (g = 6 ∨ j%3 ≠ 1) →
    ∃ r : ℕ, ¬p ∣ r ∧ ¬p ∣ r+g ∧ ¬p ∣ r+b ∧ ¬p ∣ r+j := by
  intro g b even allow
  have low := hp.two_le
  by_cases small : p ≤ 3
  · interval_cases p
    · refine ⟨1,?_⟩
      unfold b g
      split <;> omega
    · unfold b g at *
      split_ifs at allow ⊢
      · by_cases j2 : j%3=2
        · exact ⟨2,by omega⟩
        · exact ⟨1,by omega⟩
      · refine ⟨2,?_⟩
        have t : j%3 = 0 ∨ j%3 = 2 := by omega
        rcases t with t|t <;> omega
  have five : 5 ≤ p := by
    by_contra! he
    have : p = 4 := by omega
    subst p
    exact (by decide : ¬Nat.Prime 4) hp
  let D := fun a => (Icc 1 4).filter fun r : ℕ => p ∣ r+a
  have bound (a : ℕ) : (D a).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hi,h⟩ := mem_filter.mp hu
    obtain ⟨ki,k⟩ := mem_filter.mp hv
    have u4 := (mem_Icc.mp hi).2
    have v4 := (mem_Icc.mp ki).2
    have h1 := Nat.dvd_sub h k
    have h2 := Nat.dvd_sub k h
    rw [Nat.add_sub_add_right] at h1 h2
    rcases lt_trichotomy u v with t|t|t
    · have := Nat.le_of_dvd (by omega) h2
      omega
    · exact t
    · have := Nat.le_of_dvd (by omega) h1
      omega
  have size : (D g ∪ D b ∪ D j).card < (Icc 1 4 : Finset ℕ).card := by
    have := card_union_le (D g ∪ D b) (D j)
    have := card_union_le (D g) (D b)
    have := bound g
    have := bound b
    have := bound j
    rw [Nat.card_Icc]
    omega
  obtain ⟨x,hx,h⟩ := exists_mem_notMem_of_card_lt_card size
  have t := mem_Icc.mp hx
  have nx : ¬p ∣ x := fun d => by have := Nat.le_of_dvd t.1 d; omega
  simp only [D,mem_union,mem_filter,hx,true_and,not_or] at h
  exact ⟨x,nx,h.1.1,h.1.2,h.2⟩

/-- Only these offsets can interrupt a triple starting above 3. -/
lemma allowed {x g j : ℕ} (hx : 3 < x) (hg : g = 2 ∨ g = 6)
    (p : x.Prime) (q : (x+g).Prime) (r : (x+j).Prime) :
    2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1) := by
  have u := avoid_small p Nat.prime_two (by omega)
  have v := avoid_small r Nat.prime_two (by omega)
  refine ⟨by omega,?_⟩
  have f := avoid_small p Nat.prime_three hx
  have h := avoid_small q Nat.prime_three (by omega)
  have i := avoid_small r Nat.prime_three (by omega)
  rcases hg with h2|h6
  · right
    intro e
    have t : x%3=2 := by omega
    apply i
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, t, e]
  · exact Or.inl h6

lemma cleanup (N g b : ℕ) (hn : 3 < N) (hg : g = 2 ∨ g = 6)
    (C : ℝ) :
    let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
    let J := (Ioo 0 b).filter fun j => j ≠ g ∧ 2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1)
    let S := T.filter fun x => ∀ j ∈ Ioo 0 b, j ≠ g → ¬(x+j).Prime
    let L := Real.log (4*N)
    (∀ j ∈ J, L^4 * (T.filter fun x => (x+j).Prime).card ≤ C*N) →
      L^4 * T.card ≤ L^4 * S.card + (J.card:ℝ) * (C*N) := by
  intro T J S L upper
  let Q := fun j => T.filter fun x => (x+j).Prime
  have sub : T ⊆ S ∪ J.biUnion Q := by
    intro x t
    by_cases h : x ∈ S
    · exact mem_union_left _ h
    apply mem_union_right
    obtain ⟨hi,p,q,_⟩ := mem_filter.mp t
    have ex : ¬(∀ j ∈ Ioo 0 b, j ≠ g → ¬(x+j).Prime) :=
      fun e => h (mem_filter.mpr ⟨t,e⟩)
    push Not at ex
    obtain ⟨j,jb,ne,r⟩ := ex
    have a := allowed (hn.trans_le (mem_Ico.mp hi).1) hg p q r
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jb,ne,a⟩,mem_filter.mpr ⟨t,r⟩⟩
  have card : T.card ≤ S.card + ∑ j ∈ J, (Q j).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have card' : (T.card:ℝ) ≤ S.card + ∑ j ∈ J, ((Q j).card:ℝ) := by exact_mod_cast card
  apply (mul_le_mul_of_nonneg_left card' (show 0 ≤ L^4 by positivity)).trans
  rw [mul_add, mul_sum]
  have h := sum_le_sum upper
  rw [sum_const,nsmul_eq_mul] at h
  exact add_le_add le_rfl h

/-- The fourth logarithm is the scale at which four-prime errors are bounded.
Unboundedness at that scale transfers to *consecutive* triples. -/
lemma transfer (g b : ℕ) (hg : g = 2 ∨ g = 6)
    (lower : ∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      K*N < Real.log (4*N) * ∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b))
    (upper : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
      ∀ j ∈ (Ioo 0 b).filter (fun j => j ≠ g ∧ 2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1)),
        Real.log (4*N)^4 * (T.filter fun x => (x+j).Prime).card ≤ C*N) :
    ∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
      let S := T.filter fun x => ∀ j ∈ Ioo 0 b, j ≠ g → ¬(x+j).Prime
      K*N < Real.log (4*N)^4 * S.card := by
  intro K Y
  obtain ⟨C,up⟩ := upper
  obtain ⟨M,hM⟩ := eventually_atTop.mp (up.and negligible)
  let J := (Ioo 0 b).filter fun j => j ≠ g ∧ 2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1)
  obtain ⟨N,hN,low⟩ := lower (K+J.card*C+1) (Y+M+g+b+3)
  obtain ⟨bound,small⟩ := hM N (by omega)
  have first := mass (by omega : 1 < N) (by omega : g ≤ N) (by omega : b ≤ N) small
  have second := cleanup N g b (by omega) hg C bound
  refine ⟨N,by omega,?_⟩
  unfold J at low
  dsimp only at first second ⊢
  linarith only [first,second,low]

lemma infinitely (m g : ℕ) (hm : 1 ≤ m) (hg : g = 2 ∨ g = 6)
    (lower : ∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
      K*N < Real.log (4*N) * ∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+(g+m*g)))
    (upper :
      let b := g+m*g
      let J := (Ioo 0 b).filter fun j => j ≠ g ∧ 2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1)
      ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
        let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
        ∀ j ∈ J, Real.log (4*N)^4 * (T.filter fun x => (x+j).Prime).card ≤ C*N) :
    {n : ℕ | 1 ≤ n ∧ d n = g ∧ d (n+1) = m*g}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro y
  let b := g+m*g
  obtain ⟨N,hN,h⟩ := transfer g b hg lower upper 0 (Nat.nth Nat.Prime y)
  let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
  let S := T.filter fun x => ∀ j ∈ Ioo 0 b, j ≠ g → ¬(x+j).Prime
  change 0*(N:ℝ) < Real.log (4*N)^4 * S.card at h
  have pos : 0 < S.card := by
    by_contra! le
    simp [show S.card = 0 by omega] at h
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨ht,clear⟩ := mem_filter.mp hx
  obtain ⟨hi,p,q,r⟩ := mem_filter.mp ht
  have hy : y < Nat.count Nat.Prime x := by
    rw [← (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).lt_iff_lt,
      Nat.nth_count p]
    exact hN.trans_le (mem_Ico.mp hi).1
  refine ⟨Nat.count Nat.Prime x+1, ⟨by omega,?_⟩,by omega⟩
  exact read_gaps (by omega : 0 < g) hm p q r (fun j l u => clear j (mem_Ioo.mpr ⟨l,u⟩))

/-- A weak lower bound on a three-shift von Mangoldt correlation.
No prime gaps, restrictions on the intervening integers or positive
asymptotic constant occur in this input. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m →
  let g : ℕ := if m%3=1 then 6 else 2
  let b := g+m*g
  ∀ K : ℝ, ∀ Y : ℕ, ∃ N : ℕ, Y < N ∧
    K*N < Real.log (4*N) * ∑ x ∈ Ico N (2*N), Λ x * Λ (x+g) * Λ (x+b)

/-- Fixed four-shift upper sieve bounds, only at possible intervening offsets.
For each m there are finitely many offsets, so C may absorb all their constants. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m →
  let g : ℕ := if m%3=1 then 6 else 2
  let b := g+m*g
  let J := (Ioo 0 b).filter fun j => j ≠ g ∧ 2 ∣ j ∧ (g = 6 ∨ j%3 ≠ 1)
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    let T := (Ico N (2*N)).filter fun x => x.Prime ∧ (x+g).Prime ∧ (x+b).Prime
    ∀ j ∈ J, Real.log (4*N)^4 * (T.filter fun x => (x+j).Prime).card ≤ C*N

/-- For m=2, the triple 0,2,6 cannot be interrupted. -/
lemma two (h : H1) :
    {n : ℕ | 1 ≤ n ∧ d n = 2 ∧ d (n+1) = 4}.Infinite := by
  apply infinitely 2 2 (by decide) (Or.inl rfl) (h 2 (by decide))
  refine ⟨0,Eventually.of_forall fun N => ?_⟩
  intro T j hj
  have : j ∈ (Ioo 0 6).filter (fun j : ℕ => j ≠ 2 ∧ 2 ∣ j ∧ (2 = 6 ∨ j%3 ≠ 1)) := hj
  simp only [mem_filter, mem_Ioo] at this
  omega

theorem main : H1 → H2 → OMA.R_oeis_a083552_R1.H2 := by
  intro h k m hm
  let g : ℕ := if m%3=1 then 6 else 2
  have a := infinitely m g (by omega) (by unfold g; split <;> omega) (h m hm) (k m hm)
  apply a.mono
  intro n hn
  obtain ⟨pos,l,r⟩ := hn
  exact ⟨pos,by rw [l,r]⟩
end OMA.R_oeis_a083552_R1_H2_R1

