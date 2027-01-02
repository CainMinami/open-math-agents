import OMAReductions.R_oeis_a284189_R1_H4_R1
import Mathlib

/-!
To bound the entry of a cell which has no earlier p-multiple on its lines,
try products p*q, with q a prime larger than m. Only linearly many q can
be excluded. There are linearly many earlier p-multiples, and each entry
on the four lines has at most four prime factors larger than m, since
an unused prime bounds every earlier entry by m^4. Chebyshev's lower
bound supplies enough primes up to the square of a fixed fraction of m.
-/

namespace CofactorBound

open OMA.S_oeis_a284189 OMA.R_oeis_a284189_R1_H4_R1 Filter
open Finset hiding val

lemma pos_inj : Function.Injective pos := by
  intro i j e
  have hi := (coordinates i).2.2
  rw [e] at hi
  have hj := (coordinates j).2.2
  omega

lemma prior_bound {m t i : ℕ} (h : (pos t).1 + (pos t).2 ≤ 2*m) (hi : i < t) :
    (pos i).1 ≤ 2*m ∧ (pos i).2 ≤ 2*m := by
  have hle : (pos i).1 + (pos i).2 ≤ 2*m := (mono_weight hi.le).trans h
  omega

lemma used_count {m t p : ℕ} (h : (pos t).1 + (pos t).2 ≤ 2*m) (hp : p.Prime) :
    #((range t).filter fun i => p ∣ val i) ≤ 2*m+1 := by
  rw [← card_range (2*m+1)]
  apply card_le_card_of_injOn (fun i => (pos i).1)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (prior_bound h (mem_range.mp (mem_filter.mp hi).1)).1)
  · intro i hi j hj e
    exact nonattacking hp (mem_filter.mp hi).2 (mem_filter.mp hj).2 (Or.inl e)


def near (t : ℕ) := (range t).filter fun i =>
  (pos i).1 = (pos t).1 ∨ (pos i).2 = (pos t).2 ∨
  (pos i).1 + (pos t).2 = (pos t).1 + (pos i).2 ∨
  (pos i).1 + (pos i).2 = (pos t).1 + (pos t).2

lemma line_count {m t : ℕ} (h : (pos t).1 + (pos t).2 ≤ 2*m) :
    #(near t) ≤ 4*(2*m+1) := by
  have one (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
      (bd : ∀ i < t, f i ≤ 2*m)
      (inj : ∀ i j, P i → P j → f i = f j → pos i = pos j) :
      #((range t).filter P) ≤ 2*m+1 := by
    rw [← card_range (2*m+1)]
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (bd i (mem_range.mp (mem_filter.mp hi).1)))
    · intro i hi j hj eq
      exact pos_inj (inj i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq)
  have fx := fun i (hi : i < t) => (prior_bound h hi).1
  have fy := fun i (hi : i < t) => (prior_bound h hi).2
  have A := one (fun i => (pos i).1 = (pos t).1) (fun i => (pos i).2) fy
    (by intro i j a b e; exact Prod.ext (a.trans b.symm) e)
  have B := one (fun i => (pos i).2 = (pos t).2) (fun i => (pos i).1) fx
    (by intro i j a b e; exact Prod.ext e (a.trans b.symm))
  have C := one (fun i => (pos i).1 + (pos t).2 = (pos t).1 + (pos i).2)
    (fun i => (pos i).1) fx (by intro i j a b e; exact Prod.ext e (by omega))
  have D := one (fun i => (pos i).1 + (pos i).2 = (pos t).1 + (pos t).2)
    (fun i => (pos i).1) fx (by intro i j a b e; exact Prod.ext e (by omega))
  unfold near
  simp only [filter_or]
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add A (card_union_le _ _)).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add B (card_union_le _ _)) _).trans ?_
  omega

open Real in
lemma many (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n < (n^2).primeCounting := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (gt_mem_nhds (show 0 < log 2 / (2*(C:ℝ)+3) by positivity))] with n hn hs
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  change log (n:ℝ) / n < log 2 / (2*(C:ℝ)+3) at hs
  have he := (div_lt_div_iff₀ hp (by positivity)).mp hs
  have hpow : (n : ℝ)^2 + 1 ≤ (n : ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (n : ℝ))]
  have hu := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hu
  have hl := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith)
    (log_nonneg (show (1:ℝ) ≤ n by linarith))
  have bound := Chebyshev.pi_ge (n^2)
  rw [Nat.cast_pow] at bound
  have hh : (C:ℝ) * n < (↑((n^2).primeCounting) : ℝ) := by
    apply lt_of_lt_of_le _ bound
    rw [lt_div_iff₀ (log_pos (by nlinarith : (1:ℝ) < (n:ℝ)^2)), Real.log_pow]
    push_cast at hu ⊢
    linarith only [mul_lt_mul_of_pos_right he hp, hu, hl]
  exact_mod_cast hh


lemma small_entries {m t : ℕ} (h : (pos t).1 + (pos t).2 ≤ 2*m)
    (hπ : 4*m^2 < (m^4).primeCounting) : ∀ i < t, val i < m^4 := by
  have count : #((range t).image val) < #((m^4).primesLE) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    apply lt_of_le_of_lt card_image_le
    rw [card_range]
    have ht := before h
    nlinarith
  obtain ⟨q,hq,unused⟩ := exists_mem_notMem_of_card_lt_card count
  obtain ⟨hb,hp⟩ := Nat.mem_primesLE.mp hq
  have hnew : ∀ i < t, val i ≠ q := by
    intro i hi eq
    exact unused (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
  exact fun i hi => lt_of_lt_of_le (absent hp hnew i hi) hb

noncomputable def large (m i : ℕ) := (val i).primeFactors.filter (m < ·)

lemma large_card {m i : ℕ} (hm : 1 ≤ m) (h : val i < m^4) : #(large m i) ≤ 4 := by
  have div : (∏ q ∈ large m i, q) ∣ val i :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd _)
  have bd : m ^ #(large m i) ≤ ∏ q ∈ large m i, q := by
    rw [← prod_const]
    exact prod_le_prod' (fun q hq => (mem_filter.mp hq).2.le)
  by_contra! big
  exact h.not_ge ((Nat.pow_le_pow_right hm big.le).trans
    (bd.trans (Nat.le_of_dvd (spec i).1 div)))

lemma available {p m n t : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h : (pos t).1 + (pos t).2 ≤ 2*m)
    (hπ : 4*m^2 < (m^4).primeCounting)
    (hq : 64*m < (n^2).primeCounting)
    (free : ∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i) :
    val t ≤ p * n^2 := by
  let A := ((range t).filter fun i => p ∣ val i).image (fun i => val i / p)
  let B := (near t).biUnion (large m)
  have hA : A.card ≤ 2*m+1 := card_image_le.trans (used_count h hp)
  have hB : B.card ≤ (4*(2*m+1))*4 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ near t, 4 := by
        apply sum_le_sum
        intro i hi
        exact large_card hm (small_entries h hπ i (mem_range.mp (mem_filter.mp hi).1))
      _ = (near t).card * 4 := by simp
      _ ≤ _ := Nat.mul_le_mul_right 4 (line_count h)
  have hcard : #((range (m+1) ∪ A) ∪ B) < #(Nat.primesLE (n^2)) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    apply lt_of_le_of_lt (card_union_le _ _)
    have hh := card_union_le (range (m+1)) A
    rw [card_range] at hh
    omega
  obtain ⟨q,hmem,hno⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hqn,hprime⟩ := Nat.mem_primesLE.mp hmem
  simp only [mem_union,not_or,mem_range,not_lt] at hno
  apply le_trans _ (Nat.mul_le_mul_left p hqn)
  rw [greedy]
  apply Nat.sInf_le
  refine ⟨Nat.mul_pos hp.pos hprime.pos, ?_⟩
  intro i hi
  constructor
  · intro he
    apply hno.1.2
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, by rw [he]; exact dvd_mul_right _ _⟩,?_⟩
    rw [he,Nat.mul_div_cancel_left _ hp.pos]
  · intro hl
    apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr (free i hi hl))
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    apply hno.2
    apply mem_biUnion.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩,?_⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hd,(spec i).1.ne'⟩,hno.1.1⟩

end CofactorBound

open CofactorBound OMA.S_oeis_a284189

theorem OMA.solution : OMA.R_oeis_a284189_R1_H4_R1.H1 := by
  intro p hp
  let D := 256 * (p+1)
  have hD : 1 ≤ D := by unfold D; omega
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (many 4)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (many (128*D))
  refine ⟨max N (max 1 K * D), ?_⟩
  intro m hm t ht hf
  let n := m / D
  have hn : max 1 K ≤ n := (Nat.le_div_iff_mul_le hD).mpr ((le_max_right _ _).trans hm)
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hm1 : 1 ≤ m := hn1.trans (Nat.div_le_self _ _)
  have hπ : 4*m^2 < (m^4).primeCounting := by
    have hx : N ≤ m^2 := ((le_max_left _ _).trans hm).trans (by nlinarith)
    simpa only [← pow_mul] using hN (m^2) hx
  have hcut : D*n ≤ m := Nat.mul_div_le m D
  have hq : 64*m < (n^2).primeCounting := by
    have hh : m < D*(n+1) := by
      have h₁ := Nat.mod_add_div m D
      have h₂ := Nat.mod_lt m hD
      rw [mul_add,mul_one]
      dsimp [n]
      omega
    have h₃ := Nat.mul_le_mul_left D (show n+1 ≤ 2*n by omega)
    apply lt_of_le_of_lt _ (hK n ((le_max_right _ _).trans hn))
    nlinarith
  have hl : (p+1)*n ≤ m/256 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    dsimp [D] at hcut
    convert hcut using 1
    ring
  refine lt_of_le_of_lt (available hp hm1 ht hπ hq hf) ?_
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hl 2)
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
