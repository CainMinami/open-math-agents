import OMAReductions.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R2

-- Step the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028.R2.H2: hypothesis H2 of reduction the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028.R2
-- Credit: @PythonProgrammer77

open OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
open Finset

namespace H2Proof

abbrev FSet (p q n : ℕ) : Finset ℕ := (n.primeFactors.erase p).erase q

def ReachZero (p q : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ (z : Fin n → ℚ) (S : Finset (Fin n)),
    Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) z ∧
    (S.card = p ∨ S.card = q) ∧ ∑ i ∈ S, z i = 0

def imove {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℤ) (μ : ℤ) (i : Fin n) : ℤ :=
  if i ∈ S then μ else v i

def energy {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (v i).natAbs ^ 2

def valSet {n : ℕ} (v : Fin n → ℤ) (a : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = a

def valCount {n : ℕ} (v : Fin n → ℤ) (a : ℤ) : ℕ :=
  (valSet v a).card

def Inv (p q n : ℕ) (v : Fin n → ℤ) : Prop :=
  (∑ i, v i = 0) ∧
  (∀ r ∈ FSet p q n, ∃ i j : Fin n, (v i : ZMod r) ≠ v j) ∧
  (∃ a b : ℤ, a ≠ b ∧ p ≤ valCount v a ∧ p ≤ valCount v b)

def Descends (p q n : ℕ) (v : Fin n → ℤ) : Prop :=
  ReachZero p q v ∨
  ∃ w : Fin n → ℤ,
    Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) (fun i => (w i : ℚ)) ∧
    Inv p q n w ∧ energy w < energy v

lemma reachZero_of_zero_sum {p q n : ℕ} {v : Fin n → ℤ} {S : Finset (Fin n)}
    (hcard : S.card = p ∨ S.card = q) (hsum : ∑ i ∈ S, v i = 0) :
    ReachZero p q v := by
  refine ⟨fun i => (v i : ℚ), S, Relation.ReflTransGen.refl, hcard, ?_⟩
  rw [← Int.cast_sum, hsum, Int.cast_zero]

lemma reachZero_of_path {p q n : ℕ} {v w : Fin n → ℤ}
    (hpath : Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) (fun i => (w i : ℚ)))
    (hw : ReachZero p q w) : ReachZero p q v := by
  obtain ⟨z, S, hz, hcard, hsum⟩ := hw
  exact ⟨z, S, hpath.trans hz, hcard, hsum⟩

lemma step_scale {p q n : ℕ} (c : ℚ) {x y : Fin n → ℚ}
    (h : Step p q x y) : Step p q (fun i => c * x i) (fun i => c * y i) := by
  obtain ⟨S, hS, he⟩ := h
  refine ⟨S, hS, fun i => ?_⟩
  dsimp only
  rw [he i]
  split_ifs
  · rw [← Finset.mul_sum, mul_div_assoc]
  · rfl

lemma path_scale {p q n : ℕ} (c : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p q) x y) :
    Relation.ReflTransGen (Step p q) (fun i => c * x i) (fun i => c * y i) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (step_scale c hxy)

lemma reachZero_of_scale {p q n : ℕ} {v w : Fin n → ℤ} (c : ℤ)
    (hvw : ∀ i, v i = c * w i) (hw : ReachZero p q w) : ReachZero p q v := by
  obtain ⟨z, S, hpath, hcard, hsum⟩ := hw
  refine ⟨fun i => (c : ℚ) * z i, S, ?_, hcard, ?_⟩
  · have heq : (fun i => (v i : ℚ)) = (fun i => (c : ℚ) * (w i : ℚ)) := by
      ext i
      rw [hvw i, Int.cast_mul]
    rw [heq]
    exact path_scale (c : ℚ) hpath
  · rw [← Finset.mul_sum, hsum, mul_zero]

lemma reachZero_neg {p q n : ℕ} {v : Fin n → ℤ}
    (h : ReachZero p q (fun i => -v i)) : ReachZero p q v :=
  reachZero_of_scale (-1) (fun i => by ring) h

lemma valCount_neg {n : ℕ} (v : Fin n → ℤ) (a : ℤ) :
    valCount (fun i => -v i) (-a) = valCount v a := by
  unfold valCount valSet
  congr 1
  ext i
  simp

lemma inv_neg {p q n : ℕ} {v : Fin n → ℤ} (h : Inv p q n v) :
    Inv p q n (fun i => -v i) := by
  obtain ⟨hsum, hsep, a, b, hab, ha, hb⟩ := h
  refine ⟨by simp [hsum], ?_, -a, -b, by omega, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, j, hij⟩ := hsep r hr
    refine ⟨i, j, ?_⟩
    intro heq
    apply hij
    have : ((-v i : ℤ) : ZMod r) = ((-v j : ℤ) : ZMod r) := heq
    push_cast at this
    exact neg_inj.mp this
  · rw [valCount_neg]; exact ha
  · rw [valCount_neg]; exact hb

lemma energy_neg {n : ℕ} (v : Fin n → ℤ) :
    energy (fun i => -v i) = energy v := by
  unfold energy
  refine sum_congr rfl fun i _ => ?_
  simp

lemma descends_neg {p q n : ℕ} {v : Fin n → ℤ}
    (h : Descends p q n (fun i => -v i)) : Descends p q n v := by
  rcases h with hz | ⟨w, hpath, hinv, hen⟩
  · exact Or.inl (reachZero_neg hz)
  · right
    refine ⟨fun i => -w i, ?_, inv_neg hinv, ?_⟩
    · have h1 := path_scale (-1 : ℚ) hpath
      convert h1 using 1 <;> (ext i; push_cast; ring)
    · rw [energy_neg, ← energy_neg v]
      exact hen

lemma imove_step {p q n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hcard : S.card = p ∨ S.card = q) (hpos : 0 < S.card)
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ) :
    Step p q (fun i => (v i : ℚ)) (fun i => (imove S v μ i : ℚ)) := by
  refine ⟨S, hcard, fun i => ?_⟩
  dsimp only [imove]
  split_ifs with hi
  · have hq : ∑ j ∈ S, (v j : ℚ) = (S.card : ℚ) * (μ : ℚ) := by
      rw [← Int.cast_sum, hsum]
      push_cast
      ring
    have hne : (S.card : ℚ) ≠ 0 := by positivity
    rw [hq, mul_div_cancel_left₀ _ hne]
  · rfl

lemma imove_sum {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ) :
    ∑ i, imove S v μ i = ∑ i, v i := by
  rw [← S.sum_add_sum_compl (imove S v μ), ← S.sum_add_sum_compl v]
  have h1 : ∑ i ∈ S, imove S v μ i = (S.card : ℤ) * μ := by
    rw [sum_eq_card_nsmul (b := μ) (fun i hi => by simp [imove, hi]), nsmul_eq_mul]
  have h2 : ∑ i ∈ Sᶜ, imove S v μ i = ∑ i ∈ Sᶜ, v i := by
    refine sum_congr rfl fun i hi => ?_
    simp [imove, mem_compl.mp hi]
  rw [h1, h2, hsum]

lemma energy_cast {n : ℕ} (v : Fin n → ℤ) :
    (energy v : ℤ) = ∑ i : Fin n, (v i) ^ 2 := by
  unfold energy
  push_cast
  refine sum_congr rfl fun i _ => ?_
  exact sq_abs (v i)

lemma imove_energy_diff {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ) :
    (energy v : ℤ) - (energy (imove S v μ) : ℤ) = ∑ i ∈ S, (v i - μ) ^ 2 := by
  rw [energy_cast, energy_cast]
  rw [← S.sum_add_sum_compl (fun i => (v i) ^ 2),
      ← S.sum_add_sum_compl (fun i => (imove S v μ i) ^ 2)]
  have h1 : ∑ i ∈ S, (imove S v μ i) ^ 2 = (S.card : ℤ) * μ ^ 2 := by
    rw [sum_eq_card_nsmul (b := μ ^ 2) (fun i hi => by simp [imove, hi]), nsmul_eq_mul]
  have h2 : ∑ i ∈ Sᶜ, (imove S v μ i) ^ 2 = ∑ i ∈ Sᶜ, (v i) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [imove, mem_compl.mp hi]
  have h3 : ∑ i ∈ S, (v i - μ) ^ 2 =
      (∑ i ∈ S, (v i) ^ 2) - 2 * μ * (∑ i ∈ S, v i) + (S.card : ℤ) * μ ^ 2 := by
    have hexp : ∀ i ∈ S, (v i - μ) ^ 2 = (v i) ^ 2 - 2 * μ * v i + μ ^ 2 := fun i _ => by ring
    rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
        sum_const, nsmul_eq_mul]
  rw [h1, h2, h3, hsum]
  ring

lemma imove_energy_le {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ) :
    energy (imove S v μ) ≤ energy v := by
  have hdiff := imove_energy_diff hsum
  have hnn : 0 ≤ ∑ i ∈ S, (v i - μ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  omega

lemma imove_energy_lt {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ)
    (hne : ∃ i ∈ S, v i ≠ μ) :
    energy (imove S v μ) < energy v := by
  have hdiff := imove_energy_diff hsum
  obtain ⟨i₀, hi₀, hvi₀⟩ := hne
  have hpos : 0 < ∑ i ∈ S, (v i - μ) ^ 2 := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    exact ⟨i₀, hi₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hvi₀)⟩
  omega

lemma imove_energy_lt_of_ne {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ}
    (hsum : ∑ i ∈ S, v i = (S.card : ℤ) * μ)
    (hne : ∃ i ∈ S, ∃ j ∈ S, v i ≠ v j) :
    energy (imove S v μ) < energy v := by
  obtain ⟨i, hi, j, hj, hij⟩ := hne
  apply imove_energy_lt hsum
  by_cases h : v i = μ
  · exact ⟨j, hj, fun hj' => hij (h.trans hj'.symm)⟩
  · exact ⟨i, hi, h⟩

lemma valCount_imove_ge_self {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ : ℤ} :
    S.card ≤ valCount (imove S v μ) μ := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by simp [imove, hi]⟩

lemma valCount_imove_ge_sdiff {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℤ} {μ a : ℤ} :
    (valSet v a \ S).card ≤ valCount (imove S v μ) a := by
  apply card_le_card
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨mem_univ _, by simp [imove, hi2, (mem_filter.mp hi1).2]⟩

lemma card_not_congr_ge_two {n r : ℕ} {v : Fin n → ℤ}
    (hsum : ∑ i, v i = 0) (hrn : r ∣ n)
    (hsep : ∃ i j : Fin n, (v i : ZMod r) ≠ v j) (a : ℤ) :
    2 ≤ (Finset.univ.filter fun i => (v i : ZMod r) ≠ a).card := by
  let B := Finset.univ.filter fun i => (v i : ZMod r) ≠ a
  change 2 ≤ B.card
  by_contra hlt
  have hle : B.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · obtain ⟨i, j, hij⟩ := hsep
    have hB : B = ∅ := card_eq_zero.mp h0
    have hi : (v i : ZMod r) = a := by
      by_contra hne
      have : i ∈ B := mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [hB] at this
      exact notMem_empty _ this
    have hj : (v j : ZMod r) = a := by
      by_contra hne
      have : j ∈ B := mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [hB] at this
      exact notMem_empty _ this
    exact hij (hi.trans hj.symm)
  · obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have huB : u ∈ B := by rw [hu]; exact mem_singleton_self u
    have hune : (v u : ZMod r) ≠ a := (mem_filter.mp huB).2
    have hother : ∀ i ∈ Finset.univ.erase u, (v i : ZMod r) = a := by
      intro i hi
      have hiu : i ≠ u := (mem_erase.mp hi).1
      by_contra hne
      have : i ∈ B := mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [hu, mem_singleton] at this
      exact hiu this
    have hmod : ∑ i : Fin n, (v i : ZMod r) = 0 := by
      rw [← Int.cast_sum, hsum, Int.cast_zero]
    rw [← add_sum_erase _ _ (mem_univ u), sum_eq_card_nsmul hother,
        card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul] at hmod
    have hn0 : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
    have hn1 : 1 ≤ n := by have := u.isLt; omega
    rw [Nat.cast_sub hn1, hn0, Nat.cast_one] at hmod
    have : (v u : ZMod r) = a := by linear_combination hmod
    exact hune this

lemma mem_FSet_props {p q n r : ℕ} (hr : r ∈ FSet p q n) :
    r.Prime ∧ r ∣ n ∧ r ≠ p ∧ r ≠ q := by
  have h1 := mem_erase.mp hr
  have h2 := mem_erase.mp h1.2
  have h3 := Nat.mem_primeFactors.mp h2.2
  exact ⟨h3.1, h3.2.1, h2.1, h1.1⟩

lemma p_ne_zero_zmod_FSet {p q n r : ℕ} (hp : p.Prime) (hr : r ∈ FSet p q n) :
    (p : ZMod r) ≠ 0 := by
  obtain ⟨hrp, _, hrne, _⟩ := mem_FSet_props hr
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_iff_eq hrp.ne_one]
  exact Ne.symm hrne

lemma dvd_of_gcd_div {n : ℕ} {v : Fin n → ℤ} {g : ℕ}
    (hg : g = Finset.univ.gcd fun i => (v i).natAbs) (i : Fin n) :
    (g : ℤ) ∣ v i := by
  have hd : g ∣ (v i).natAbs := by
    rw [hg]
    exact Finset.gcd_dvd (mem_univ i)
  exact Int.natCast_dvd.mpr hd

lemma gcd_red_step {p q n : ℕ} (hp : 0 < p) {v : Fin n → ℤ}
    (hv : Inv p q n v)
    (hg1 : 1 < Finset.univ.gcd fun i => (v i).natAbs) :
    ∃ w : Fin n → ℤ,
      (∀ i, v i = ((Finset.univ.gcd fun j => (v j).natAbs : ℕ) : ℤ) * w i) ∧
      Inv p q n w ∧ energy w < energy v := by
  set g : ℕ := Finset.univ.gcd fun i => (v i).natAbs
  have hgpos : 0 < g := by omega
  have hg0 : (g : ℤ) ≠ 0 := by positivity
  let w : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hmul : ∀ i, v i = (g : ℤ) * w i := fun i =>
    (Int.mul_ediv_cancel' (dvd_of_gcd_div rfl i)).symm
  obtain ⟨hsum, hsep, a, b, hab, ha, hb⟩ := hv
  obtain ⟨ia, hia⟩ := card_pos.mp (lt_of_lt_of_le hp ha)
  obtain ⟨ib, hib⟩ := card_pos.mp (lt_of_lt_of_le hp hb)
  have hvia : v ia = a := (mem_filter.mp hia).2
  have hvib : v ib = b := (mem_filter.mp hib).2
  have hga : (g : ℤ) ∣ a := hvia ▸ dvd_of_gcd_div rfl ia
  have hgb : (g : ℤ) ∣ b := hvib ▸ dvd_of_gcd_div rfl ib
  have ha_eq : a = (g : ℤ) * (a / g) := (Int.mul_ediv_cancel' hga).symm
  have hb_eq : b = (g : ℤ) * (b / g) := (Int.mul_ediv_cancel' hgb).symm
  refine ⟨w, hmul, ⟨?_, ?_, a / g, b / g, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : (g : ℤ) * ∑ i, w i = 0 := by
      rw [Finset.mul_sum]
      simpa [← hmul] using hsum
    exact (mul_eq_zero.mp h1).resolve_left hg0
  · intro r hr
    obtain ⟨i, j, hij⟩ := hsep r hr
    refine ⟨i, j, ?_⟩
    intro heq
    apply hij
    rw [hmul i, hmul j]
    push_cast
    rw [heq]
  · intro heq
    apply hab
    rw [ha_eq, hb_eq, heq]
  · refine le_trans ha (card_le_card fun i hi => ?_)
    have hvi : v i = a := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [w, hvi]⟩
  · refine le_trans hb (card_le_card fun i hi => ?_)
    have hvi : v i = b := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [w, hvi]⟩
  · have hcast : (energy v : ℤ) = (g : ℤ) ^ 2 * (energy w : ℤ) := by
      rw [energy_cast, energy_cast, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hmul i]
      ring
    have hew : 0 < energy w := by
      by_contra h0
      have hw0 : ∀ i, w i = 0 := by
        intro i
        have hle : (w i).natAbs ^ 2 ≤ energy w :=
          single_le_sum (f := fun j => (w j).natAbs ^ 2) (fun j _ => Nat.zero_le _) (mem_univ i)
        have hsq : (w i).natAbs ^ 2 = 0 := by omega
        exact Int.natAbs_eq_zero.mp (by nlinarith)
      apply hab
      rw [← hvia, ← hvib, hmul ia, hmul ib, hw0 ia, hw0 ib]
    have hg4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by
      have hg2 : (2 : ℤ) ≤ (g : ℤ) := by omega
      nlinarith
    have hew' : (0 : ℤ) < (energy w : ℤ) := by omega
    have hmul_le : (4 : ℤ) * (energy w : ℤ) ≤ (g : ℤ) ^ 2 * (energy w : ℤ) :=
      mul_le_mul_of_nonneg_right hg4 (le_of_lt hew')
    omega

lemma win_zero {p q n : ℕ} {v : Fin n → ℤ} (h : p ≤ valCount v 0) :
    ReachZero p q v := by
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h
  apply reachZero_of_zero_sum (Or.inl hScard)
  apply sum_eq_zero
  intro i hi
  exact (mem_filter.mp (hSsub hi)).2

/- Step 1: Miracle Two-Block Halving Lemma.
   If a ≠ b both have multiplicity ≥ p and p ∣ (b - a), two disjoint integer p-moves on A ∪ B
   strictly decrease energy and preserve Inv. -/
lemma halving_step {p q n : ℕ} (hp : p.Prime) (op : Odd p) {v : Fin n → ℤ}
    (hv : Inv p q n v) {a b : ℤ} (hab : a ≠ b)
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b) (hdvd : (p : ℤ) ∣ b - a) :
    Descends p q n v := by
  right
  obtain ⟨hsum, hsep, _⟩ := hv
  obtain ⟨t, ht⟩ := op
  have ht1 : 1 ≤ t := by have := hp.two_le; omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq ha
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hb
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hiA hiB
    exact hab ((mem_filter.mp (hAsub hiA)).2.symm.trans (mem_filter.mp (hBsub hiB)).2)
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := exists_subset_card_eq (show t ≤ A.card by omega)
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := exists_subset_card_eq (show t + 1 ≤ B.card by omega)
  let A₂ := A \ A₁
  let B₂ := B \ B₁
  have hA₂card : A₂.card = t + 1 := by
    rw [card_sdiff_of_subset hA₁sub, hAcard, hA₁card]; omega
  have hB₂card : B₂.card = t := by
    rw [card_sdiff_of_subset hB₁sub, hBcard, hB₁card]; omega
  let S₁ := A₁ ∪ B₁
  let S₂ := A₂ ∪ B₂
  have hA₁B₁ : Disjoint A₁ B₁ := Disjoint.mono hA₁sub hB₁sub hAB
  have hA₂B₂ : Disjoint A₂ B₂ := Disjoint.mono sdiff_subset sdiff_subset hAB
  have hS₁card : S₁.card = p := by
    rw [card_union_of_disjoint hA₁B₁, hA₁card, hB₁card]; omega
  have hS₂card : S₂.card = p := by
    rw [card_union_of_disjoint hA₂B₂, hA₂card, hB₂card]; omega
  have hS₁S₂ : Disjoint S₁ S₂ := by
    rw [disjoint_union_left]
    constructor
    · rw [disjoint_union_right]
      exact ⟨disjoint_sdiff_self_right, Disjoint.mono hA₁sub sdiff_subset hAB⟩
    · rw [disjoint_union_right]
      exact ⟨(Disjoint.mono sdiff_subset hB₁sub hAB).symm, disjoint_sdiff_self_right⟩
  obtain ⟨k, hk⟩ := hdvd
  let μ₁ : ℤ := a + (t + 1 : ℤ) * k
  let μ₂ : ℤ := a + (t : ℤ) * k
  have hsumS₁ : ∑ i ∈ S₁, v i = (S₁.card : ℤ) * μ₁ := by
    rw [sum_union hA₁B₁,
        sum_eq_card_nsmul (b := a) (fun i hi => (mem_filter.mp (hAsub (hA₁sub hi))).2),
        sum_eq_card_nsmul (b := b) (fun i hi => (mem_filter.mp (hBsub (hB₁sub hi))).2),
        hA₁card, hB₁card, hS₁card, nsmul_eq_mul, nsmul_eq_mul]
    have hb' : b = a + (p : ℤ) * k := by linarith
    rw [hb', ht]
    push_cast
    dsimp [μ₁]
    ring
  let w₁ := imove S₁ v μ₁
  have hsumS₂_v : ∑ i ∈ S₂, v i = (S₂.card : ℤ) * μ₂ := by
    rw [sum_union hA₂B₂,
        sum_eq_card_nsmul (b := a) (fun i hi => (mem_filter.mp (hAsub (sdiff_subset hi))).2),
        sum_eq_card_nsmul (b := b) (fun i hi => (mem_filter.mp (hBsub (sdiff_subset hi))).2),
        hA₂card, hB₂card, hS₂card, nsmul_eq_mul, nsmul_eq_mul]
    have hb' : b = a + (p : ℤ) * k := by linarith
    rw [hb', ht]
    push_cast
    dsimp [μ₂]
    ring
  have hsumS₂ : ∑ i ∈ S₂, w₁ i = (S₂.card : ℤ) * μ₂ := by
    have heq : ∑ i ∈ S₂, w₁ i = ∑ i ∈ S₂, v i :=
      sum_congr rfl fun i hi => by
        simp [w₁, imove, disjoint_left.mp hS₁S₂.symm hi]
    exact heq.trans hsumS₂_v
  let w₂ := imove S₂ w₁ μ₂
  have hstep1 : Step p q (fun i => (v i : ℚ)) (fun i => (w₁ i : ℚ)) :=
    imove_step (Or.inl hS₁card) (by rw [hS₁card]; exact hp.pos) hsumS₁
  have hstep2 : Step p q (fun i => (w₁ i : ℚ)) (fun i => (w₂ i : ℚ)) :=
    imove_step (Or.inl hS₂card) (by rw [hS₂card]; exact hp.pos) hsumS₂
  have hne1 : ∃ i ∈ S₁, ∃ j ∈ S₁, v i ≠ v j := by
    obtain ⟨ia, hia⟩ := card_pos.mp (by rw [hA₁card]; omega : 0 < A₁.card)
    obtain ⟨ib, hib⟩ := card_pos.mp (by rw [hB₁card]; omega : 0 < B₁.card)
    refine ⟨ia, mem_union_left _ hia, ib, mem_union_right _ hib, ?_⟩
    rw [(mem_filter.mp (hAsub (hA₁sub hia))).2, (mem_filter.mp (hBsub (hB₁sub hib))).2]
    exact hab
  have hμne : μ₁ ≠ μ₂ := by
    intro heq
    have hk0 : k = 0 := by dsimp [μ₁, μ₂] at heq; linarith
    have : b - a = 0 := by rw [hk, hk0, mul_zero]
    exact hab (by linarith)
  refine ⟨w₂, (Relation.ReflTransGen.single hstep1).tail hstep2, ⟨?_, ?_, μ₁, μ₂, hμne, ?_, ?_⟩, ?_⟩
  · rw [imove_sum hsumS₂, imove_sum hsumS₁, hsum]
  · intro r hr
    by_cases habr : (a : ZMod r) = (b : ZMod r)
    · obtain ⟨i₀, j₀, hij₀⟩ := hsep r hr
      have hex : ∃ u, (v u : ZMod r) ≠ a := by
        by_contra! hall
        exact hij₀ ((hall i₀).trans (hall j₀).symm)
      obtain ⟨u, hu⟩ := hex
      have huS₁ : u ∉ S₁ := by
        intro hmem
        rcases mem_union.mp hmem with h | h
        · exact hu (by rw [(mem_filter.mp (hAsub (hA₁sub h))).2])
        · exact hu (by rw [(mem_filter.mp (hBsub (hB₁sub h))).2, habr])
      have huS₂ : u ∉ S₂ := by
        intro hmem
        rcases mem_union.mp hmem with h | h
        · exact hu (by rw [(mem_filter.mp (hAsub (sdiff_subset h))).2])
        · exact hu (by rw [(mem_filter.mp (hBsub (sdiff_subset h))).2, habr])
      obtain ⟨i₁, hi₁⟩ := card_pos.mp (by rw [hS₁card]; exact hp.pos : 0 < S₁.card)
      refine ⟨u, i₁, ?_⟩
      have hwu : w₂ u = v u := by simp [w₂, w₁, imove, huS₂, huS₁]
      have hwi₁ : w₂ i₁ = μ₁ := by
        simp [w₂, w₁, imove, disjoint_left.mp hS₁S₂ hi₁, hi₁]
      rw [hwu, hwi₁]
      have hμ₁r : (μ₁ : ZMod r) = a := by
        let : Fact r.Prime := ⟨(mem_FSet_props hr).1⟩
        have hpne := p_ne_zero_zmod_FSet hp hr
        have hkr : (k : ZMod r) = 0 := by
          have h1 : (((p : ℤ) * k : ℤ) : ZMod r) = 0 := by
            rw [← hk, Int.cast_sub, habr, sub_self]
          rw [Int.cast_mul, Int.cast_natCast] at h1
          exact (mul_eq_zero.mp h1).resolve_left hpne
        dsimp [μ₁]
        push_cast
        rw [hkr, mul_zero, add_zero]
      rw [hμ₁r]
      exact hu
    · obtain ⟨i₁, hi₁⟩ := card_pos.mp (by rw [hS₁card]; exact hp.pos : 0 < S₁.card)
      obtain ⟨i₂, hi₂⟩ := card_pos.mp (by rw [hS₂card]; exact hp.pos : 0 < S₂.card)
      refine ⟨i₁, i₂, ?_⟩
      have hwi₁ : w₂ i₁ = μ₁ := by
        simp [w₂, w₁, imove, disjoint_left.mp hS₁S₂ hi₁, hi₁]
      have hwi₂ : w₂ i₂ = μ₂ := by simp [w₂, imove, hi₂]
      rw [hwi₁, hwi₂]
      intro heq
      have hkr : (k : ZMod r) = 0 := by
        have hsub : (μ₁ : ZMod r) - (μ₂ : ZMod r) = 0 := sub_eq_zero.mpr heq
        dsimp [μ₁, μ₂] at hsub
        push_cast at hsub
        linear_combination hsub
      apply habr
      have hsub : (b : ZMod r) - (a : ZMod r) = 0 := by
        have h1 : ((b - a : ℤ) : ZMod r) = (((p : ℤ) * k : ℤ) : ZMod r) := congrArg Int.cast hk
        push_cast at h1
        rw [hkr, mul_zero] at h1
        exact h1
      exact (sub_eq_zero.mp hsub).symm
  · rw [← hS₁card]
    refine card_le_card fun i hi => ?_
    exact mem_filter.mpr ⟨mem_univ _, by simp [w₂, w₁, imove, disjoint_left.mp hS₁S₂ hi, hi]⟩
  · rw [← hS₂card]
    exact valCount_imove_ge_self
  · exact lt_of_le_of_lt (imove_energy_le hsumS₂) (imove_energy_lt_of_ne hsumS₁ hne1)

/- Helper: unique residue solution j ∈ [0, p-1] to (j * y + (p - 1 - j) * z + t) ≡ 0 (mod p)
   when ¬ (p ∣ y - z). -/
lemma exists_mix_coeff {p : ℕ} (hp : p.Prime) (y z t : ℤ) (hnd : ¬((p : ℤ) ∣ y - z)) :
    ∃ j : ℕ, j < p ∧ (p : ℤ) ∣ (j : ℤ) * y + ((p - 1 - j : ℕ) : ℤ) * z + t := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : ((y - z : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  let r : ZMod p := ((z - t : ℤ) : ZMod p) * (((y - z : ℤ) : ZMod p))⁻¹
  refine ⟨r.val, ZMod.val_lt r, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hle : r.val + 1 ≤ p := ZMod.val_lt r
  push_cast
  rw [Nat.cast_sub (by omega : r.val ≤ p - 1), Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p),
      ZMod.natCast_self, ZMod.natCast_zmod_val, Nat.cast_one]
  have hmul : r * ((y : ZMod p) - (z : ZMod p)) = (z : ZMod p) - (t : ZMod p) := by
    dsimp [r]
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ (by simpa using hne), mul_one]
  linear_combination hmul

/- Helper: assemble a single integer p-move from three disjoint subsets inside valSet. -/
lemma single_pmove_inv {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ}
    (hv : Inv p q n v) {S : Finset (Fin n)} (hScard : S.card = p)
    {μ : ℤ} (hsum : ∑ i ∈ S, v i = (p : ℤ) * μ)
    (hne : ∃ i ∈ S, ∃ j ∈ S, v i ≠ v j)
    {c_keep : ℤ} (hkeep : p ≤ (valSet v c_keep \ S).card) (hμne : μ ≠ c_keep)
    (hsafe : ∀ r ∈ FSet p q n, ∃ i j : Fin n, (imove S v μ i : ZMod r) ≠ imove S v μ j) :
    Descends p q n v := by
  right
  have hsum' : ∑ i ∈ S, v i = (S.card : ℤ) * μ := by rw [hScard]; exact hsum
  refine ⟨imove S v μ, Relation.ReflTransGen.single (imove_step (Or.inl hScard) (by rw [hScard]; exact hp.pos) hsum'),
    ⟨by rw [imove_sum hsum', hv.1], hsafe, μ, c_keep, hμne, ?_, ?_⟩,
    imove_energy_lt_of_ne hsum' hne⟩
  · rw [← hScard]; exact valCount_imove_ge_self
  · exact le_trans hkeep valCount_imove_ge_sdiff

/- Step 2.1: Three blocks a < b < c (pairwise distinct mod p) with f(a) ≥ p + 1. -/
lemma three_blocks_a_extra {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ}
    (hv : Inv p q n v) {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hnd_ab : ¬((p : ℤ) ∣ b - a)) (hnd_ac : ¬((p : ℤ) ∣ c - a)) (hnd_bc : ¬((p : ℤ) ∣ c - b))
    (ha : p + 1 ≤ valCount v a) (hb : p ≤ valCount v b) (hc : p ≤ valCount v c) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have hp2 := hp.two_le
    have hp_eq : p = 2 := by omega
    subst hp_eq
    omega
  have hnd_cb : ¬((p : ℤ) ∣ b - c) := fun h => hnd_bc (by have := dvd_neg.mpr h; simpa using this)
  obtain ⟨j, hjlt, hdvd⟩ := exists_mix_coeff hp b c a hnd_cb
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    subst hj_eq
    have heq0 : ((0 : ℕ) : ℤ) * b + ((p - 1 - 0 : ℕ) : ℤ) * c + a = (p : ℤ) * c - (c - a) := by
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq0] at hdvd
    have h2 : (p : ℤ) ∣ c - a := by
      have := dvd_sub (dvd_mul_right (p : ℤ) c) hdvd
      simpa using this
    exact hnd_ac h2
  have hj2 : j ≤ p - 2 := by
    by_contra hgt
    have hj_eq : j = p - 1 := by omega
    subst hj_eq
    have heq0 : ((p - 1 : ℕ) : ℤ) * b + ((p - 1 - (p - 1) : ℕ) : ℤ) * c + a = (p : ℤ) * b - (b - a) := by
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq0] at hdvd
    have h2 : (p : ℤ) ∣ b - a := by
      have := dvd_sub (dvd_mul_right (p : ℤ) b) hdvd
      simpa using this
    exact hnd_ab h2
  let k := p - 1 - j
  have hk1 : 1 ≤ k := by omega
  obtain ⟨xa, hxa⟩ := card_pos.mp (by omega : 0 < valCount v a)
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show j ≤ valCount v b by omega)
  obtain ⟨C', hC'sub, hC'card⟩ := exists_subset_card_eq (show k ≤ valCount v c by omega)
  let S := insert xa (B' ∪ C')
  have hdisBC : Disjoint B' C' := by
    rw [disjoint_left]
    intro i hiB hiC
    have := (mem_filter.mp (hB'sub hiB)).2.symm.trans (mem_filter.mp (hC'sub hiC)).2
    omega
  have hxa_not : xa ∉ B' ∪ C' := by
    intro hmem
    rcases mem_union.mp hmem with h | h
    · have := (mem_filter.mp hxa).2.symm.trans (mem_filter.mp (hB'sub h)).2; omega
    · have := (mem_filter.mp hxa).2.symm.trans (mem_filter.mp (hC'sub h)).2; omega
  have hScard : S.card = p := by
    rw [card_insert_of_notMem hxa_not, card_union_of_disjoint hdisBC, hB'card, hC'card]; omega
  obtain ⟨μ, hμ⟩ := hdvd
  have hsumS : ∑ i ∈ S, v i = (p : ℤ) * μ := by
    rw [sum_insert hxa_not, sum_union hdisBC, (mem_filter.mp hxa).2,
        sum_eq_card_nsmul (b := b) (fun i hi => (mem_filter.mp (hB'sub hi)).2),
        sum_eq_card_nsmul (b := c) (fun i hi => (mem_filter.mp (hC'sub hi)).2),
        hB'card, hC'card, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  have hμne : μ ≠ a := by
    intro heq
    have hgt : (p : ℤ) * a < (p : ℤ) * μ := by
      rw [← hsumS, sum_insert hxa_not, sum_union hdisBC, (mem_filter.mp hxa).2,
          sum_eq_card_nsmul (b := b) (fun i hi => (mem_filter.mp (hB'sub hi)).2),
          sum_eq_card_nsmul (b := c) (fun i hi => (mem_filter.mp (hC'sub hi)).2),
          hB'card, hC'card, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (p : ℤ) = 1 + (j : ℤ) + (k : ℤ) := by omega
      have hjb : (j : ℤ) * a < (j : ℤ) * b := mul_lt_mul_of_pos_left hab (by omega)
      have hkc : (k : ℤ) * a < (k : ℤ) * c := mul_lt_mul_of_pos_left (lt_trans hab hbc) (by omega)
      rw [h1]; linarith
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  have hne : ∃ i ∈ S, ∃ i' ∈ S, v i ≠ v i' := by
    obtain ⟨xb, hxb⟩ := card_pos.mp (by rw [hB'card]; omega : 0 < B'.card)
    refine ⟨xa, mem_insert_self _ _, xb, mem_insert_of_mem (mem_union_left _ hxb), ?_⟩
    rw [(mem_filter.mp hxa).2, (mem_filter.mp (hB'sub hxb)).2]
    omega
  have hkeepA : p ≤ (valSet v a \ S).card := by
    have hsub : valSet v a \ {xa} ⊆ valSet v a \ S := by
      intro i hi
      obtain ⟨hia, hne_xa⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨hia, fun hiS => ?_⟩
      rcases mem_insert.mp hiS with rfl | hBC
      · exact hne_xa (mem_singleton_self _)
      · rcases mem_union.mp hBC with hB | hC
        · have := (mem_filter.mp hia).2.symm.trans (mem_filter.mp (hB'sub hB)).2; omega
        · have := (mem_filter.mp hia).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
    have h1 : (valSet v a \ {xa}).card = valCount v a - 1 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hxa), card_singleton]; rfl
    exact le_trans (by omega) (card_le_card hsub)
  have hsurvB : ∃ yb ∈ valSet v b, yb ∉ S := by
    have hpos : 0 < (valSet v b \ S).card := by
      have hsub : valSet v b \ B' ⊆ valSet v b \ S := by
        intro i hi
        obtain ⟨hib, hinB⟩ := mem_sdiff.mp hi
        refine mem_sdiff.mpr ⟨hib, fun hiS => ?_⟩
        rcases mem_insert.mp hiS with rfl | hBC
        · have := (mem_filter.mp hib).2.symm.trans (mem_filter.mp hxa).2; omega
        · rcases mem_union.mp hBC with hB | hC
          · exact hinB hB
          · have := (mem_filter.mp hib).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
      have h1 : (valSet v b \ B').card = valCount v b - j := by
        rw [card_sdiff_of_subset hB'sub, hB'card]; rfl
      exact lt_of_lt_of_le (by omega) (card_le_card hsub)
    obtain ⟨yb, hyb⟩ := card_pos.mp hpos
    exact ⟨yb, (mem_sdiff.mp hyb).1, (mem_sdiff.mp hyb).2⟩
  have hsurvC : ∃ yc ∈ valSet v c, yc ∉ S := by
    have hpos : 0 < (valSet v c \ S).card := by
      have hsub : valSet v c \ C' ⊆ valSet v c \ S := by
        intro i hi
        obtain ⟨hic, hinC⟩ := mem_sdiff.mp hi
        refine mem_sdiff.mpr ⟨hic, fun hiS => ?_⟩
        rcases mem_insert.mp hiS with rfl | hBC
        · have := (mem_filter.mp hic).2.symm.trans (mem_filter.mp hxa).2; omega
        · rcases mem_union.mp hBC with hB | hC
          · have := (mem_filter.mp hic).2.symm.trans (mem_filter.mp (hB'sub hB)).2; omega
          · exact hinC hC
      have h1 : (valSet v c \ C').card = valCount v c - k := by
        rw [card_sdiff_of_subset hC'sub, hC'card]; rfl
      exact lt_of_lt_of_le (by omega) (card_le_card hsub)
    obtain ⟨yc, hyc⟩ := card_pos.mp hpos
    exact ⟨yc, (mem_sdiff.mp hyc).1, (mem_sdiff.mp hyc).2⟩
  obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
  obtain ⟨yb, hyb, hybS⟩ := hsurvB
  obtain ⟨yc, hyc, hycS⟩ := hsurvC
  apply single_pmove_inv hp hv hScard hsumS hne hkeepA hμne
  intro r hr
  by_cases h1 : (a : ZMod r) ≠ (b : ZMod r)
  · refine ⟨ya, yb, ?_⟩
    simp [imove, (mem_sdiff.mp hya).2, hybS, (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp hyb).2, h1]
  · push Not at h1
    by_cases h2 : (a : ZMod r) ≠ (c : ZMod r)
    · refine ⟨ya, yc, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, hycS, (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp hyc).2, h2]
    · push Not at h2
      obtain ⟨i₀, j₀, hij₀⟩ := hv.2.1 r hr
      have hex : ∃ u, (v u : ZMod r) ≠ a := by
        by_contra! hall
        exact hij₀ ((hall i₀).trans (hall j₀).symm)
      obtain ⟨u, hu⟩ := hex
      have huS : u ∉ S := by
        intro hmem
        rcases mem_insert.mp hmem with rfl | hBC
        · exact hu (by rw [(mem_filter.mp hxa).2])
        · rcases mem_union.mp hBC with hB | hC
          · exact hu (by rw [(mem_filter.mp (hB'sub hB)).2, ← h1])
          · exact hu (by rw [(mem_filter.mp (hC'sub hC)).2, ← h2])
      refine ⟨u, ya, ?_⟩
      simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu]

/- Step 2.2: Three blocks a < b < c with an outside element x (v x < c). -/
lemma three_blocks_outside_lt {p q n : ℕ} (hp : p.Prime) (op : Odd p) {v : Fin n → ℤ}
    (hv : Inv p q n v) {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hnd_ab : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b) (hc : p ≤ valCount v c)
    {x : Fin n} (hxa : v x ≠ a) (hxb : v x ≠ b) (hxc : v x < c) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hnd_ba : ¬((p : ℤ) ∣ a - b) := fun h => hnd_ab (by have := dvd_neg.mpr h; simpa using this)
  obtain ⟨i, hilt, hdvd⟩ := exists_mix_coeff hp a b (v x) hnd_ba
  let j := p - 1 - i
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show i ≤ valCount v a by omega)
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show j ≤ valCount v b by omega)
  let S := insert x (A' ∪ B')
  have hdisAB : Disjoint A' B' := by
    rw [disjoint_left]
    intro u huA huB
    have := (mem_filter.mp (hA'sub huA)).2.symm.trans (mem_filter.mp (hB'sub huB)).2
    omega
  have hx_not : x ∉ A' ∪ B' := by
    intro hmem
    rcases mem_union.mp hmem with h | h
    · exact hxa (mem_filter.mp (hA'sub h)).2
    · exact hxb (mem_filter.mp (hB'sub h)).2
  have hScard : S.card = p := by
    rw [card_insert_of_notMem hx_not, card_union_of_disjoint hdisAB, hA'card, hB'card]; omega
  obtain ⟨μ, hμ⟩ := hdvd
  have hsumS : ∑ u ∈ S, v u = (p : ℤ) * μ := by
    rw [sum_insert hx_not, sum_union hdisAB,
        sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
        sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
        hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  have hμne : μ ≠ c := by
    intro heq
    have hlt : (p : ℤ) * μ < (p : ℤ) * c := by
      rw [← hsumS, sum_insert hx_not, sum_union hdisAB,
          sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
          sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
          hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (p : ℤ) = 1 + (i : ℤ) + (j : ℤ) := by omega
      have hia : (i : ℤ) * a ≤ (i : ℤ) * c := mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hab hbc)) (Nat.cast_nonneg i)
      have hjb : (j : ℤ) * b ≤ (j : ℤ) * c := mul_le_mul_of_nonneg_left (le_of_lt hbc) (Nat.cast_nonneg j)
      rw [h1]; linarith
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
    by_cases hi0 : 0 < i
    · obtain ⟨ya, hya⟩ := card_pos.mp (by rw [hA'card]; exact hi0)
      exact ⟨x, mem_insert_self _ _, ya, mem_insert_of_mem (mem_union_left _ hya),
        by rw [(mem_filter.mp (hA'sub hya)).2]; exact hxa⟩
    · have hj0 : 0 < j := by omega
      obtain ⟨yb, hyb⟩ := card_pos.mp (by rw [hB'card]; exact hj0)
      exact ⟨x, mem_insert_self _ _, yb, mem_insert_of_mem (mem_union_right _ hyb),
        by rw [(mem_filter.mp (hB'sub hyb)).2]; exact hxb⟩
  have hdisC : Disjoint (valSet v c) S := by
    rw [disjoint_left]
    intro u huC huS
    have hvc : v u = c := (mem_filter.mp huC).2
    rcases mem_insert.mp huS with rfl | hAB
    · omega
    · rcases mem_union.mp hAB with hA | hB
      · have := (mem_filter.mp (hA'sub hA)).2; omega
      · have := (mem_filter.mp (hB'sub hB)).2; omega
  have hkeepC : p ≤ (valSet v c \ S).card := by
    rw [sdiff_eq_left.mpr hdisC]; exact hc
  have hsurvA : ∃ ya ∈ valSet v a, ya ∉ S := by
    have hsub : valSet v a \ A' ⊆ valSet v a \ S := by
      intro u hu
      obtain ⟨hua, hunA⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨hua, fun huS => ?_⟩
      rcases mem_insert.mp huS with rfl | hAB
      · exact hxa (mem_filter.mp hua).2
      · rcases mem_union.mp hAB with hA | hB
        · exact hunA hA
        · have := (mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB'sub hB)).2; omega
    have hpos : 0 < (valSet v a \ S).card := by
      have h1 : (valSet v a \ A').card = valCount v a - i := by
        rw [card_sdiff_of_subset hA'sub, hA'card]; rfl
      exact lt_of_lt_of_le (by omega) (card_le_card hsub)
    obtain ⟨ya, hya⟩ := card_pos.mp hpos
    exact ⟨ya, (mem_sdiff.mp hya).1, (mem_sdiff.mp hya).2⟩
  have hsurvB : ∃ yb ∈ valSet v b, yb ∉ S := by
    have hsub : valSet v b \ B' ⊆ valSet v b \ S := by
      intro u hu
      obtain ⟨hub, hunB⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨hub, fun huS => ?_⟩
      rcases mem_insert.mp huS with rfl | hAB
      · exact hxb (mem_filter.mp hub).2
      · rcases mem_union.mp hAB with hA | hB
        · have := (mem_filter.mp hub).2.symm.trans (mem_filter.mp (hA'sub hA)).2; omega
        · exact hunB hB
    have hpos : 0 < (valSet v b \ S).card := by
      have h1 : (valSet v b \ B').card = valCount v b - j := by
        rw [card_sdiff_of_subset hB'sub, hB'card]; rfl
      exact lt_of_lt_of_le (by omega) (card_le_card hsub)
    obtain ⟨yb, hyb⟩ := card_pos.mp hpos
    exact ⟨yb, (mem_sdiff.mp hyb).1, (mem_sdiff.mp hyb).2⟩
  obtain ⟨ya, hya, hyaS⟩ := hsurvA
  obtain ⟨yb, hyb, hybS⟩ := hsurvB
  obtain ⟨yc, hyc⟩ := card_pos.mp (show 0 < valCount v c by omega)
  have hycS : yc ∉ S := disjoint_left.mp hdisC hyc
  apply single_pmove_inv hp hv hScard hsumS hne hkeepC hμne
  intro r hr
  by_cases h1 : (a : ZMod r) ≠ (b : ZMod r)
  · refine ⟨ya, yb, ?_⟩
    simp [imove, hyaS, hybS, (mem_filter.mp hya).2, (mem_filter.mp hyb).2, h1]
  · push Not at h1
    by_cases h2 : (a : ZMod r) ≠ (c : ZMod r)
    · refine ⟨ya, yc, ?_⟩
      simp [imove, hyaS, hycS, (mem_filter.mp hya).2, (mem_filter.mp hyc).2, h2]
    · push Not at h2
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
      have h2bad := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
      let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
      have h2bad' : 2 ≤ Bad.card := h2bad
      have hex : ∃ u ∈ Bad, u ≠ x := by
        obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := one_lt_card.mp (by omega : 1 < Bad.card)
        by_cases hux : u₁ = x
        · exact ⟨u₂, hu₂, fun h => hne12 (hux.trans h.symm)⟩
        · exact ⟨u₁, hu₁, hux⟩
      obtain ⟨u, huBad, hux⟩ := hex
      have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
      have huS : u ∉ S := by
        intro hmem
        rcases mem_insert.mp hmem with rfl | hAB
        · exact hux rfl
        · rcases mem_union.mp hAB with hA | hB
          · exact hu_ne (by rw [(mem_filter.mp (hA'sub hA)).2])
          · exact hu_ne (by rw [(mem_filter.mp (hB'sub hB)).2, ← h1])
      refine ⟨u, yc, ?_⟩
      simp [imove, huS, hycS, (mem_filter.mp hyc).2, ← h2, hu_ne]

/- Step 2.3a: Helper for n = 3*p + 1 subcase of three_blocks_only_abc. -/
lemma three_blocks_only_abc_3p1 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b c : ℤ} (hab : a < b) (hbc : b < c) (_hbv : b ≠ 0)
    (ha : valCount v a = p) (hb : valCount v b = p + 1) (hc : valCount v c = p)
    (hneq : n = 3 * p + 1)
    (honly : ∀ u : Fin n, v u = a ∨ v u = b ∨ v u = c)
    (hsum_abc : (p : ℤ) * a + (valCount v b : ℤ) * b + (p : ℤ) * c = 0)
    {i₁ : ℕ} (hi₁1 : 1 ≤ i₁) (hi₁2 : i₁ ≤ p - 2) (h2i₁ne : 2 * i₁ ≠ p - 1)
    (heq₁ : (i₁ : ℤ) * a + ((p - 1 - i₁ : ℕ) : ℤ) * c = ((p - 1 : ℕ) : ℤ) * b) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  let k₁ := p - 1 - i₁
  obtain ⟨t, ht⟩ := op
  let m : ℕ := 3 * t + 2
  have hm2 : 2 * m = n := by omega
  let h : ℤ := (t : ℤ) - (i₁ : ℤ)
  have hh_ne : h ≠ 0 := by omega
  have hhab_lt : h.natAbs < m := by omega
  have hrel_c : (p : ℤ) * h * (c - b) = (i₁ : ℤ) * (m : ℤ) * b := by
    have h1 : (p : ℤ) * (a - b) + (p : ℤ) * (c - b) = -(n : ℤ) * b := by
      have hbv' : (valCount v b : ℤ) = (p : ℤ) + 1 := by omega
      have hn' : (n : ℤ) = 3 * (p : ℤ) + 1 := by omega
      rw [hbv'] at hsum_abc; rw [hn']; linarith
    have h2 : (i₁ : ℤ) * (a - b) + (k₁ : ℤ) * (c - b) = 0 := by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (i₁ : ℤ) + (k₁ : ℤ) := by omega
      change (i₁ : ℤ) * a + (k₁ : ℤ) * c = ((p - 1 : ℕ) : ℤ) * b at heq₁
      rw [hp1] at heq₁; linarith
    have h3 : 2 * h = (k₁ : ℤ) - (i₁ : ℤ) := by omega
    have h4 : (n : ℤ) = 2 * (m : ℤ) := by omega
    have h5 : 2 * ((p : ℤ) * h * (c - b)) = 2 * ((i₁ : ℤ) * (m : ℤ) * b) := by
      linear_combination -(i₁ : ℤ) * h1 + (p : ℤ) * h2 + ((p : ℤ) * (c - b)) * h3 + ((i₁ : ℤ) * b) * h4
    linarith
  have hrel_a : (p : ℤ) * h * (a - b) = -(k₁ : ℤ) * (m : ℤ) * b := by
    have h1 : (p : ℤ) * (a - b) + (p : ℤ) * (c - b) = -(n : ℤ) * b := by
      have hbv' : (valCount v b : ℤ) = (p : ℤ) + 1 := by omega
      have hn' : (n : ℤ) = 3 * (p : ℤ) + 1 := by omega
      rw [hbv'] at hsum_abc; rw [hn']; linarith
    have h2 : (i₁ : ℤ) * (a - b) + (k₁ : ℤ) * (c - b) = 0 := by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (i₁ : ℤ) + (k₁ : ℤ) := by omega
      change (i₁ : ℤ) * a + (k₁ : ℤ) * c = ((p - 1 : ℕ) : ℤ) * b at heq₁
      rw [hp1] at heq₁; linarith
    have h3 : 2 * h = (k₁ : ℤ) - (i₁ : ℤ) := by omega
    have h4 : (n : ℤ) = 2 * (m : ℤ) := by omega
    have h5 : 2 * ((p : ℤ) * h * (a - b)) = 2 * (-(k₁ : ℤ) * (m : ℤ) * b) := by
      linear_combination (k₁ : ℤ) * h1 - (p : ℤ) * h2 + ((p : ℤ) * (a - b)) * h3 - ((k₁ : ℤ) * b) * h4
    linarith
  have hndvd_m : ¬(m ∣ h.natAbs) := fun hd => by
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hh_ne) hd
    omega
  have hex_r : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ∣ (c - b).natAbs ∧ r ∣ (a - b).natAbs := by
    by_contra! hno
    apply hndvd_m
    rw [← Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (Int.natAbs_ne_zero.mpr hh_ne)]
    intro r
    by_cases hrm : r ∣ m
    · by_cases hrp : r.Prime
      · have hfail := hno r hrp hrm
        by_contra hlt
        push Not at hlt
        have hrnep : r ≠ p := by
          intro hrpeq
          have : p ∣ n := dvd_trans (hrpeq ▸ hrm) ⟨2, by omega⟩
          have : p ∣ 1 := by
            have := Nat.dvd_sub this (dvd_mul_left p 3)
            simpa [hneq] using this
          exact hp.not_dvd_one this
        have hvc : r ∣ (c - b).natAbs := by
          have h1 : (p * h.natAbs) * (c - b).natAbs = (i₁ * m) * b.natAbs := by
            have := congrArg Int.natAbs hrel_c
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
            linarith
          have hpow : r ^ (m.factorization r) ∣ (p * h.natAbs) * (c - b).natAbs := by
            rw [h1]
            exact dvd_trans (Nat.ordProj_dvd m r) (dvd_trans (dvd_mul_left m i₁) (dvd_mul_right _ _))
          have hcop : Nat.Coprime (r ^ (m.factorization r)) p :=
            (hrp.coprime_iff_not_dvd.mpr (fun hd => hrnep (hp.dvd_iff_eq hrp.ne_one |>.mp hd).symm)).pow_left _
          have hpow2 : r ^ (m.factorization r) ∣ h.natAbs * (c - b).natAbs := by
            have h1' : r ^ (m.factorization r) ∣ p * (h.natAbs * (c - b).natAbs) := by
              simpa [mul_assoc] using hpow
            exact hcop.dvd_of_dvd_mul_left h1'
          have hcb0 : (c - b).natAbs ≠ 0 := by omega
          have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hrp.ne_zero)
            (mul_ne_zero (Int.natAbs_ne_zero.mpr hh_ne) hcb0)).mpr hpow2 r
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hrp.factorization_self,
              mul_one, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hh_ne) hcb0,
              Finsupp.add_apply] at hfac
          have hpos : (c - b).natAbs.factorization r ≠ 0 := by omega
          exact Nat.dvd_of_factorization_pos hpos
        have hva : r ∣ (a - b).natAbs := by
          have h1 : (p * h.natAbs) * (a - b).natAbs = (k₁ * m) * b.natAbs := by
            have := congrArg Int.natAbs hrel_a
            simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at this
            linarith
          have hpow : r ^ (m.factorization r) ∣ (p * h.natAbs) * (a - b).natAbs := by
            rw [h1]
            exact dvd_trans (Nat.ordProj_dvd m r) (dvd_trans (dvd_mul_left m k₁) (dvd_mul_right _ _))
          have hcop : Nat.Coprime (r ^ (m.factorization r)) p :=
            (hrp.coprime_iff_not_dvd.mpr (fun hd => hrnep (hp.dvd_iff_eq hrp.ne_one |>.mp hd).symm)).pow_left _
          have hpow2 : r ^ (m.factorization r) ∣ h.natAbs * (a - b).natAbs := by
            have h1' : r ^ (m.factorization r) ∣ p * (h.natAbs * (a - b).natAbs) := by
              simpa [mul_assoc] using hpow
            exact hcop.dvd_of_dvd_mul_left h1'
          have hab0 : (a - b).natAbs ≠ 0 := by omega
          have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hrp.ne_zero)
            (mul_ne_zero (Int.natAbs_ne_zero.mpr hh_ne) hab0)).mpr hpow2 r
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hrp.factorization_self,
              mul_one, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hh_ne) hab0,
              Finsupp.add_apply] at hfac
          have hpos : (a - b).natAbs.factorization r ≠ 0 := by omega
          exact Nat.dvd_of_factorization_pos hpos
        exact hfail hvc hva
      · rw [Nat.factorization_eq_zero_of_not_prime m hrp]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hrm]; exact Nat.zero_le _
  obtain ⟨r, hrp, hrm, hrcb, hrab⟩ := hex_r
  have hrq : r = q := by
    by_contra hrneq
    have hrnep : r ≠ p := by
      intro hrpeq
      have : p ∣ n := dvd_trans (hrpeq ▸ hrm) ⟨2, by omega⟩
      have : p ∣ 1 := by
        have := Nat.dvd_sub this (dvd_mul_left p 3)
        simpa [hneq] using this
      exact hp.not_dvd_one this
    have hrF : r ∈ FSet p q n :=
      mem_erase.mpr ⟨hrneq, mem_erase.mpr ⟨hrnep, Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrm ⟨2, by omega⟩, by omega⟩⟩⟩
    obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 r hrF
    have hcb_z : (c : ZMod r) = b := by
      apply sub_eq_zero.mp; rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hrcb)
    have hab_z : (a : ZMod r) = b := by
      apply sub_eq_zero.mp; rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hrab)
    have hall : ∀ u, (v u : ZMod r) = b := by
      intro u; rcases honly u with h | h | h <;> simp [h, hab_z, hcb_z]
    exact hu12 ((hall u₁).trans (hall u₂).symm)
  rw [hrq] at hrm hrcb hrab
  have hmq : m = q := by
    obtain ⟨s, hs⟩ := hrm
    have hs1 : s = 1 := by nlinarith
    rw [hs, hs1, mul_one]
  have h2q : n = 2 * q := by omega
  have hqcb : (q : ℤ) ∣ c - b := Int.natCast_dvd.mpr hrcb
  have hqab : (q : ℤ) ∣ a - b := Int.natCast_dvd.mpr hrab
  have h2F : 2 ∈ FSet p q n := by
    refine mem_erase.mpr ⟨by have := hq.two_le; omega, mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨q, h2q⟩, by omega⟩⟩⟩
  have hac2 : (a : ZMod 2) = (c : ZMod 2) := by
    have hmod : (p : ZMod 2) * (a : ZMod 2) + (valCount v b : ZMod 2) * (b : ZMod 2) + (p : ZMod 2) * (c : ZMod 2) = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 2)) hsum_abc
      simpa using this
    have h2z : (2 : ZMod 2) = 0 := rfl
    have hp2 : (p : ZMod 2) = 1 := by rw [ht]; push_cast; linear_combination (t : ZMod 2) * h2z
    have hbp2' : (valCount v b : ZMod 2) = 0 := by rw [hb, ht]; push_cast; linear_combination ((t : ZMod 2) + 1) * h2z
    rw [hp2, hbp2'] at hmod
    have hsum2 : (a : ZMod 2) + (c : ZMod 2) = 0 := by linear_combination hmod
    linear_combination hsum2 - (c : ZMod 2) * h2z
  have hab2 : (a : ZMod 2) ≠ (b : ZMod 2) := by
    intro heq
    obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 2 h2F
    have hall : ∀ u, (v u : ZMod 2) = b := by
      intro u; rcases honly u with h | h | h
      · rw [h, heq]
      · rw [h]
      · rw [h, ← hac2, heq]
    exact hu12 ((hall u₁).trans (hall u₂).symm)
  have hF_only2 : ∀ r ∈ FSet p q n, r = 2 := by
    intro r hr
    obtain ⟨hrp, hrn, hrnep, hrneq⟩ := mem_FSet_props hr
    rw [h2q] at hrn
    rcases hrp.dvd_mul.mp hrn with h2 | hq'
    · exact ((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h2).symm
    · exact absurd ((hq.dvd_iff_eq hrp.ne_one).mp hq').symm hrneq
  have hqp : q - p < p := by omega
  have hqsum1 : (q : ℤ) ∣ (p : ℤ) * a + ((q - p : ℕ) : ℤ) * c := by
    have h1 : (p : ℤ) * a + ((q - p : ℕ) : ℤ) * c =
        (q : ℤ) * b + (p : ℤ) * (a - b) + ((q - p : ℕ) : ℤ) * (c - b) := by
      have : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := by omega
      rw [this]; ring
    rw [h1]
    exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hqab _)) (dvd_mul_of_dvd_right hqcb _)
  have hqsum2 : (q : ℤ) ∣ (p : ℤ) * c + ((q - p : ℕ) : ℤ) * a := by
    have h1 : (p : ℤ) * c + ((q - p : ℕ) : ℤ) * a =
        (q : ℤ) * b + (p : ℤ) * (c - b) + ((q - p : ℕ) : ℤ) * (a - b) := by
      have : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := by omega
      rw [this]; ring
    rw [h1]
    exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hqcb _)) (dvd_mul_of_dvd_right hqab _)
  obtain ⟨μ₁', hμ₁'⟩ := hqsum1
  obtain ⟨μ₂', hμ₂'⟩ := hqsum2
  by_cases h1ne : μ₁' ≠ b
  · right
    obtain ⟨C', hC'sub, hC'card⟩ := exists_subset_card_eq (show q - p ≤ valCount v c by omega)
    let S := valSet v a ∪ C'
    have hdisAC : Disjoint (valSet v a) C' := by
      rw [disjoint_left]; intro u huA huC
      have := (mem_filter.mp huA).2.symm.trans (mem_filter.mp (hC'sub huC)).2; omega
    have hScard : S.card = q := by
      rw [card_union_of_disjoint hdisAC, show (valSet v a).card = p from ha, hC'card]; omega
    have hsumS : ∑ u ∈ S, v u = (S.card : ℤ) * μ₁' := by
      rw [hScard, sum_union hdisAC,
          sum_eq_card_nsmul (s := valSet v a) (b := a) (fun u hu => (mem_filter.mp hu).2),
          sum_eq_card_nsmul (b := c) (fun u hu => (mem_filter.mp (hC'sub hu)).2),
          show (valSet v a).card = p from ha, hC'card, nsmul_eq_mul, nsmul_eq_mul]
      linarith
    have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
      obtain ⟨ua, hua⟩ := card_pos.mp (show 0 < valCount v a by omega)
      obtain ⟨uc, huc⟩ := card_pos.mp (by rw [hC'card]; omega : 0 < C'.card)
      refine ⟨ua, mem_union_left _ hua, uc, mem_union_right _ huc, ?_⟩
      rw [(mem_filter.mp hua).2, (mem_filter.mp (hC'sub huc)).2]; omega
    have hdisB : Disjoint (valSet v b) S := by
      rw [disjoint_left]; intro u huB huS
      rcases mem_union.mp huS with hA | hC
      · have := (mem_filter.mp huB).2.symm.trans (mem_filter.mp hA).2; omega
      · have := (mem_filter.mp huB).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
    have hsurvC : ∃ yc ∈ valSet v c, yc ∉ S := by
      have hpos : 0 < (valSet v c \ C').card := by
        rw [card_sdiff_of_subset hC'sub, hC'card]; change 0 < valCount v c - (q - p); omega
      obtain ⟨yc, hyc⟩ := card_pos.mp hpos
      obtain ⟨hyc1, hyc2⟩ := mem_sdiff.mp hyc
      refine ⟨yc, hyc1, fun hmem => ?_⟩
      rcases mem_union.mp hmem with hA | hC
      · have := (mem_filter.mp hyc1).2.symm.trans (mem_filter.mp hA).2; omega
      · exact hyc2 hC
    obtain ⟨yc, hyc, hycS⟩ := hsurvC
    obtain ⟨yb, hyb⟩ := card_pos.mp (show 0 < valCount v b by omega)
    have hybS : yb ∉ S := disjoint_left.mp hdisB hyb
    refine ⟨imove S v μ₁', Relation.ReflTransGen.single (imove_step (Or.inr hScard) (by rw [hScard]; exact hq.pos) hsumS),
      ⟨by rw [imove_sum hsumS, hv.1], ?_, μ₁', b, h1ne, ?_, ?_⟩, imove_energy_lt_of_ne hsumS hne⟩
    · intro r hr
      have hr2 := hF_only2 r hr
      subst hr2
      refine ⟨yc, yb, ?_⟩
      simp [imove, hycS, hybS, (mem_filter.mp hyc).2, (mem_filter.mp hyb).2, ← hac2, hab2]
    · exact le_trans (by omega : p ≤ S.card) valCount_imove_ge_self
    · exact le_trans (by rw [sdiff_eq_left.mpr hdisB]; exact show p ≤ valCount v b by omega) valCount_imove_ge_sdiff
  · push Not at h1ne
    have h2ne : μ₂' ≠ b := by
      intro h2eq
      have hsub : ((2 * p - q : ℕ) : ℤ) * (a - c) = 0 := by
        have h1 : (p : ℤ) * a + ((q - p : ℕ) : ℤ) * c = (q : ℤ) * b := by rw [h1ne] at hμ₁'; exact hμ₁'
        have h2 : (p : ℤ) * c + ((q - p : ℕ) : ℤ) * a = (q : ℤ) * b := by rw [h2eq] at hμ₂'; exact hμ₂'
        have h3 : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := by omega
        have h4 : ((2 * p - q : ℕ) : ℤ) = 2 * (p : ℤ) - (q : ℤ) := by omega
        rw [h3] at h1 h2; rw [h4]; linarith
      have hpos : ((2 * p - q : ℕ) : ℤ) ≠ 0 := by omega
      have : a - c = 0 := (mul_eq_zero.mp hsub).resolve_left hpos
      omega
    right
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show q - p ≤ valCount v a by omega)
    let S := valSet v c ∪ A'
    have hdisCA : Disjoint (valSet v c) A' := by
      rw [disjoint_left]; intro u huC huA
      have := (mem_filter.mp huC).2.symm.trans (mem_filter.mp (hA'sub huA)).2; omega
    have hScard : S.card = q := by
      rw [card_union_of_disjoint hdisCA, show (valSet v c).card = p from hc, hA'card]; omega
    have hsumS : ∑ u ∈ S, v u = (S.card : ℤ) * μ₂' := by
      rw [hScard, sum_union hdisCA,
          sum_eq_card_nsmul (s := valSet v c) (b := c) (fun u hu => (mem_filter.mp hu).2),
          sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
          show (valSet v c).card = p from hc, hA'card, nsmul_eq_mul, nsmul_eq_mul]
      linarith
    have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
      obtain ⟨uc, huc⟩ := card_pos.mp (show 0 < valCount v c by omega)
      obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; omega : 0 < A'.card)
      refine ⟨uc, mem_union_left _ huc, ua, mem_union_right _ hua, ?_⟩
      rw [(mem_filter.mp huc).2, (mem_filter.mp (hA'sub hua)).2]; omega
    have hdisB : Disjoint (valSet v b) S := by
      rw [disjoint_left]; intro u huB huS
      rcases mem_union.mp huS with hC | hA
      · have := (mem_filter.mp huB).2.symm.trans (mem_filter.mp hC).2; omega
      · have := (mem_filter.mp huB).2.symm.trans (mem_filter.mp (hA'sub hA)).2; omega
    have hsurvA : ∃ ya ∈ valSet v a, ya ∉ S := by
      have hpos : 0 < (valSet v a \ A').card := by
        rw [card_sdiff_of_subset hA'sub, hA'card]; change 0 < valCount v a - (q - p); omega
      obtain ⟨ya, hya⟩ := card_pos.mp hpos
      obtain ⟨hya1, hya2⟩ := mem_sdiff.mp hya
      refine ⟨ya, hya1, fun hmem => ?_⟩
      rcases mem_union.mp hmem with hC | hA
      · have := (mem_filter.mp hya1).2.symm.trans (mem_filter.mp hC).2; omega
      · exact hya2 hA
    obtain ⟨ya, hya, hyaS⟩ := hsurvA
    obtain ⟨yb, hyb⟩ := card_pos.mp (show 0 < valCount v b by omega)
    have hybS : yb ∉ S := disjoint_left.mp hdisB hyb
    refine ⟨imove S v μ₂', Relation.ReflTransGen.single (imove_step (Or.inr hScard) (by rw [hScard]; exact hq.pos) hsumS),
      ⟨by rw [imove_sum hsumS, hv.1], ?_, μ₂', b, h2ne, ?_, ?_⟩, imove_energy_lt_of_ne hsumS hne⟩
    · intro r hr
      have hr2 := hF_only2 r hr
      subst hr2
      refine ⟨ya, yb, ?_⟩
      simp [imove, hyaS, hybS, (mem_filter.mp hya).2, (mem_filter.mp hyb).2, hab2]
    · exact le_trans (by omega : p ≤ S.card) valCount_imove_ge_self
    · exact le_trans (by rw [sdiff_eq_left.mpr hdisB]; exact show p ≤ valCount v b by omega) valCount_imove_ge_sdiff

/- Step 2.3: Three-valued case: all entries in {a, b, c}, valCount a = p, valCount c = p,
   valCount b = n - 2*p ≥ p + 1. -/
lemma three_blocks_only_abc {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hb0 : v ≠ 0 → valCount v 0 < p)
    {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hnd_ab : ¬((p : ℤ) ∣ b - a)) (hnd_ac : ¬((p : ℤ) ∣ c - a)) (hnd_bc : ¬((p : ℤ) ∣ c - b))
    (ha : valCount v a = p) (hc : valCount v c = p)
    (honly : ∀ u : Fin n, v u = a ∨ v u = b ∨ v u = c) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hdis1 : Disjoint (valSet v a) (valSet v b) := by
    rw [disjoint_left]; intro u hu1 hu2
    have := (mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2; omega
  have hdis2 : Disjoint (valSet v a ∪ valSet v b) (valSet v c) := by
    rw [disjoint_left]; intro u hu1 hu2
    rcases mem_union.mp hu1 with h | h
    · have := (mem_filter.mp h).2.symm.trans (mem_filter.mp hu2).2; omega
    · have := (mem_filter.mp h).2.symm.trans (mem_filter.mp hu2).2; omega
  have hunion : valSet v a ∪ valSet v b ∪ valSet v c = Finset.univ := by
    ext u
    simp only [valSet, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases honly u with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hpart : valCount v a + valCount v b + valCount v c = n := by
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hb : p + 1 ≤ valCount v b := by omega
  have hbv : b ≠ 0 := by
    intro hbzero
    have hvne : v ≠ 0 := by
      intro h0
      obtain ⟨ua, hua⟩ := card_pos.mp (show 0 < valCount v a by omega)
      have h1 : v ua = a := (mem_filter.mp hua).2
      have h2 : v ua = 0 := congrFun h0 ua
      omega
    have := hb0 hvne
    rw [hbzero] at hb
    omega
  have hsum_abc : (p : ℤ) * a + (valCount v b : ℤ) * b + (p : ℤ) * c = 0 := by
    have h0 := hv.1
    rw [← hunion, sum_union hdis2, sum_union hdis1,
        sum_eq_card_nsmul (s := valSet v a) (b := a) (fun u hu => (mem_filter.mp hu).2),
        sum_eq_card_nsmul (s := valSet v b) (b := b) (fun u hu => (mem_filter.mp hu).2),
        sum_eq_card_nsmul (s := valSet v c) (b := c) (fun u hu => (mem_filter.mp hu).2),
        nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h0
    change (valCount v a : ℤ) * a + (valCount v b : ℤ) * b + (valCount v c : ℤ) * c = 0 at h0
    rw [ha, hc] at h0
    exact h0
  have hnd_ca : ¬((p : ℤ) ∣ a - c) := fun h => hnd_ac (by have := dvd_neg.mpr h; simpa using this)
  obtain ⟨i₁, hi₁lt, hdvd₁⟩ := exists_mix_coeff hp a c b hnd_ca
  have hi₁1 : 1 ≤ i₁ := by
    by_contra h0
    have hi_eq : i₁ = 0 := by omega
    subst hi_eq
    have heq0 : ((0 : ℕ) : ℤ) * a + ((p - 1 - 0 : ℕ) : ℤ) * c + b = (p : ℤ) * c - (c - b) := by
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq0] at hdvd₁
    exact hnd_bc (by have := dvd_sub (dvd_mul_right (p : ℤ) c) hdvd₁; simpa using this)
  have hi₁2 : i₁ ≤ p - 2 := by
    by_contra hgt
    have hi_eq : i₁ = p - 1 := by omega
    subst hi_eq
    have heq0 : ((p - 1 : ℕ) : ℤ) * a + ((p - 1 - (p - 1) : ℕ) : ℤ) * c + b = (p : ℤ) * a + (b - a) := by
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq0] at hdvd₁
    exact hnd_ab (by have := dvd_sub hdvd₁ (dvd_mul_right (p : ℤ) a); simpa using this)
  let k₁ := p - 1 - i₁
  obtain ⟨μ₁, hμ₁⟩ := hdvd₁
  have build_abc_pmove : ∀ (jb ia kc : ℕ) (μ : ℤ),
      1 ≤ jb → jb ≤ valCount v b - p → 1 ≤ ia → ia < p → kc < p → jb + ia + kc = p →
      (jb : ℤ) * b + (ia : ℤ) * a + (kc : ℤ) * c = (p : ℤ) * μ → μ ≠ b →
      Descends p q n v := by
    intro jb ia kc μ hjb1 hjb2 hia1 hialt hkclt htot hmsum hμneb
    obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show jb ≤ valCount v b by omega)
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show ia ≤ valCount v a by omega)
    obtain ⟨C', hC'sub, hC'card⟩ := exists_subset_card_eq (show kc ≤ valCount v c by omega)
    let S := B' ∪ (A' ∪ C')
    have hdisAC : Disjoint A' C' := by
      rw [disjoint_left]; intro u huA huC
      have := (mem_filter.mp (hA'sub huA)).2.symm.trans (mem_filter.mp (hC'sub huC)).2; omega
    have hdisBAC : Disjoint B' (A' ∪ C') := by
      rw [disjoint_left]; intro u huB huAC
      rcases mem_union.mp huAC with hA | hC
      · have := (mem_filter.mp (hB'sub huB)).2.symm.trans (mem_filter.mp (hA'sub hA)).2; omega
      · have := (mem_filter.mp (hB'sub huB)).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
    have hScard : S.card = p := by
      rw [card_union_of_disjoint hdisBAC, card_union_of_disjoint hdisAC, hB'card, hA'card, hC'card]; omega
    have hsumS : ∑ u ∈ S, v u = (p : ℤ) * μ := by
      rw [sum_union hdisBAC, sum_union hdisAC,
          sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
          sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
          sum_eq_card_nsmul (b := c) (fun u hu => (mem_filter.mp (hC'sub hu)).2),
          hB'card, hA'card, hC'card, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      linarith
    have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
      obtain ⟨ub, hub⟩ := card_pos.mp (by rw [hB'card]; omega : 0 < B'.card)
      obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; omega : 0 < A'.card)
      refine ⟨ub, mem_union_left _ hub, ua, mem_union_right _ (mem_union_left _ hua), ?_⟩
      rw [(mem_filter.mp (hB'sub hub)).2, (mem_filter.mp (hA'sub hua)).2]; omega
    have hkeepB : p ≤ (valSet v b \ S).card := by
      have hsub : valSet v b \ B' ⊆ valSet v b \ S := by
        intro u hu
        obtain ⟨hub, hunB⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨hub, fun huS => ?_⟩
        rcases mem_union.mp huS with hB | hAC
        · exact hunB hB
        · rcases mem_union.mp hAC with hA | hC
          · have := (mem_filter.mp hub).2.symm.trans (mem_filter.mp (hA'sub hA)).2; omega
          · have := (mem_filter.mp hub).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
      have h1 : (valSet v b \ B').card = valCount v b - jb := by
        rw [card_sdiff_of_subset hB'sub, hB'card]; rfl
      exact le_trans (by omega) (card_le_card hsub)
    have hsurvA : ∃ ya ∈ valSet v a, ya ∉ S := by
      have hsub : valSet v a \ A' ⊆ valSet v a \ S := by
        intro u hu
        obtain ⟨hua, hunA⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨hua, fun huS => ?_⟩
        rcases mem_union.mp huS with hB | hAC
        · have := (mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB'sub hB)).2; omega
        · rcases mem_union.mp hAC with hA | hC
          · exact hunA hA
          · have := (mem_filter.mp hua).2.symm.trans (mem_filter.mp (hC'sub hC)).2; omega
      have hpos : 0 < (valSet v a \ S).card := by
        have h1 : (valSet v a \ A').card = valCount v a - ia := by
          rw [card_sdiff_of_subset hA'sub, hA'card]; rfl
        exact lt_of_lt_of_le (by omega) (card_le_card hsub)
      obtain ⟨ya, hya⟩ := card_pos.mp hpos
      exact ⟨ya, (mem_sdiff.mp hya).1, (mem_sdiff.mp hya).2⟩
    have hsurvC : ∃ yc ∈ valSet v c, yc ∉ S := by
      have hsub : valSet v c \ C' ⊆ valSet v c \ S := by
        intro u hu
        obtain ⟨huc, hunC⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨huc, fun huS => ?_⟩
        rcases mem_union.mp huS with hB | hAC
        · have := (mem_filter.mp huc).2.symm.trans (mem_filter.mp (hB'sub hB)).2; omega
        · rcases mem_union.mp hAC with hA | hC
          · have := (mem_filter.mp huc).2.symm.trans (mem_filter.mp (hA'sub hA)).2; omega
          · exact hunC hC
      have hpos : 0 < (valSet v c \ S).card := by
        have h1 : (valSet v c \ C').card = valCount v c - kc := by
          rw [card_sdiff_of_subset hC'sub, hC'card]; rfl
        exact lt_of_lt_of_le (by omega) (card_le_card hsub)
      obtain ⟨yc, hyc⟩ := card_pos.mp hpos
      exact ⟨yc, (mem_sdiff.mp hyc).1, (mem_sdiff.mp hyc).2⟩
    obtain ⟨ya, hya, hyaS⟩ := hsurvA
    obtain ⟨yc, hyc, hycS⟩ := hsurvC
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    apply single_pmove_inv hp hv hScard hsumS hne hkeepB hμneb
    intro r hr
    by_cases h1 : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, hyaS, (mem_sdiff.mp hyb).2, (mem_filter.mp hya).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, h1]
    · push Not at h1
      by_cases h2 : (a : ZMod r) ≠ (c : ZMod r)
      · refine ⟨ya, yc, ?_⟩
        simp [imove, hyaS, hycS, (mem_filter.mp hya).2, (mem_filter.mp hyc).2, h2]
      · push Not at h2
        exfalso
        obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 r hr
        have hall : ∀ u, (v u : ZMod r) = a := by
          intro u
          rcases honly u with h | h | h
          · rw [h]
          · rw [h, ← h1]
          · rw [h, ← h2]
        exact hu12 ((hall u₁).trans (hall u₂).symm)
  by_cases hμ₁ne : μ₁ ≠ b
  · exact build_abc_pmove 1 i₁ k₁ μ₁ (by omega) (by omega) hi₁1 (by omega) (by omega) (by omega)
      (by push_cast; linarith) hμ₁ne
  push Not at hμ₁ne
  have heq₁ : (i₁ : ℤ) * a + (k₁ : ℤ) * c = ((p - 1 : ℕ) : ℤ) * b := by
    have h1 : (i₁ : ℤ) * a + (k₁ : ℤ) * c + b = (p : ℤ) * b := by
      rw [hμ₁ne] at hμ₁; exact hμ₁
    have h2 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [h2]; linarith
  have h2i₁ne : 2 * i₁ ≠ p - 1 := by
    intro hmid
    have hik : i₁ = k₁ := by omega
    have h2b : a + c = 2 * b := by
      have h1 : (i₁ : ℤ) * (a + c) = (i₁ : ℤ) * (2 * b) := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = 2 * (i₁ : ℤ) := by omega
        rw [← hik, hp1] at heq₁
        linarith
      exact mul_left_cancel₀ (by omega : (i₁ : ℤ) ≠ 0) h1
    have hnb : (n : ℤ) * b = 0 := by
      have hn' : (n : ℤ) = 2 * (p : ℤ) + (valCount v b : ℤ) := by omega
      have hpc : (p : ℤ) * a + (p : ℤ) * c = 2 * (p : ℤ) * b := by linear_combination (p : ℤ) * h2b
      rw [hn']; linarith
    have hn0 : (n : ℤ) ≠ 0 := by omega
    exact hbv ((mul_eq_zero.mp hnb).resolve_left hn0)
  by_cases hbp2 : p + 2 ≤ valCount v b
  · let i₂ := (2 * i₁) % p
    have hi₂_ne0 : i₂ ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 * i₁ := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul.mp hdvd with h2 | hi
      · have := hp.two_le; have := Nat.le_of_dvd (by omega) h2; omega
      · have := Nat.le_of_dvd (by omega) hi; omega
    have hi₂_lt : i₂ < p - 1 := by
      have hltp : i₂ < p := Nat.mod_lt _ hp.pos
      by_contra hge
      have hi₂_eq : i₂ = p - 1 := by omega
      dsimp [i₂] at hi₂_eq
      by_cases hsmall : 2 * i₁ < p
      · rw [Nat.mod_eq_of_lt hsmall] at hi₂_eq; exact h2i₁ne hi₂_eq
      · have hmod : (2 * i₁) % p = 2 * i₁ - p := by
          conv_lhs => rw [show 2 * i₁ = p + (2 * i₁ - p) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hi₂_eq
        omega
    let k₂ := p - 2 - i₂
    have h2dvd : (p : ℤ) ∣ 2 * b + (i₂ : ℤ) * a + (k₂ : ℤ) * c := by
      let : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : (i₁ : ZMod p) * (a : ZMod p) + (k₁ : ZMod p) * (c : ZMod p) + (b : ZMod p) = 0 := by
        have := congrArg (fun z : ℤ => (z : ZMod p)) hμ₁
        simpa [k₁] using this
      have hi₂_mod : (i₂ : ZMod p) = 2 * (i₁ : ZMod p) := by
        dsimp [i₂]
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
      have hk₁_mod : (k₁ : ZMod p) = -1 - (i₁ : ZMod p) := by
        have htot : ((i₁ + k₁ + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show i₁ + k₁ + 1 = p by omega]
        rw [ZMod.natCast_self] at htot
        push_cast at htot
        linear_combination htot
      have hk₂_mod : (k₂ : ZMod p) = -2 - (i₂ : ZMod p) := by
        have htot : ((i₂ + k₂ + 2 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show i₂ + k₂ + 2 = p by omega]
        rw [ZMod.natCast_self] at htot
        push_cast at htot
        linear_combination htot
      push_cast
      rw [hk₁_mod] at h1
      rw [hk₂_mod, hi₂_mod]
      linear_combination 2 * h1
    obtain ⟨μ₂, hμ₂⟩ := h2dvd
    have hμ₂ne : μ₂ ≠ b := by
      intro hmb
      have heq₂ : (i₂ : ℤ) * (a - c) = ((p - 2 : ℕ) : ℤ) * (b - c) := by
        have h1 : 2 * b + (i₂ : ℤ) * a + (k₂ : ℤ) * c = (p : ℤ) * b := by
          rw [hmb] at hμ₂; exact hμ₂
        have h2 : (k₂ : ℤ) = (p : ℤ) - 2 - (i₂ : ℤ) := by omega
        have h3 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
        rw [h2] at h1; rw [h3]; linarith
      have heq₁' : (i₁ : ℤ) * (a - c) = ((p - 1 : ℕ) : ℤ) * (b - c) := by
        have h2 : (k₁ : ℤ) = (p : ℤ) - 1 - (i₁ : ℤ) := by omega
        have h3 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [h2] at heq₁; rw [h3] at heq₁ ⊢; linarith
      have hcross : (i₁ : ℤ) * ((p - 2 : ℕ) : ℤ) = (i₂ : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        have h1 : ((i₁ : ℤ) * ((p - 2 : ℕ) : ℤ) - (i₂ : ℤ) * ((p - 1 : ℕ) : ℤ)) * (a - c) * (b - c) = 0 := by
          linear_combination ((p - 2 : ℕ) : ℤ) * (b - c) * heq₁' - ((p - 1 : ℕ) : ℤ) * (b - c) * heq₂
        have hac : a - c ≠ 0 := by omega
        have hbc' : b - c ≠ 0 := by omega
        have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hbc')).resolve_right hac
        linarith
      have hp2z : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      have hp1z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [hp2z, hp1z] at hcross
      by_cases hsmall : 2 * i₁ < p
      · have hi₂_eq : i₂ = 2 * i₁ := Nat.mod_eq_of_lt hsmall
        have : (i₂ : ℤ) = 2 * (i₁ : ℤ) := by omega
        rw [this] at hcross
        have hmul0 : (i₁ : ℤ) * (p : ℤ) = 0 := by linarith
        have : (i₁ : ℤ) = 0 := (mul_eq_zero.mp hmul0).resolve_right (by omega)
        omega
      · have hi₂_eq : i₂ = 2 * i₁ - p := by
          dsimp [i₂]
          conv_lhs => rw [show 2 * i₁ = p + (2 * i₁ - p) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have : (i₂ : ℤ) = 2 * (i₁ : ℤ) - (p : ℤ) := by omega
        rw [this] at hcross
        have hmul0 : (p : ℤ) * ((p : ℤ) - 1 - (i₁ : ℤ)) = 0 := by linarith
        have : (p : ℤ) - 1 - (i₁ : ℤ) = 0 := (mul_eq_zero.mp hmul0).resolve_left (by omega)
        omega
    exact build_abc_pmove 2 i₂ k₂ μ₂ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by push_cast; linarith) hμ₂ne
  exact three_blocks_only_abc_3p1 hp hq op hpq hv hab hbc hbv ha (by omega) hc (by omega)
    honly hsum_abc hi₁1 hi₁2 h2i₁ne heq₁

/- Full Step 2: Three distinct p-blocks (with no halving pair). -/
lemma three_blocks_step {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hz0 : valCount v 0 < p)
    {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b) (hc : p ≤ valCount v c) :
    Descends p q n v := by
  by_cases hd1 : (p : ℤ) ∣ b - a
  · exact halving_step hp op hv (by omega) ha hb hd1
  by_cases hd2 : (p : ℤ) ∣ c - a
  · exact halving_step hp op hv (by omega) ha hc hd2
  by_cases hd3 : (p : ℤ) ∣ c - b
  · exact halving_step hp op hv (by omega) hb hc hd3
  by_cases ha' : p + 1 ≤ valCount v a
  · exact three_blocks_a_extra hp hv hab hbc hd1 hd2 hd3 ha' hb hc
  by_cases hc' : p + 1 ≤ valCount v c
  · apply descends_neg
    refine three_blocks_a_extra hp (inv_neg hv) (by omega : -c < -b) (by omega : -b < -a)
      (fun h => hd3 (by simpa [show -b - -c = c - b by ring] using h))
      (fun h => hd2 (by simpa [show -a - -c = c - a by ring] using h))
      (fun h => hd1 (by simpa [show -a - -b = b - a by ring] using h)) ?_ ?_ ?_
    · rw [valCount_neg]; exact hc'
    · rw [valCount_neg]; exact hb
    · rw [valCount_neg]; exact ha
  by_cases hex : ∃ x : Fin n, v x ≠ a ∧ v x ≠ b ∧ v x ≠ c
  · obtain ⟨x, hxa, hxb, hxc⟩ := hex
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · exact three_blocks_outside_lt hp op hv hab hbc hd1 ha hb hc hxa hxb hlt
    · apply descends_neg
      refine three_blocks_outside_lt hp op (inv_neg hv) (by omega : -c < -b) (by omega : -b < -a)
        (fun h => hd3 (by simpa [show -b - -c = c - b by ring] using h))
        ?_ ?_ ?_ (x := x) (by omega) (by omega) (by omega)
      · rw [valCount_neg]; exact hc
      · rw [valCount_neg]; exact hb
      · rw [valCount_neg]; exact ha
  · push Not at hex
    have honly : ∀ u, v u = a ∨ v u = b ∨ v u = c := fun u => by
      by_contra! h
      exact h.2.2 (hex u h.1 h.2.1)
    exact three_blocks_only_abc hp hq op hpq hn hv (fun _ => hz0) hab hbc hd1 hd2 hd3
      (by omega) (by omega) honly

/- =========================================================================
   Step 3 Helpers: mixCoeff, mixMean, mk_block_set, mk_two_block_sets,
   and two_pmove_inv.
   ========================================================================= -/

noncomputable def mixCoeff (p : ℕ) (a b x : ℤ) : ℕ :=
  (((x - b : ℤ) : ZMod p) * (((b - a : ℤ) : ZMod p))⁻¹).val

noncomputable def mixMean (p : ℕ) (a b x : ℤ) : ℤ :=
  (x + (mixCoeff p a b x : ℤ) * a + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * b) / (p : ℤ)

lemma mixCoeff_lt {p : ℕ} (hp : p.Prime) (a b x : ℤ) : mixCoeff p a b x < p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ZMod.val_lt _

lemma mixCoeff_dvd {p : ℕ} (hp : p.Prime) {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (x : ℤ) :
    (p : ℤ) ∣ x + (mixCoeff p a b x : ℤ) * a + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * b := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hba0 : ((b - a : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnd
  have hc_lt : mixCoeff p a b x < p := mixCoeff_lt hp a b x
  have hc_mod : (mixCoeff p a b x : ZMod p) = ((x - b : ℤ) : ZMod p) * (((b - a : ℤ) : ZMod p))⁻¹ := by
    unfold mixCoeff; exact ZMod.natCast_zmod_val _
  have hj_mod : ((p - 1 - mixCoeff p a b x : ℕ) : ZMod p) = -1 - (mixCoeff p a b x : ZMod p) := by
    have htot : ((mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
      rw [show mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 = p by omega]
    rw [ZMod.natCast_self] at htot
    push_cast at htot
    linear_combination htot
  push_cast
  rw [hj_mod]
  have h1 : (x : ZMod p) + (mixCoeff p a b x : ZMod p) * (a : ZMod p) +
      (-1 - (mixCoeff p a b x : ZMod p)) * (b : ZMod p) =
      ((x - b : ℤ) : ZMod p) - (mixCoeff p a b x : ZMod p) * ((b - a : ℤ) : ZMod p) := by
    push_cast; ring
  rw [h1, hc_mod, mul_assoc, inv_mul_cancel₀ hba0, mul_one, sub_self]

lemma mixMean_spec {p : ℕ} (hp : p.Prime) {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (x : ℤ) :
    (p : ℤ) * mixMean p a b x =
      x + (mixCoeff p a b x : ℤ) * a + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * b :=
  Int.mul_ediv_cancel' (mixCoeff_dvd hp hnd x)

lemma mixCoeff_unique {p : ℕ} (hp : p.Prime) {a b x : ℤ} (hnd : ¬((p : ℤ) ∣ b - a))
    {c : ℕ} (hc : c < p)
    (hdvd : (p : ℤ) ∣ x + (c : ℤ) * a + ((p - 1 - c : ℕ) : ℤ) * b) :
    c = mixCoeff p a b x := by
  let : Fact p.Prime := ⟨hp⟩
  have hba0 : ((b - a : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnd
  have h1 : ((x + (c : ℤ) * a + ((p - 1 - c : ℕ) : ℤ) * b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have h2 : ((x + (mixCoeff p a b x : ℤ) * a + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mixCoeff_dvd hp hnd x)
  have hclt' := mixCoeff_lt hp a b x
  have hj1 : ((p - 1 - c : ℕ) : ZMod p) = -1 - (c : ZMod p) := by
    have htot : ((c + (p - 1 - c) + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
      rw [show c + (p - 1 - c) + 1 = p by omega]
    rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
  have hj2 : ((p - 1 - mixCoeff p a b x : ℕ) : ZMod p) = -1 - (mixCoeff p a b x : ZMod p) := by
    have htot : ((mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
      rw [show mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 = p by omega]
    rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
  push_cast at h1 h2
  rw [hj1] at h1; rw [hj2] at h2
  have hdiff : ((c : ZMod p) - (mixCoeff p a b x : ZMod p)) * ((b - a : ℤ) : ZMod p) = 0 := by
    push_cast; linear_combination h2 - h1
  have hmod : (c : ZMod p) = (mixCoeff p a b x : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hba0)
  have hval := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hclt'] at hval

lemma mixCoeff_neg {p : ℕ} (hp : p.Prime) {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (x : ℤ) :
    mixCoeff p (-b) (-a) (-x) = p - 1 - mixCoeff p a b x := by
  have hnd' : ¬((p : ℤ) ∣ -a - -b) := fun h => hnd (by simpa [show -a - -b = b - a by ring] using h)
  have hlt := mixCoeff_lt hp a b x
  symm
  apply mixCoeff_unique hp hnd' (by omega)
  have hd := mixCoeff_dvd hp hnd x
  have hsub : p - 1 - (p - 1 - mixCoeff p a b x) = mixCoeff p a b x := by omega
  rw [hsub]
  have heq : -x + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * -b + (mixCoeff p a b x : ℤ) * -a =
      -(x + (mixCoeff p a b x : ℤ) * a + ((p - 1 - mixCoeff p a b x : ℕ) : ℤ) * b) := by ring
  rw [heq]
  exact dvd_neg.mpr hd

lemma mixMean_neg {p : ℕ} (hp : p.Prime) {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (x : ℤ) :
    mixMean p (-b) (-a) (-x) = -mixMean p a b x := by
  have hnd' : ¬((p : ℤ) ∣ -a - -b) := fun h => hnd (by simpa [show -a - -b = b - a by ring] using h)
  have h1 := mixMean_spec hp hnd' (-x)
  have h2 := mixMean_spec hp hnd x
  have hlt := mixCoeff_lt hp a b x
  rw [mixCoeff_neg hp hnd x, show p - 1 - (p - 1 - mixCoeff p a b x) = mixCoeff p a b x by omega] at h1
  have hmul : (p : ℤ) * mixMean p (-b) (-a) (-x) = (p : ℤ) * (-mixMean p a b x) := by linarith
  exact mul_left_cancel₀ (by have := hp.pos; omega) hmul

lemma mk_block_set {n : ℕ} {v : Fin n → ℤ} {a b : ℤ} (hab : a ≠ b)
    {Y : Finset (Fin n)} (hY : ∀ u ∈ Y, v u ≠ a ∧ v u ≠ b)
    {ia jb : ℕ} (hia : ia ≤ valCount v a) (hjb : jb ≤ valCount v b) :
    ∃ S : Finset (Fin n),
      S.card = Y.card + ia + jb ∧
      ∑ u ∈ S, v u = (∑ u ∈ Y, v u) + (ia : ℤ) * a + (jb : ℤ) * b ∧
      (∀ u, v u ≠ a → v u ≠ b → (u ∈ S ↔ u ∈ Y)) ∧
      (valSet v a \ S).card = valCount v a - ia ∧
      (valSet v b \ S).card = valCount v b - jb := by
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq hia
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hjb
  have hdisAB : Disjoint A' B' := by
    rw [disjoint_left]; intro u huA huB
    exact hab ((mem_filter.mp (hA'sub huA)).2.symm.trans (mem_filter.mp (hB'sub huB)).2)
  have hdisYAB : Disjoint Y (A' ∪ B') := by
    rw [disjoint_left]; intro u huY huAB
    rcases mem_union.mp huAB with hA | hB
    · exact (hY u huY).1 (mem_filter.mp (hA'sub hA)).2
    · exact (hY u huY).2 (mem_filter.mp (hB'sub hB)).2
  refine ⟨Y ∪ (A' ∪ B'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisYAB, card_union_of_disjoint hdisAB, hA'card, hB'card]; omega
  · rw [sum_union hdisYAB, sum_union hdisAB,
        sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
        sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
        hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · intro u hua hub
    simp only [mem_union]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact absurd (mem_filter.mp (hA'sub h)).2 hua
      · exact absurd (mem_filter.mp (hB'sub h)).2 hub
    · exact Or.inl
  · have heq : valSet v a \ (Y ∪ (A' ∪ B')) = valSet v a \ A' := by
      ext u; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hua, hnot⟩; exact ⟨hua, fun hA => hnot (Or.inr (Or.inl hA))⟩
      · rintro ⟨hua, hnA⟩; refine ⟨hua, ?_⟩
        rintro (hY' | hA | hB)
        · exact (hY u hY').1 (mem_filter.mp hua).2
        · exact hnA hA
        · exact hab ((mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB'sub hB)).2)
    rw [heq, card_sdiff_of_subset hA'sub, hA'card]; rfl
  · have heq : valSet v b \ (Y ∪ (A' ∪ B')) = valSet v b \ B' := by
      ext u; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hub, hnot⟩; exact ⟨hub, fun hB => hnot (Or.inr (Or.inr hB))⟩
      · rintro ⟨hub, hnB⟩; refine ⟨hub, ?_⟩
        rintro (hY' | hA | hB)
        · exact (hY u hY').2 (mem_filter.mp hub).2
        · exact hab ((mem_filter.mp (hA'sub hA)).2.symm.trans (mem_filter.mp hub).2)
        · exact hnB hB
    rw [heq, card_sdiff_of_subset hB'sub, hB'card]; rfl

lemma mk_two_block_sets {n : ℕ} {v : Fin n → ℤ} {a b : ℤ} (hab : a ≠ b)
    {Y₁ Y₂ : Finset (Fin n)} (hdisY : Disjoint Y₁ Y₂)
    (hY₁ : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b) (hY₂ : ∀ u ∈ Y₂, v u ≠ a ∧ v u ≠ b)
    {ia₁ ia₂ jb₁ jb₂ : ℕ}
    (hia : ia₁ + ia₂ ≤ valCount v a) (hjb : jb₁ + jb₂ ≤ valCount v b) :
    ∃ S₁ S₂ : Finset (Fin n),
      Disjoint S₁ S₂ ∧
      S₁.card = Y₁.card + ia₁ + jb₁ ∧
      S₂.card = Y₂.card + ia₂ + jb₂ ∧
      ∑ u ∈ S₁, v u = (∑ u ∈ Y₁, v u) + (ia₁ : ℤ) * a + (jb₁ : ℤ) * b ∧
      ∑ u ∈ S₂, v u = (∑ u ∈ Y₂, v u) + (ia₂ : ℤ) * a + (jb₂ : ℤ) * b ∧
      (∀ u, v u ≠ a → v u ≠ b → (u ∈ S₁ ↔ u ∈ Y₁) ∧ (u ∈ S₂ ↔ u ∈ Y₂)) ∧
      (valSet v a \ (S₁ ∪ S₂)).card = valCount v a - (ia₁ + ia₂) ∧
      (valSet v b \ (S₁ ∪ S₂)).card = valCount v b - (jb₁ + jb₂) := by
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := exists_subset_card_eq (show ia₁ ≤ valCount v a by omega)
  have hArem : ia₂ ≤ (valSet v a \ A₁).card := by
    rw [card_sdiff_of_subset hA₁sub, hA₁card]; change ia₂ ≤ valCount v a - ia₁; omega
  obtain ⟨A₂, hA₂sub, hA₂card⟩ := exists_subset_card_eq hArem
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := exists_subset_card_eq (show jb₁ ≤ valCount v b by omega)
  have hBrem : jb₂ ≤ (valSet v b \ B₁).card := by
    rw [card_sdiff_of_subset hB₁sub, hB₁card]; change jb₂ ≤ valCount v b - jb₁; omega
  obtain ⟨B₂, hB₂sub, hB₂card⟩ := exists_subset_card_eq hBrem
  have hA₂sub' : A₂ ⊆ valSet v a := hA₂sub.trans sdiff_subset
  have hB₂sub' : B₂ ⊆ valSet v b := hB₂sub.trans sdiff_subset
  have hdisA₁₂ : Disjoint A₁ A₂ := by
    rw [disjoint_left]; intro u hu1 hu2; exact (mem_sdiff.mp (hA₂sub hu2)).2 hu1
  have hdisB₁₂ : Disjoint B₁ B₂ := by
    rw [disjoint_left]; intro u hu1 hu2; exact (mem_sdiff.mp (hB₂sub hu2)).2 hu1
  have hdisA₁B₁ : Disjoint A₁ B₁ := by
    rw [disjoint_left]; intro u huA huB
    exact hab ((mem_filter.mp (hA₁sub huA)).2.symm.trans (mem_filter.mp (hB₁sub huB)).2)
  have hdisA₂B₂ : Disjoint A₂ B₂ := by
    rw [disjoint_left]; intro u huA huB
    exact hab ((mem_filter.mp (hA₂sub' huA)).2.symm.trans (mem_filter.mp (hB₂sub' huB)).2)
  have hdisY₁ : Disjoint Y₁ (A₁ ∪ B₁) := by
    rw [disjoint_left]; intro u huY huAB
    rcases mem_union.mp huAB with hA | hB
    · exact (hY₁ u huY).1 (mem_filter.mp (hA₁sub hA)).2
    · exact (hY₁ u huY).2 (mem_filter.mp (hB₁sub hB)).2
  have hdisY₂ : Disjoint Y₂ (A₂ ∪ B₂) := by
    rw [disjoint_left]; intro u huY huAB
    rcases mem_union.mp huAB with hA | hB
    · exact (hY₂ u huY).1 (mem_filter.mp (hA₂sub' hA)).2
    · exact (hY₂ u huY).2 (mem_filter.mp (hB₂sub' hB)).2
  let S₁ := Y₁ ∪ (A₁ ∪ B₁)
  let S₂ := Y₂ ∪ (A₂ ∪ B₂)
  refine ⟨S₁, S₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; intro u hu1 hu2
    rcases mem_union.mp hu1 with h1 | h1
    · rcases mem_union.mp hu2 with h2 | h2
      · exact disjoint_left.mp hdisY h1 h2
      · rcases mem_union.mp h2 with hA | hB
        · exact (hY₁ u h1).1 (mem_filter.mp (hA₂sub' hA)).2
        · exact (hY₁ u h1).2 (mem_filter.mp (hB₂sub' hB)).2
    · rcases mem_union.mp h1 with hA1 | hB1
      · rcases mem_union.mp hu2 with h2 | h2
        · exact (hY₂ u h2).1 (mem_filter.mp (hA₁sub hA1)).2
        · rcases mem_union.mp h2 with hA2 | hB2
          · exact disjoint_left.mp hdisA₁₂ hA1 hA2
          · exact hab ((mem_filter.mp (hA₁sub hA1)).2.symm.trans (mem_filter.mp (hB₂sub' hB2)).2)
      · rcases mem_union.mp hu2 with h2 | h2
        · exact (hY₂ u h2).2 (mem_filter.mp (hB₁sub hB1)).2
        · rcases mem_union.mp h2 with hA2 | hB2
          · exact hab ((mem_filter.mp (hA₂sub' hA2)).2.symm.trans (mem_filter.mp (hB₁sub hB1)).2)
          · exact disjoint_left.mp hdisB₁₂ hB1 hB2
  · rw [card_union_of_disjoint hdisY₁, card_union_of_disjoint hdisA₁B₁, hA₁card, hB₁card]; omega
  · rw [card_union_of_disjoint hdisY₂, card_union_of_disjoint hdisA₂B₂, hA₂card, hB₂card]; omega
  · rw [sum_union hdisY₁, sum_union hdisA₁B₁,
        sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA₁sub hu)).2),
        sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB₁sub hu)).2),
        hA₁card, hB₁card, nsmul_eq_mul, nsmul_eq_mul]; ring
  · rw [sum_union hdisY₂, sum_union hdisA₂B₂,
        sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA₂sub' hu)).2),
        sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB₂sub' hu)).2),
        hA₂card, hB₂card, nsmul_eq_mul, nsmul_eq_mul]; ring
  · intro u hua hub
    constructor
    · simp only [S₁, mem_union]
      constructor
      · rintro (h | h | h)
        · exact h
        · exact absurd (mem_filter.mp (hA₁sub h)).2 hua
        · exact absurd (mem_filter.mp (hB₁sub h)).2 hub
      · exact Or.inl
    · simp only [S₂, mem_union]
      constructor
      · rintro (h | h | h)
        · exact h
        · exact absurd (mem_filter.mp (hA₂sub' h)).2 hua
        · exact absurd (mem_filter.mp (hB₂sub' h)).2 hub
      · exact Or.inl
  · have heq : valSet v a \ (S₁ ∪ S₂) = valSet v a \ (A₁ ∪ A₂) := by
      ext u; simp only [S₁, S₂, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hua, hnot⟩
        exact ⟨hua, fun hA => hnot (hA.elim (fun h => Or.inl (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inl h))))⟩
      · rintro ⟨hua, hnA⟩; refine ⟨hua, ?_⟩
        rintro ((hY | hA | hB) | (hY | hA | hB))
        · exact (hY₁ u hY).1 (mem_filter.mp hua).2
        · exact hnA (Or.inl hA)
        · exact hab ((mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB₁sub hB)).2)
        · exact (hY₂ u hY).1 (mem_filter.mp hua).2
        · exact hnA (Or.inr hA)
        · exact hab ((mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB₂sub' hB)).2)
    rw [heq, card_sdiff_of_subset (union_subset hA₁sub hA₂sub'),
        card_union_of_disjoint hdisA₁₂, hA₁card, hA₂card]; rfl
  · have heq : valSet v b \ (S₁ ∪ S₂) = valSet v b \ (B₁ ∪ B₂) := by
      ext u; simp only [S₁, S₂, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hub, hnot⟩
        exact ⟨hub, fun hB => hnot (hB.elim (fun h => Or.inl (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inr (Or.inr h))))⟩
      · rintro ⟨hub, hnB⟩; refine ⟨hub, ?_⟩
        rintro ((hY | hA | hB) | (hY | hA | hB))
        · exact (hY₁ u hY).2 (mem_filter.mp hub).2
        · exact hab ((mem_filter.mp (hA₁sub hA)).2.symm.trans (mem_filter.mp hub).2)
        · exact hnB (Or.inl hB)
        · exact (hY₂ u hY).2 (mem_filter.mp hub).2
        · exact hab ((mem_filter.mp (hA₂sub' hA)).2.symm.trans (mem_filter.mp hub).2)
        · exact hnB (Or.inr hB)
    rw [heq, card_sdiff_of_subset (union_subset hB₁sub hB₂sub'),
        card_union_of_disjoint hdisB₁₂, hB₁card, hB₂card]; rfl

lemma two_pmove_inv {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ} (hv : Inv p q n v)
    {S₁ S₂ : Finset (Fin n)} {μ₁ μ₂ : ℤ}
    (hdis : Disjoint S₁ S₂)
    (hS₁ : S₁.card = p) (hS₂ : S₂.card = p)
    (hsum₁ : ∑ u ∈ S₁, v u = (p : ℤ) * μ₁)
    (hsum₂ : ∑ u ∈ S₂, v u = (p : ℤ) * μ₂)
    (hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w)
    (hμne : μ₁ ≠ μ₂)
    (hsep : ∀ r ∈ FSet p q n, ∃ i j : Fin n,
      ((imove S₂ (imove S₁ v μ₁) μ₂) i : ZMod r) ≠ (imove S₂ (imove S₁ v μ₁) μ₂) j) :
    Descends p q n v := by
  right
  let w₁ := imove S₁ v μ₁
  let w₂ := imove S₂ w₁ μ₂
  have hsum₁' : ∑ u ∈ S₁, v u = (S₁.card : ℤ) * μ₁ := by rw [hS₁]; exact hsum₁
  have hsum₂' : ∑ u ∈ S₂, w₁ u = (S₂.card : ℤ) * μ₂ := by
    have heq : ∑ u ∈ S₂, w₁ u = ∑ u ∈ S₂, v u :=
      sum_congr rfl fun u hu => by simp [w₁, imove, disjoint_left.mp hdis.symm hu]
    rw [heq, hS₂]; exact hsum₂
  have hstep1 : Step p q (fun i => (v i : ℚ)) (fun i => (w₁ i : ℚ)) :=
    imove_step (Or.inl hS₁) (by rw [hS₁]; exact hp.pos) hsum₁'
  have hstep2 : Step p q (fun i => (w₁ i : ℚ)) (fun i => (w₂ i : ℚ)) :=
    imove_step (Or.inl hS₂) (by rw [hS₂]; exact hp.pos) hsum₂'
  refine ⟨w₂, (Relation.ReflTransGen.single hstep1).tail hstep2,
    ⟨by rw [imove_sum hsum₂', imove_sum hsum₁', hv.1], hsep, μ₁, μ₂, hμne, ?_, ?_⟩,
    lt_of_le_of_lt (imove_energy_le hsum₂') (imove_energy_lt_of_ne hsum₁' hne₁)⟩
  · apply le_trans (by omega : p ≤ S₁.card)
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, by simp [w₂, w₁, imove, disjoint_left.mp hdis hu, hu]⟩
  · exact le_trans (by omega : p ≤ S₂.card) valCount_imove_ge_self

/- Helper: any p-set S containing at least one element of X is non-constant when h2blocks holds. -/
lemma pset_nonconst_of_mem_X {p n : ℕ} {v : Fin n → ℤ} {a b : ℤ}
    (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    {S : Finset (Fin n)} (hScard : S.card = p)
    {x : Fin n} (hxS : x ∈ S) (hxa : v x ≠ a) (hxb : v x ≠ b) :
    ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
  by_contra! hall
  have hsub : S ⊆ valSet v (v x) := fun u hu => mem_filter.mpr ⟨mem_univ _, hall u hu x hxS⟩
  have hle : p ≤ valCount v (v x) := hScard ▸ card_le_card hsub
  have hlt := h2blocks (v x) hxa hxb
  omega

/- =========================================================================
   Step 3.0: X = ∅ (all entries in {a, b}).
   ========================================================================= -/
lemma two_blocks_X_empty {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = 1)
    {a b : ℤ} (hab : a < b) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0)
    (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (honly : ∀ u : Fin n, v u = a ∨ v u = b) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hdisAB : Disjoint (valSet v a) (valSet v b) := by
    rw [disjoint_left]; intro u huA huB
    have := (mem_filter.mp huA).2.symm.trans (mem_filter.mp huB).2; omega
  have hunion : valSet v a ∪ valSet v b = Finset.univ := by
    ext u; simp only [valSet, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact honly u
  have hpart : valCount v a + valCount v b = n := by
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisAB, card_univ, Fintype.card_fin] at hcard; exact hcard
  have hsum_ab : (valCount v a : ℤ) * a + (valCount v b : ℤ) * b = 0 := by
    have h0 := hv.1
    rw [← hunion, sum_union hdisAB,
        sum_eq_card_nsmul (s := valSet v a) (b := a) (fun u hu => (mem_filter.mp hu).2),
        sum_eq_card_nsmul (s := valSet v b) (b := b) (fun u hu => (mem_filter.mp hu).2),
        nsmul_eq_mul, nsmul_eq_mul] at h0
    exact h0
  have ha_neg : a < 0 := by nlinarith
  have hb_pos : 0 < b := by nlinarith
  have hcop_ab : Nat.Coprime a.natAbs b.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd a.natAbs b.natAbs ∣ Finset.univ.gcd (fun i => (v i).natAbs) := by
      apply Finset.dvd_gcd
      intro u _
      rcases honly u with h | h
      · rw [h]; exact Nat.gcd_dvd_left _ _
      · rw [h]; exact Nat.gcd_dvd_right _ _
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  have heq_nat : valCount v a * a.natAbs = valCount v b * b.natAbs := by
    have h1 : (valCount v a : ℤ) * (-a) = (valCount v b : ℤ) * b := by linarith
    have h2 := congrArg Int.natAbs h1
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h2
    exact h2
  have hb_dvd_ca : b.natAbs ∣ valCount v a :=
    hcop_ab.symm.dvd_of_dvd_mul_right ⟨valCount v b, by linarith⟩
  obtain ⟨g, hg_a⟩ := hb_dvd_ca
  have hg_b : valCount v b = a.natAbs * g := by
    have h1 : b.natAbs * (valCount v b) = b.natAbs * (a.natAbs * g) := by
      rw [mul_comm, ← heq_nat, hg_a]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b.natAbs) h1
  have hd_nat : (b - a).natAbs = b.natAbs + a.natAbs := by omega
  have hdn : (b - a).natAbs ∣ n := ⟨g, by rw [← hpart, hg_a, hg_b, hd_nat]; ring⟩
  have hba_ge2 : 2 ≤ (b - a).natAbs := by omega
  have hall_q : ∀ r : ℕ, r.Prime → r ∣ (b - a).natAbs → r = q := by
    intro r hrp hrd
    by_contra hrneq
    have hrnep : r ≠ p := by
      intro rfl
      exact hnd (Int.natCast_dvd.mpr hrd)
    have hrF : r ∈ FSet p q n :=
      mem_erase.mpr ⟨hrneq, mem_erase.mpr ⟨hrnep, Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd hdn, by omega⟩⟩⟩
    obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 r hrF
    have hab_z : (b : ZMod r) = a := by
      apply sub_eq_zero.mp; rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hrd)
    have hall : ∀ u, (v u : ZMod r) = a := fun u => by
      rcases honly u with h | h
      · rw [h]
      · rw [h, hab_z]
    exact hu12 ((hall u₁).trans (hall u₂).symm)
  have hq_dvd_ba : q ∣ (b - a).natAbs := by
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (by omega : (b - a).natAbs ≠ 1)
    rwa [← hall_q r hrp hrd]
  by_cases hba_eq : (b - a).natAbs = q
  · left
    have hg1 : 1 ≤ g := by nlinarith
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show b.natAbs ≤ valCount v a by nlinarith)
    obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show a.natAbs ≤ valCount v b by nlinarith)
    have hdis' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hdisAB
    have hcard : (A' ∪ B').card = q := by
      rw [card_union_of_disjoint hdis', hA'card, hB'card]; omega
    apply reachZero_of_zero_sum (Or.inr hcard)
    rw [sum_union hdis',
        sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
        sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
        hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
    have ha_cast : (a.natAbs : ℤ) = -a := by omega
    have hb_cast : (b.natAbs : ℤ) = b := by omega
    rw [ha_cast, hb_cast]; ring
  · have hq2_dvd : q ^ 2 ∣ (b - a).natAbs := by
      obtain ⟨k, hk⟩ := hq_dvd_ba
      have hk_ne1 : k ≠ 1 := by intro h1; rw [h1, mul_one] at hk; exact hba_eq hk
      obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd hk_ne1
      have hrq : r = q := hall_q r hrp (dvd_trans hrk ⟨q, by linarith⟩)
      rw [hrq] at hrk
      obtain ⟨m, hm⟩ := hrk
      exact ⟨m, by rw [hk, hm]; ring⟩
    have hq2_le : q ^ 2 ≤ n := Nat.le_of_dvd (by omega) (dvd_trans hq2_dvd hdn)
    have hq_ba_z : (q : ℤ) ∣ b - a := Int.natCast_dvd.mpr hq_dvd_ba
    have hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ (b : ZMod r) := by
      intro r hr heq
      obtain ⟨hrp, _, _, hrneq⟩ := mem_FSet_props hr
      have hd : (r : ℤ) ∣ b - a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr heq.symm)
      exact hrneq (hall_q r hrp (Int.natCast_dvd.mp hd))
    -- Helper when valCount v b ≥ p + q - 1
    have do_qmove_b : p + q - 1 ≤ valCount v b → Descends p q n v := by
      intro hbig
      right
      obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show 1 ≤ valCount v a by omega)
      obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show q - 1 ≤ valCount v b by omega)
      have hdis' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hdisAB
      let S := A' ∪ B'
      have hScard : S.card = q := by
        rw [card_union_of_disjoint hdis', hA'card, hB'card]; omega
      obtain ⟨k, hk⟩ := hq_ba_z
      let μ : ℤ := b - k
      have hsumS : ∑ u ∈ S, v u = (S.card : ℤ) * μ := by
        rw [hScard, sum_union hdis',
            sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
            sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
            hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by have := hq.two_le; omega
        rw [hq1]; dsimp [μ]; linarith
      have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
        obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; omega : 0 < A'.card)
        obtain ⟨ub, hub⟩ := card_pos.mp (by rw [hB'card]; have := hq.two_le; omega : 0 < B'.card)
        refine ⟨ua, mem_union_left _ hua, ub, mem_union_right _ hub, ?_⟩
        rw [(mem_filter.mp (hA'sub hua)).2, (mem_filter.mp (hB'sub hub)).2]; omega
      have hμne : μ ≠ b := by
        intro heq
        have hk0 : k = 0 := by dsimp [μ] at heq; linarith
        rw [hk0, mul_zero] at hk; omega
      have hArem : (valSet v a \ S).card = valCount v a - 1 := by
        have heq : valSet v a \ S = valSet v a \ A' := by
          ext u; simp only [S, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hua, hnot⟩; exact ⟨hua, fun h => hnot (Or.inl h)⟩
          · rintro ⟨hua, hnA⟩; refine ⟨hua, ?_⟩
            rintro (hA | hB)
            · exact hnA hA
            · exact absurd ((mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB'sub hB)).2) (by omega)
        rw [heq, card_sdiff_of_subset hA'sub, hA'card]; rfl
      have hBrem : (valSet v b \ S).card = valCount v b - (q - 1) := by
        have heq : valSet v b \ S = valSet v b \ B' := by
          ext u; simp only [S, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hub, hnot⟩; exact ⟨hub, fun h => hnot (Or.inr h)⟩
          · rintro ⟨hub, hnB⟩; refine ⟨hub, ?_⟩
            rintro (hA | hB)
            · exact absurd ((mem_filter.mp (hA'sub hA)).2.symm.trans (mem_filter.mp hub).2) (by omega)
            · exact hnB hB
        rw [heq, card_sdiff_of_subset hB'sub, hB'card]; rfl
      obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
      obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
      refine ⟨imove S v μ,
        Relation.ReflTransGen.single (imove_step (Or.inr hScard) (by rw [hScard]; exact hq.pos) hsumS),
        ⟨by rw [imove_sum hsumS, hv.1], ?_, μ, b, hμne, ?_, ?_⟩,
        imove_energy_lt_of_ne hsumS hne⟩
      · intro r hr
        refine ⟨ya, yb, ?_⟩
        simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
              (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, hF_ne r hr]
      · exact le_trans (by omega : p ≤ S.card) valCount_imove_ge_self
      · exact le_trans (by omega : p ≤ (valSet v b \ S).card) valCount_imove_ge_sdiff
    have hbig_ab : p + q - 1 ≤ valCount v b ∨ p + q - 1 ≤ valCount v a := by
      have hq4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
      have hq5 : 5 ≤ q := by omega
      have h2pq : 2 * (p + q - 1) ≤ q ^ 2 := by
        rw [sq]
        have h1 : 2 * p + 2 * q ≤ q * q + 2 := by
          have : 5 * q ≤ q * q := Nat.mul_le_mul_right q hq5
          omega
        omega
      omega
    rcases hbig_ab with hbigb | hbiga
    · exact do_qmove_b hbigb
    · right
      obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show q - 1 ≤ valCount v a by omega)
      obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq (show 1 ≤ valCount v b by omega)
      have hdis' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hdisAB
      let S := A' ∪ B'
      have hScard : S.card = q := by
        rw [card_union_of_disjoint hdis', hA'card, hB'card]; omega
      obtain ⟨k, hk⟩ := hq_ba_z
      let μ : ℤ := a + k
      have hsumS : ∑ u ∈ S, v u = (S.card : ℤ) * μ := by
        rw [hScard, sum_union hdis',
            sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA'sub hu)).2),
            sum_eq_card_nsmul (b := b) (fun u hu => (mem_filter.mp (hB'sub hu)).2),
            hA'card, hB'card, nsmul_eq_mul, nsmul_eq_mul]
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by have := hq.two_le; omega
        rw [hq1]; dsimp [μ]; linarith
      have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
        obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; have := hq.two_le; omega : 0 < A'.card)
        obtain ⟨ub, hub⟩ := card_pos.mp (by rw [hB'card]; omega : 0 < B'.card)
        refine ⟨ua, mem_union_left _ hua, ub, mem_union_right _ hub, ?_⟩
        rw [(mem_filter.mp (hA'sub hua)).2, (mem_filter.mp (hB'sub hub)).2]; omega
      have hμne : μ ≠ a := by
        intro heq
        have hk0 : k = 0 := by dsimp [μ] at heq; linarith
        rw [hk0, mul_zero] at hk; omega
      have hArem : (valSet v a \ S).card = valCount v a - (q - 1) := by
        have heq : valSet v a \ S = valSet v a \ A' := by
          ext u; simp only [S, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hua, hnot⟩; exact ⟨hua, fun h => hnot (Or.inl h)⟩
          · rintro ⟨hua, hnA⟩; refine ⟨hua, ?_⟩
            rintro (hA | hB)
            · exact hnA hA
            · exact absurd ((mem_filter.mp hua).2.symm.trans (mem_filter.mp (hB'sub hB)).2) (by omega)
        rw [heq, card_sdiff_of_subset hA'sub, hA'card]; rfl
      have hBrem : (valSet v b \ S).card = valCount v b - 1 := by
        have heq : valSet v b \ S = valSet v b \ B' := by
          ext u; simp only [S, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hub, hnot⟩; exact ⟨hub, fun h => hnot (Or.inr h)⟩
          · rintro ⟨hub, hnB⟩; refine ⟨hub, ?_⟩
            rintro (hA | hB)
            · exact absurd ((mem_filter.mp (hA'sub hA)).2.symm.trans (mem_filter.mp hub).2) (by omega)
            · exact hnB hB
        rw [heq, card_sdiff_of_subset hB'sub, hB'card]; rfl
      obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
      obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
      refine ⟨imove S v μ,
        Relation.ReflTransGen.single (imove_step (Or.inr hScard) (by rw [hScard]; exact hq.pos) hsumS),
        ⟨by rw [imove_sum hsumS, hv.1], ?_, μ, a, hμne, ?_, ?_⟩,
        imove_energy_lt_of_ne hsumS hne⟩
      · intro r hr
        refine ⟨ya, yb, ?_⟩
        simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
              (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, hF_ne r hr]
      · exact le_trans (by omega : p ≤ S.card) valCount_imove_ge_self
      · exact le_trans (by omega : p ≤ (valSet v a \ S).card) valCount_imove_ge_sdiff

/- =========================================================================
   Step 3.1: Single-element move S(x) for x ∈ X.
   ========================================================================= -/
lemma two_blocks_single_a {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (hab : a ≠ b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    {x : Fin n} (hxa : v x ≠ a) (hxb : v x ≠ b)
    (hc_le : mixCoeff p a b (v x) ≤ valCount v a - p)
    (hμne : mixMean p a b (v x) ≠ a) :
    Descends p q n v := by
  let c := mixCoeff p a b (v x)
  let j := p - 1 - c
  let μ := mixMean p a b (v x)
  have hclt : c < p := mixCoeff_lt hp a b (v x)
  have hY : ∀ u ∈ ({x} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := by
    intro u hu; rw [mem_singleton.mp hu]; exact ⟨hxa, hxb⟩
  obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
    mk_block_set hab hY (show c ≤ valCount v a by omega) (show j ≤ valCount v b by omega)
  have hScard' : S.card = p := by rw [hScard, card_singleton]; omega
  have hsumS' : ∑ u ∈ S, v u = (p : ℤ) * μ := by
    rw [hsumS, sum_singleton]; exact (mixMean_spec hp hnd (v x)).symm
  have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w := by
    have hxS : x ∈ S := (hSX x hxa hxb).mpr (mem_singleton_self x)
    by_contra! hall
    have hsub : S ⊆ valSet v (v x) := fun u hu => mem_filter.mpr ⟨mem_univ _, hall u hu x hxS⟩
    have hsum_const : ∑ u ∈ S, v u = (S.card : ℤ) * v x := by
      rw [sum_eq_card_nsmul (b := v x) (fun u hu => hall u hu x hxS), nsmul_eq_mul]
    rw [hScard'] at hsum_const
    -- Actually c + j = p - 1 ≥ 1 so at least one a or b is in S!
    have hpos : 0 < c ∨ 0 < j := by have := hp.two_le; omega
    rcases hpos with hcpos | hjpos
    · have hnot : (valSet v a \ S).card < valCount v a := by omega
      have hne_inter : ∃ u ∈ valSet v a, u ∈ S := by
        by_contra! hdis
        have : valSet v a \ S = valSet v a := sdiff_eq_left.mpr (disjoint_left.mpr hdis)
        rw [this] at hnot; exact lt_irrefl _ hnot
      obtain ⟨u, hua, huS⟩ := hne_inter
      exact hxa ((hall u huS x hxS).symm.trans (mem_filter.mp hua).2)
    · have hnot : (valSet v b \ S).card < valCount v b := by omega
      have hne_inter : ∃ u ∈ valSet v b, u ∈ S := by
        by_contra! hdis
        have : valSet v b \ S = valSet v b := sdiff_eq_left.mpr (disjoint_left.mpr hdis)
        rw [this] at hnot; exact lt_irrefl _ hnot
      obtain ⟨u, hub, huS⟩ := hne_inter
      exact hxb ((hall u huS x hxS).symm.trans (mem_filter.mp hub).2)
  obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
  obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
  apply single_pmove_inv hp hv hScard' hsumS' hne (by omega : p ≤ (valSet v a \ S).card) hμne
  intro r hr
  by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
  · refine ⟨ya, yb, ?_⟩
    simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
          (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
  · push Not at habr
    obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
    let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
    have h2bad : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := one_lt_card.mp (by omega : 1 < Bad.card)
    have hex : ∃ u ∈ Bad, u ≠ x := by
      by_cases h1 : u₁ = x
      · exact ⟨u₂, hu₂, fun h => hne12 (h1.trans h.symm)⟩
      · exact ⟨u₁, hu₁, h1⟩
    obtain ⟨u, huBad, hux⟩ := hex
    have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
    have hua : v u ≠ a := fun h => hu_ne (by rw [h])
    have hub : v u ≠ b := fun h => hu_ne (by rw [h, ← habr])
    have huS : u ∉ S := fun hmem => hux (mem_singleton.mp ((hSX u hua hub).mp hmem))
    refine ⟨u, ya, ?_⟩
    simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu_ne]

lemma two_blocks_single_b {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (hab : a ≠ b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    {x : Fin n} (hxa : v x ≠ a) (hxb : v x ≠ b)
    (hj_le : p - 1 - mixCoeff p a b (v x) ≤ valCount v b - p)
    (hμne : mixMean p a b (v x) ≠ b) :
    Descends p q n v := by
  apply descends_neg
  have hnd' : ¬((p : ℤ) ∣ -a - -b) := fun h => hnd (by simpa [show -a - -b = b - a by ring] using h)
  refine two_blocks_single_a hp (inv_neg hv) (by omega : -b ≠ -a) hnd'
    (by rw [valCount_neg]; exact hb) (by rw [valCount_neg]; exact ha)
    (x := x) (by omega) (by omega) ?_ ?_
  · rw [mixCoeff_neg hp hnd (v x), valCount_neg]; exact hj_le
  · rw [mixMean_neg hp hnd (v x)]; omega

lemma mixMean_ne_mod_of_Fbad {p q n r : ℕ} (hp : p.Prime) (_hr : r ∈ FSet p q n)
    {a b x : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (habr : (a : ZMod r) = (b : ZMod r))
    (hxr : (x : ZMod r) ≠ (a : ZMod r)) :
    (mixMean p a b x : ZMod r) ≠ (a : ZMod r) := by
  intro heq
  have hspec := mixMean_spec hp hnd x
  have hclt := mixCoeff_lt hp a b x
  have hmod := congrArg (fun z : ℤ => (z : ZMod r)) hspec
  push_cast at hmod
  rw [heq, ← habr] at hmod
  have hsum_c : (mixCoeff p a b x : ZMod r) + ((p - 1 - mixCoeff p a b x : ℕ) : ZMod r) = (p : ZMod r) - 1 := by
    have h1 : ((mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 : ℕ) : ZMod r) = (p : ZMod r) := by
      rw [show mixCoeff p a b x + (p - 1 - mixCoeff p a b x) + 1 = p by omega]
    push_cast at h1; linear_combination h1
  apply hxr
  linear_combination -(hmod + hsum_c * (a : ZMod r))

/- =========================================================================
   Step 3.2: Branch I — all x ∈ X satisfy mixMean p a b (v x) ∈ {a, b}.
   ========================================================================= -/
lemma two_blocks_q_congruent {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (hab : a < b) (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hq_all : ∀ u : Fin n, (q : ℤ) ∣ v u - a)
    (hqn : q ∣ n)
    (hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ (b : ZMod r))
    {x₀ : Fin n} (hx₀a : v x₀ ≠ a) (hx₀b : v x₀ ≠ b) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hq4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
  have hq5 : 5 ≤ q := by omega
  obtain ⟨k, hk⟩ := hqn
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  by_cases hk_eq : k = 1
  · left
    have hnq : n = q := by rw [hk, hk_eq, mul_one]
    apply reachZero_of_zero_sum (S := Finset.univ) (Or.inr (by rw [card_univ, Fintype.card_fin, hnq]))
    exact hv.1
  have h2q_le : 2 * q ≤ n := by
    have hk2 : 2 ≤ k := by omega
    rw [hk]; exact Nat.mul_le_mul_left q hk2 |> fun h => by linarith
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := exists_subset_card_eq ha
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < valCount v b)
  have hb₀A₀ : b₀ ∉ A₀ := fun h => by
    have := (mem_filter.mp (hA₀sub h)).2.symm.trans (mem_filter.mp hb₀).2; omega
  let P := insert b₀ A₀
  have hPcard : P.card = p + 1 := by rw [card_insert_of_notMem hb₀A₀, hA₀card]
  let R := Pᶜ
  have hRcard : R.card = n - (p + 1) := by rw [card_compl, Fintype.card_fin, hPcard]
  have hx₀R : x₀ ∈ R := by
    rw [mem_compl]; intro hmem
    rcases mem_insert.mp hmem with rfl | hA
    · exact hx₀b (mem_filter.mp hb₀).2
    · exact hx₀a (mem_filter.mp (hA₀sub hA)).2
  have hb_rem : 1 ≤ (valSet v b \ {b₀}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hb₀), card_singleton]; change 1 ≤ valCount v b - 1; omega
  obtain ⟨b₁, hb₁⟩ := card_pos.mp hb_rem
  have hb₁_val : v b₁ = b := (mem_filter.mp (mem_sdiff.mp hb₁).1).2
  have hb₁_ne : b₁ ≠ b₀ := fun h => (mem_sdiff.mp hb₁).2 (mem_singleton.mpr h)
  have hb₁R : b₁ ∈ R := by
    rw [mem_compl]; intro hmem
    rcases mem_insert.mp hmem with h | hA
    · exact hb₁_ne h
    · have := (mem_filter.mp (hA₀sub hA)).2; omega
  have hx₀b₁ : x₀ ≠ b₁ := fun h => hx₀b (h ▸ hb₁_val)
  let R' := (R.erase x₀).erase b₁
  have hR'card : R'.card = R.card - 2 := by
    have hb₁_in : b₁ ∈ R.erase x₀ := mem_erase.mpr ⟨hx₀b₁.symm, hb₁R⟩
    rw [card_erase_of_mem hb₁_in, card_erase_of_mem hx₀R]; omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show q - 1 ≤ R'.card by omega)
  have hx₀T : x₀ ∉ T := fun h => (mem_erase.mp (mem_erase.mp (hTsub h)).2).1 rfl
  have hb₁T : b₁ ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  have hdisT_P : Disjoint T P := by
    rw [disjoint_left]; intro u huT huP
    have huR : u ∈ R := (mem_erase.mp (mem_erase.mp (hTsub huT)).2).2
    exact (mem_compl.mp huR) huP
  -- Helper: any q-subset S has sum divisible by q
  have hq_dvd_sum : ∀ S : Finset (Fin n), S.card = q → (q : ℤ) ∣ ∑ u ∈ S, v u := by
    intro S hSc
    have h1 : ∑ u ∈ S, v u = (q : ℤ) * a + ∑ u ∈ S, (v u - a) := by
      rw [sum_sub_distrib, sum_const, hSc, nsmul_eq_mul]; ring
    rw [h1]
    exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun u _ => hq_all u)
  -- Helper: q-move on S disjoint from P, non-constant, with mean ≠ a
  have win_on_R : ∀ S : Finset (Fin n), S.card = q → Disjoint S P →
      (∃ u ∈ S, ∃ w ∈ S, v u ≠ v w) → ∑ u ∈ S, v u ≠ (q : ℤ) * a → Descends p q n v := by
    intro S hSc hdisSP hne hsum_ne
    right
    obtain ⟨μ, hμ⟩ := hq_dvd_sum S hSc
    have hμne : μ ≠ a := fun h => hsum_ne (by rw [hμ, h])
    have hsumS : ∑ u ∈ S, v u = (S.card : ℤ) * μ := by rw [hSc]; exact hμ
    have hA₀dis : Disjoint A₀ S := by
      rw [disjoint_left]; intro u huA huS
      exact disjoint_left.mp hdisSP huS (mem_insert_of_mem huA)
    have hb₀S : b₀ ∉ S := fun h => disjoint_left.mp hdisSP h (mem_insert_self _ _)
    obtain ⟨ya, hya⟩ := card_pos.mp (by rw [hA₀card]; omega : 0 < A₀.card)
    have hyaS : ya ∉ S := disjoint_left.mp hA₀dis hya
    refine ⟨imove S v μ,
      Relation.ReflTransGen.single (imove_step (Or.inr hSc) (by rw [hSc]; exact hq.pos) hsumS),
      ⟨by rw [imove_sum hsumS, hv.1], ?_, μ, a, hμne, ?_, ?_⟩,
      imove_energy_lt_of_ne hsumS hne⟩
    · intro r hr
      refine ⟨ya, b₀, ?_⟩
      simp [imove, hyaS, hb₀S, (mem_filter.mp (hA₀sub hya)).2, (mem_filter.mp hb₀).2, hF_ne r hr]
    · exact le_trans (by omega : p ≤ S.card) valCount_imove_ge_self
    · have hsub : A₀ ⊆ valSet v a \ S := fun u hu =>
        mem_sdiff.mpr ⟨hA₀sub hu, disjoint_left.mp hA₀dis hu⟩
      exact le_trans (by rw [hA₀card]) (le_trans (card_le_card hsub) valCount_imove_ge_sdiff)
  let S₁ := insert x₀ T
  let S₂ := insert b₁ T
  have hS₁card : S₁.card = q := by rw [card_insert_of_notMem hx₀T, hTcard]; omega
  have hS₂card : S₂.card = q := by rw [card_insert_of_notMem hb₁T, hTcard]; omega
  have hdisS₁P : Disjoint S₁ P := by
    rw [disjoint_insert_left]; exact ⟨mem_compl.mp hx₀R, hdisT_P⟩
  have hdisS₂P : Disjoint S₂ P := by
    rw [disjoint_insert_left]; exact ⟨mem_compl.mp hb₁R, hdisT_P⟩
  have hsum_diff : ∑ u ∈ S₁, v u ≠ ∑ u ∈ S₂, v u := by
    rw [sum_insert hx₀T, sum_insert hb₁T, hb₁_val]; intro h; apply hx₀b; linarith
  by_cases hT_all_b : ∀ u ∈ T, v u = b
  · -- S₁ is non-constant (v x₀ ≠ b and T ≠ ∅)
    have hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w := by
      obtain ⟨t₀, ht₀⟩ := card_pos.mp (by rw [hTcard]; omega : 0 < T.card)
      exact ⟨x₀, mem_insert_self _ _, t₀, mem_insert_of_mem ht₀, by rw [hT_all_b t₀ ht₀]; exact hx₀b⟩
    by_cases h1ne : ∑ u ∈ S₁, v u ≠ (q : ℤ) * a
    · exact win_on_R S₁ hS₁card hdisS₁P hne₁ h1ne
    · push Not at h1ne
      -- v x₀ + (q - 1) * b = q * a; take S₃ = {x₀} ∪ A' (p - 1 of A₀) ∪ T' (q - p of T)!
      have hx₀_eq : v x₀ + ((q - 1 : ℕ) : ℤ) * b = (q : ℤ) * a := by
        rw [sum_insert hx₀T, sum_eq_card_nsmul (b := b) hT_all_b, hTcard, nsmul_eq_mul] at h1ne
        exact h1ne
      obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show p - 1 ≤ A₀.card by omega)
      obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq (show q - p ≤ T.card by omega)
      let S₃ := insert x₀ (A' ∪ T')
      have hdisAT : Disjoint A' T' := by
        rw [disjoint_left]; intro u huA huT
        exact disjoint_left.mp hdisT_P (hT'sub huT) (mem_insert_of_mem (hA'sub huA))
      have hx₀_not : x₀ ∉ A' ∪ T' := by
        intro hmem; rcases mem_union.mp hmem with hA | hT
        · exact hx₀a (mem_filter.mp (hA₀sub (hA'sub hA))).2
        · exact hx₀T (hT'sub hT)
      have hS₃card : S₃.card = q := by
        rw [card_insert_of_notMem hx₀_not, card_union_of_disjoint hdisAT, hA'card, hT'card]; omega
      obtain ⟨μ₃, hμ₃⟩ := hq_dvd_sum S₃ hS₃card
      have hsumS₃ : ∑ u ∈ S₃, v u = (S₃.card : ℤ) * μ₃ := by rw [hS₃card]; exact hμ₃
      have hsum_val : ∑ u ∈ S₃, v u = v x₀ + ((p - 1 : ℕ) : ℤ) * a + ((q - p : ℕ) : ℤ) * b := by
        rw [sum_insert hx₀_not, sum_union hdisAT,
            sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA₀sub (hA'sub hu))).2),
            sum_eq_card_nsmul (b := b) (fun u hu => hT_all_b u (hT'sub hu)),
            hA'card, hT'card, nsmul_eq_mul, nsmul_eq_mul]; ring
      have hμ₃ne : μ₃ ≠ b := by
        intro heq
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hqp : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := by omega
        rw [heq] at hμ₃; rw [hμ₃, hp1, hqp] at hsum_val; rw [hq1] at hx₀_eq
        have hzero : ((p : ℤ) + (q : ℤ) - 1) * (b - a) = 0 := by linarith
        have hpos : (p : ℤ) + (q : ℤ) - 1 ≠ 0 := by omega
        have : b - a = 0 := (mul_eq_zero.mp hzero).resolve_left hpos
        omega
      have hne₃ : ∃ u ∈ S₃, ∃ w ∈ S₃, v u ≠ v w := by
        obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; omega : 0 < A'.card)
        exact ⟨x₀, mem_insert_self _ _, ua, mem_insert_of_mem (mem_union_left _ hua),
          by rw [(mem_filter.mp (hA₀sub (hA'sub hua))).2]; exact hx₀a⟩
      -- Note: (T \ T') ∪ {b₀, b₁} ⊆ valSet v b \ S₃ has size (q - 1 - (q - p)) + 2 = p + 1 ≥ p!
      have hsurvB : p ≤ (valSet v b \ S₃).card := by
        have hsub : insert b₀ (insert b₁ (T \ T')) ⊆ valSet v b \ S₃ := by
          intro u hu
          refine mem_sdiff.mpr ⟨?_, ?_⟩
          · rcases mem_insert.mp hu with rfl | hu'
            · exact hb₀
            · rcases mem_insert.mp hu' with rfl | huT
              · exact (mem_sdiff.mp hb₁).1
              · exact mem_filter.mpr ⟨mem_univ _, hT_all_b u (mem_sdiff.mp huT).1⟩
          · intro huS
            rcases mem_insert.mp huS with rfl | huAT
            · rcases mem_insert.mp hu with h | hu'
              · exact hx₀b (h ▸ (mem_filter.mp hb₀).2)
              · rcases mem_insert.mp hu' with h | huT
                · exact hx₀b₁ h
                · exact hx₀T (mem_sdiff.mp huT).1
            · rcases mem_union.mp huAT with hA | hT'
              · have hva : v u = a := (mem_filter.mp (hA₀sub (hA'sub hA))).2
                rcases mem_insert.mp hu with rfl | hu'
                · have := (mem_filter.mp hb₀).2; omega
                · rcases mem_insert.mp hu' with rfl | huT
                  · omega
                  · have := hT_all_b u (mem_sdiff.mp huT).1; omega
              · rcases mem_insert.mp hu with rfl | hu'
                · exact disjoint_left.mp hdisT_P (hT'sub hT') (mem_insert_self _ _)
                · rcases mem_insert.mp hu' with rfl | huT
                  · exact hb₁T (hT'sub hT')
                  · exact (mem_sdiff.mp huT).2 hT'
        have hb₀_not : b₀ ∉ insert b₁ (T \ T') := by
          intro hm; rcases mem_insert.mp hm with h | hT
          · exact hb₁_ne h.symm
          · exact disjoint_left.mp hdisT_P (mem_sdiff.mp hT).1 (mem_insert_self _ _)
        have hb₁_not : b₁ ∉ T \ T' := fun h => hb₁T (mem_sdiff.mp h).1
        have hcard_ins : (insert b₀ (insert b₁ (T \ T'))).card = p + 1 := by
          rw [card_insert_of_notMem hb₀_not, card_insert_of_notMem hb₁_not,
              card_sdiff_of_subset hT'sub, hTcard, hT'card]; omega
        exact le_trans (by omega) (hcard_ins ▸ card_le_card hsub)
      have hsurvA : ∃ ya ∈ A₀, ya ∉ S₃ := by
        have hpos : 0 < (A₀ \ A').card := by rw [card_sdiff_of_subset hA'sub, hA₀card, hA'card]; omega
        obtain ⟨ya, hya⟩ := card_pos.mp hpos
        obtain ⟨hya1, hya2⟩ := mem_sdiff.mp hya
        refine ⟨ya, hya1, fun hmem => ?_⟩
        rcases mem_insert.mp hmem with rfl | hAT
        · exact hx₀a (mem_filter.mp (hA₀sub hya1)).2
        · rcases mem_union.mp hAT with hA | hT'
          · exact hya2 hA
          · exact disjoint_left.mp hdisT_P (hT'sub hT') (mem_insert_of_mem hya1)
      obtain ⟨ya, hya, hyaS₃⟩ := hsurvA
      have hb₀S₃ : b₀ ∉ S₃ := by
        intro hmem; rcases mem_insert.mp hmem with rfl | hAT
        · exact hx₀b (mem_filter.mp hb₀).2
        · rcases mem_union.mp hAT with hA | hT'
          · exact hb₀A₀ (hA'sub hA)
          · exact disjoint_left.mp hdisT_P (hT'sub hT') (mem_insert_self _ _)
      right
      refine ⟨imove S₃ v μ₃,
        Relation.ReflTransGen.single (imove_step (Or.inr hS₃card) (by rw [hS₃card]; exact hq.pos) hsumS₃),
        ⟨by rw [imove_sum hsumS₃, hv.1], ?_, μ₃, b, hμ₃ne, ?_, ?_⟩,
        imove_energy_lt_of_ne hsumS₃ hne₃⟩
      · intro r hr
        refine ⟨ya, b₀, ?_⟩
        simp [imove, hyaS₃, hb₀S₃, (mem_filter.mp (hA₀sub hya)).2, (mem_filter.mp hb₀).2, hF_ne r hr]
      · exact le_trans (by omega : p ≤ S₃.card) valCount_imove_ge_self
      · exact le_trans hsurvB valCount_imove_ge_sdiff
  · push Not at hT_all_b
    obtain ⟨t₁, ht₁T, ht₁_neb⟩ := hT_all_b
    have hne₂ : ∃ u ∈ S₂, ∃ w ∈ S₂, v u ≠ v w :=
      ⟨b₁, mem_insert_self _ _, t₁, mem_insert_of_mem ht₁T, by rw [hb₁_val]; exact ht₁_neb.symm⟩
    by_cases h2ne : ∑ u ∈ S₂, v u ≠ (q : ℤ) * a
    · exact win_on_R S₂ hS₂card hdisS₂P hne₂ h2ne
    · push Not at h2ne
      have h1ne : ∑ u ∈ S₁, v u ≠ (q : ℤ) * a := fun h => hsum_diff (h.trans h2ne.symm)
      by_cases hT_all_x₀ : ∀ u ∈ T, v u = v x₀
      · -- (q - 1) * v x₀ + b = q * a; take S₃ = {x₀} ∪ A' (p - 1 of A₀) ∪ T' (q - p of T)!
        have hx₀_eq : ((q - 1 : ℕ) : ℤ) * v x₀ + b = (q : ℤ) * a := by
          rw [sum_insert hb₁T, hb₁_val, sum_eq_card_nsmul (b := v x₀) hT_all_x₀, hTcard, nsmul_eq_mul] at h2ne
          linarith
        obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq (show p - 1 ≤ A₀.card by omega)
        obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq (show q - p ≤ T.card by omega)
        let S₃ := insert x₀ (A' ∪ T')
        have hdisAT : Disjoint A' T' := by
          rw [disjoint_left]; intro u huA huT
          exact disjoint_left.mp hdisT_P (hT'sub huT) (mem_insert_of_mem (hA'sub huA))
        have hx₀_not : x₀ ∉ A' ∪ T' := by
          intro hmem; rcases mem_union.mp hmem with hA | hT
          · exact hx₀a (mem_filter.mp (hA₀sub (hA'sub hA))).2
          · exact hx₀T (hT'sub hT)
        have hS₃card : S₃.card = q := by
          rw [card_insert_of_notMem hx₀_not, card_union_of_disjoint hdisAT, hA'card, hT'card]; omega
        obtain ⟨μ₃, hμ₃⟩ := hq_dvd_sum S₃ hS₃card
        have hsumS₃ : ∑ u ∈ S₃, v u = (S₃.card : ℤ) * μ₃ := by rw [hS₃card]; exact hμ₃
        have hsum_val : ∑ u ∈ S₃, v u = ((q - p + 1 : ℕ) : ℤ) * v x₀ + ((p - 1 : ℕ) : ℤ) * a := by
          rw [sum_insert hx₀_not, sum_union hdisAT,
              sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp (hA₀sub (hA'sub hu))).2),
              sum_eq_card_nsmul (b := v x₀) (fun u hu => hT_all_x₀ u (hT'sub hu)),
              hA'card, hT'card, nsmul_eq_mul, nsmul_eq_mul]
          have : ((q - p + 1 : ℕ) : ℤ) = ((q - p : ℕ) : ℤ) + 1 := by omega
          rw [this]; ring
        have hμ₃ne : μ₃ ≠ b := by
          intro heq
          rw [heq] at hμ₃; rw [hμ₃] at hsum_val
          have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          have hqp1 : ((q - p + 1 : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) + 1 := by omega
          rw [hq1] at hx₀_eq; rw [hp1, hqp1] at hsum_val
          have h1 : ((q : ℤ) - 1) * (v x₀ - a) = -(b - a) := by linarith
          have h2 : ((q : ℤ) - (p : ℤ) + 1) * (v x₀ - a) = (q : ℤ) * (b - a) := by linarith
          have h3 : ((q : ℤ) * ((q : ℤ) - 1) + ((q : ℤ) - (p : ℤ) + 1)) * (b - a) = 0 := by
            linear_combination -((q : ℤ) - 1) * h2 + ((q : ℤ) - (p : ℤ) + 1) * h1
          have hpos : (0 : ℤ) < (q : ℤ) * ((q : ℤ) - 1) + ((q : ℤ) - (p : ℤ) + 1) := by
            have h1' : (1 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1) :=
              one_le_mul_of_one_le_of_one_le (by omega) (by omega)
            have h2' : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) := by omega
            linarith only [h1', h2']
          have : b - a = 0 := (mul_eq_zero.mp h3).resolve_left (by omega)
          omega
        have hne₃ : ∃ u ∈ S₃, ∃ w ∈ S₃, v u ≠ v w := by
          obtain ⟨ua, hua⟩ := card_pos.mp (by rw [hA'card]; omega : 0 < A'.card)
          exact ⟨x₀, mem_insert_self _ _, ua, mem_insert_of_mem (mem_union_left _ hua),
            by rw [(mem_filter.mp (hA₀sub (hA'sub hua))).2]; exact hx₀a⟩
        have hdisB : Disjoint (valSet v b) S₃ := by
          rw [disjoint_left]; intro u hub huS
          have hvb : v u = b := (mem_filter.mp hub).2
          rcases mem_insert.mp huS with rfl | hAT
          · exact hx₀b hvb
          · rcases mem_union.mp hAT with hA | hT'
            · have := (mem_filter.mp (hA₀sub (hA'sub hA))).2; omega
            · exact hx₀b ((hT_all_x₀ u (hT'sub hT')).symm.trans hvb)
        have hsurvA : ∃ ya ∈ A₀, ya ∉ S₃ := by
          have hpos : 0 < (A₀ \ A').card := by rw [card_sdiff_of_subset hA'sub, hA₀card, hA'card]; omega
          obtain ⟨ya, hya⟩ := card_pos.mp hpos
          obtain ⟨hya1, hya2⟩ := mem_sdiff.mp hya
          refine ⟨ya, hya1, fun hmem => ?_⟩
          rcases mem_insert.mp hmem with rfl | hAT
          · exact hx₀a (mem_filter.mp (hA₀sub hya1)).2
          · rcases mem_union.mp hAT with hA | hT'
            · exact hya2 hA
            · exact disjoint_left.mp hdisT_P (hT'sub hT') (mem_insert_of_mem hya1)
        obtain ⟨ya, hya, hyaS₃⟩ := hsurvA
        have hb₀S₃ : b₀ ∉ S₃ := disjoint_left.mp hdisB hb₀
        right
        refine ⟨imove S₃ v μ₃,
          Relation.ReflTransGen.single (imove_step (Or.inr hS₃card) (by rw [hS₃card]; exact hq.pos) hsumS₃),
          ⟨by rw [imove_sum hsumS₃, hv.1], ?_, μ₃, b, hμ₃ne, ?_, ?_⟩,
          imove_energy_lt_of_ne hsumS₃ hne₃⟩
        · intro r hr
          refine ⟨ya, b₀, ?_⟩
          simp [imove, hyaS₃, hb₀S₃, (mem_filter.mp (hA₀sub hya)).2, (mem_filter.mp hb₀).2, hF_ne r hr]
        · exact le_trans (by omega : p ≤ S₃.card) valCount_imove_ge_self
        · exact le_trans (by rw [sdiff_eq_left.mpr hdisB]; exact hb) valCount_imove_ge_sdiff
      · push Not at hT_all_x₀
        obtain ⟨t₂, ht₂T, ht₂_ne⟩ := hT_all_x₀
        have hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w :=
          ⟨x₀, mem_insert_self _ _, t₂, mem_insert_of_mem ht₂T, ht₂_ne.symm⟩
        exact win_on_R S₁ hS₁card hdisS₁P hne₁ h1ne

lemma list_sum_take_le {α : Type*} (l : List α) (f : α → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ((l.take i).map f).sum ≤ ((l.take j).map f).sum := by
  have h1 : (l.take j).take i = l.take i := by rw [List.take_take, Nat.min_eq_left hij]
  have h2 : l.take j = l.take i ++ (l.take j).drop i := by rw [← h1, List.take_append_drop]
  rw [h2, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/- Step 3.2b: Branch I with b = a + 1 and a ≥ 1 (so F_bad = ∅!). -/
lemma two_blocks_branch1_D1_pos {p q n : ℕ} (hp : p.Prime) (op : Odd p)
    (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ a + 1 → valCount v z < p)
    (ha1 : 1 ≤ a)
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v (a + 1))
    (hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ ((a + 1 : ℤ) : ZMod r))
    (hbr1 : ∀ u : Fin n, v u ≠ a → v u ≠ a + 1 →
      mixMean p a (a + 1) (v u) = a ∨ mixMean p a (a + 1) (v u) = a + 1)
    (hblk_a : ∀ u : Fin n, v u ≠ a → v u ≠ a + 1 →
      mixMean p a (a + 1) (v u) = a →
      mixCoeff p a (a + 1) (v u) ≤ valCount v a - p ∧
      mixCoeff p a (a + 1) (v u) + (valCount v (a + 1) - p) ≤ p - 2)
    (hblk_b : ∀ u : Fin n, v u ≠ a → v u ≠ a + 1 →
      mixMean p a (a + 1) (v u) = a + 1 →
      p - 1 - mixCoeff p a (a + 1) (v u) ≤ valCount v (a + 1) - p ∧
      valCount v a - p + 1 ≤ mixCoeff p a (a + 1) (v u)) :
    Descends p q n v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hnd : ¬((p : ℤ) ∣ (a + 1) - a) := by
    rw [show (a + 1) - a = 1 by ring]; intro h
    have := Int.le_of_dvd (by omega) h; omega
  set ea := valCount v a - p
  set eb := valCount v (a + 1) - p
  let X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ a + 1
  let Xa := X.filter fun u => mixMean p a (a + 1) (v u) = a
  let Xb := X.filter fun u => mixMean p a (a + 1) (v u) = a + 1
  let c : Fin n → ℕ := fun u => mixCoeff p a (a + 1) (v u)
  have hXa_val : ∀ u ∈ Xa, v u = a - ((p - 1 - c u : ℕ) : ℤ) := by
    intro u hu
    have hm := (mem_filter.mp hu).2
    have hspec := mixMean_spec hp hnd (v u)
    have hclt : c u < p := mixCoeff_lt hp a (a + 1) (v u)
    rw [hm] at hspec
    change (p : ℤ) * a = v u + (c u : ℤ) * a + ((p - 1 - c u : ℕ) : ℤ) * (a + 1) at hspec
    have hsum : (c u : ℤ) + ((p - 1 - c u : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    linear_combination -hspec - a * hsum
  have hXb_val : ∀ u ∈ Xb, v u = a + 1 + (c u : ℤ) := by
    intro u hu
    have hm := (mem_filter.mp hu).2
    have hspec := mixMean_spec hp hnd (v u)
    have hclt : c u < p := mixCoeff_lt hp a (a + 1) (v u)
    rw [hm] at hspec
    change (p : ℤ) * (a + 1) = v u + (c u : ℤ) * a + ((p - 1 - c u : ℕ) : ℤ) * (a + 1) at hspec
    have hsum : (c u : ℤ) + ((p - 1 - c u : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    linear_combination -hspec - (a + 1) * hsum
  -- Helper: any nonempty Y ⊆ X with ia + Y.card + jb = p, ia ≤ ea, μ ≠ a wins immediately!
  have win_keep_a : ∀ (Y : Finset (Fin n)) (ia jb : ℕ) (μ : ℤ),
      Y ⊆ X → Y.Nonempty → Y.card + ia + jb = p → ia ≤ ea →
      (∑ u ∈ Y, v u) + (ia : ℤ) * a + (jb : ℤ) * (a + 1) = (p : ℤ) * μ → μ ≠ a →
      Descends p q n v := by
    intro Y ia jb μ hYX hYne htot hia hmsum hμne
    have hY1 : 1 ≤ Y.card := card_pos.mpr hYne
    have hYprop : ∀ u ∈ Y, v u ≠ a ∧ v u ≠ a + 1 := fun u hu => (mem_filter.mp (hYX hu)).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ a + 1) hYprop (show ia ≤ valCount v a by omega) (show jb ≤ valCount v (a + 1) by omega)
    have hScard' : S.card = p := by omega
    have hsumS' : ∑ u ∈ S, v u = (p : ℤ) * μ := by rw [hsumS]; exact hmsum
    obtain ⟨x₀, hx₀Y⟩ := hYne
    have hx₀S : x₀ ∈ S := (hSX x₀ (hYprop x₀ hx₀Y).1 (hYprop x₀ hx₀Y).2).mpr hx₀Y
    have hne := pset_nonconst_of_mem_X h2blocks hScard' hx₀S (hYprop x₀ hx₀Y).1 (hYprop x₀ hx₀Y).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v (a + 1) \ S).card)
    apply single_pmove_inv hp hv hScard' hsumS' hne (by omega : p ≤ (valSet v a \ S).card) hμne
    intro r hr
    refine ⟨ya, yb, ?_⟩
    have h1 : imove S v μ ya = a := by
      simp [imove, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2]
    have h2 : imove S v μ yb = a + 1 := by
      simp [imove, (mem_sdiff.mp hyb).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2]
    rw [h1, h2]; exact hF_ne r hr
  have win_keep_b : ∀ (Y : Finset (Fin n)) (ia jb : ℕ) (μ : ℤ),
      Y ⊆ X → Y.Nonempty → Y.card + ia + jb = p → jb ≤ eb →
      (∑ u ∈ Y, v u) + (ia : ℤ) * a + (jb : ℤ) * (a + 1) = (p : ℤ) * μ → μ ≠ a + 1 →
      Descends p q n v := by
    intro Y ia jb μ hYX hYne htot hjb hmsum hμne
    have hY1 : 1 ≤ Y.card := card_pos.mpr hYne
    have hYprop : ∀ u ∈ Y, v u ≠ a ∧ v u ≠ a + 1 := fun u hu => (mem_filter.mp (hYX hu)).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ a + 1) hYprop (show ia ≤ valCount v a by omega) (show jb ≤ valCount v (a + 1) by omega)
    have hScard' : S.card = p := by omega
    have hsumS' : ∑ u ∈ S, v u = (p : ℤ) * μ := by rw [hsumS]; exact hmsum
    obtain ⟨x₀, hx₀Y⟩ := hYne
    have hx₀S : x₀ ∈ S := (hSX x₀ (hYprop x₀ hx₀Y).1 (hYprop x₀ hx₀Y).2).mpr hx₀Y
    have hne := pset_nonconst_of_mem_X h2blocks hScard' hx₀S (hYprop x₀ hx₀Y).1 (hYprop x₀ hx₀Y).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v (a + 1) \ S).card)
    apply single_pmove_inv hp hv hScard' hsumS' hne (by omega : p ≤ (valSet v (a + 1) \ S).card) hμne
    intro r hr
    refine ⟨ya, yb, ?_⟩
    have h1 : imove S v μ ya = a := by
      simp [imove, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2]
    have h2 : imove S v μ yb = a + 1 := by
      simp [imove, (mem_sdiff.mp hyb).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2]
    rw [h1, h2]; exact hF_ne r hr
  -- Partition Finset.univ = valSet v a ∪ valSet v (a+1) ∪ Xa ∪ Xb
  have hdis_ab : Disjoint (valSet v a) (valSet v (a + 1)) := by
    rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
  have hdis_XaXb : Disjoint Xa Xb := by
    rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
  have hX_eq : Xa ∪ Xb = X := by
    ext u; simp only [Xa, Xb, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; rcases hbr1 u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2 with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
  have hdis_ABX : Disjoint (valSet v a ∪ valSet v (a + 1)) X := by
    rw [disjoint_left]; intro u h1 h2
    rcases mem_union.mp h1 with hA | hB
    · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
    · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
  have huniv_eq : valSet v a ∪ valSet v (a + 1) ∪ X = Finset.univ := by
    ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : v u = a
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : v u = a + 1
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hcard_part : valCount v a + valCount v (a + 1) + Xa.card + Xb.card = n := by
    have h1 := congrArg Finset.card huniv_eq
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, ← hX_eq,
        card_union_of_disjoint hdis_XaXb, card_univ, Fintype.card_fin] at h1
    change valCount v a + valCount v (a + 1) + (Xa.card + Xb.card) = n at h1
    omega
  have hsum_id : ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) =
      (n : ℤ) * a + (valCount v (a + 1) : ℤ) + ∑ u ∈ Xb, ((c u : ℤ) + 1) := by
    have h0 := hv.1
    rw [← huniv_eq, sum_union hdis_ABX, sum_union hdis_ab, ← hX_eq, sum_union hdis_XaXb,
        sum_eq_card_nsmul (s := valSet v a) (b := a) (fun u hu => (mem_filter.mp hu).2),
        sum_eq_card_nsmul (s := valSet v (a + 1)) (b := a + 1) (fun u hu => (mem_filter.mp hu).2),
        nsmul_eq_mul, nsmul_eq_mul] at h0
    have hXa_s : ∑ u ∈ Xa, v u = (Xa.card : ℤ) * a - ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) := by
      rw [sum_congr rfl hXa_val, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hXb_s : ∑ u ∈ Xb, v u = (Xb.card : ℤ) * a + ∑ u ∈ Xb, ((c u : ℤ) + 1) := by
      have h1 : ∀ u ∈ Xb, v u = a + ((c u : ℤ) + 1) := fun u hu => by rw [hXb_val u hu]; ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [hXa_s, hXb_s] at h0
    have hn' : (n : ℤ) = (valCount v a : ℤ) + (valCount v (a + 1) : ℤ) + (Xa.card : ℤ) + (Xb.card : ℤ) := by omega
    have hna : (n : ℤ) * a = ((valCount v a : ℤ) + (valCount v (a + 1) : ℤ) + (Xa.card : ℤ) + (Xb.card : ℤ)) * a := by
      rw [hn']
    change (valCount v a : ℤ) * a + (valCount v (a + 1) : ℤ) * (a + 1) + _ = 0 at h0
    linarith
  have hsum_Xa_ge : (4 * p + 1 + eb : ℤ) + ∑ u ∈ Xb, ((c u : ℤ) + 1) ≤
      ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) := by
    have hna : (n : ℤ) ≤ (n : ℤ) * a := by nlinarith
    have hvb : (valCount v (a + 1) : ℤ) = (p : ℤ) + (eb : ℤ) := by omega
    have hn' : (3 * p + 1 : ℤ) ≤ (n : ℤ) := by omega
    linarith
  -- Pair Rule 2 on Xa: if two distinct x₁, x₂ ∈ Xa have c x₁ + c x₂ ≤ min(ea, p - 2), instant 1-move!
  by_cases hpair2 : ∃ x₁ ∈ Xa, ∃ x₂ ∈ Xa, x₁ ≠ x₂ ∧ c x₁ + c x₂ ≤ ea ∧ c x₁ + c x₂ ≤ p - 2
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne12, hle_ea, hle_p2⟩ := hpair2
    apply win_keep_a {x₁, x₂} (c x₁ + c x₂) (p - 2 - (c x₁ + c x₂)) (a - 1)
    · intro u hu; rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp hx₁).1
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hx₂).1
    · exact ⟨x₁, mem_insert_self _ _⟩
    · rw [card_pair hne12]; omega
    · exact hle_ea
    · rw [sum_pair hne12, hXa_val x₁ hx₁, hXa_val x₂ hx₂]
      have hc1 : c x₁ < p := mixCoeff_lt hp a (a + 1) (v x₁)
      have hc2 : c x₂ < p := mixCoeff_lt hp a (a + 1) (v x₂)
      have h1 : ((p - 1 - c x₁ : ℕ) : ℤ) = (p : ℤ) - 1 - (c x₁ : ℤ) := by omega
      have h2 : ((p - 1 - c x₂ : ℕ) : ℤ) = (p : ℤ) - 1 - (c x₂ : ℤ) := by omega
      have h3 : ((p - 2 - (c x₁ + c x₂) : ℕ) : ℤ) = (p : ℤ) - 2 - (c x₁ : ℤ) - (c x₂ : ℤ) := by omega
      rw [h1, h2, h3]; push_cast; ring
    · omega
  push Not at hpair2
  -- Pair Rule 1 between Xa and Xb: if c x + c y ≠ p - 1, instant 1-move!
  by_cases hpair1 : ∃ x ∈ Xa, ∃ y ∈ Xb, c x + c y ≠ p - 1
  · obtain ⟨x, hx, y, hy, hcne⟩ := hpair1
    have hxy : x ≠ y := fun h => disjoint_left.mp hdis_XaXb hx (h ▸ hy)
    have hx_blk := hblk_a x (mem_filter.mp (mem_filter.mp hx).1).2.1 (mem_filter.mp (mem_filter.mp hx).1).2.2 (mem_filter.mp hx).2
    have hy_blk := hblk_b y (mem_filter.mp (mem_filter.mp hy).1).2.1 (mem_filter.mp (mem_filter.mp hy).1).2.2 (mem_filter.mp hy).2
    have hcx_lt : c x < p := mixCoeff_lt hp a (a + 1) (v x)
    have hcy_lt : c y < p := mixCoeff_lt hp a (a + 1) (v y)
    have hYsub : ({x, y} : Finset (Fin n)) ⊆ X := by
      intro u hu; rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp hx).1
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hy).1
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · -- c x + c y ≤ p - 2: keep B, μ = a ≠ a + 1!
      have hhy : p - 1 - c y ≤ eb := hy_blk.1
      apply win_keep_b {x, y} (c x + c y) (p - 2 - (c x + c y)) a hYsub ⟨x, mem_insert_self _ _⟩
        (by rw [card_pair hxy]; omega) (by omega) _ (by omega)
      rw [sum_pair hxy, hXa_val x hx, hXb_val y hy]
      have h1 : ((p - 1 - c x : ℕ) : ℤ) = (p : ℤ) - 1 - (c x : ℤ) := by omega
      have h2 : ((p - 2 - (c x + c y) : ℕ) : ℤ) = (p : ℤ) - 2 - (c x : ℤ) - (c y : ℤ) := by omega
      rw [h1, h2]; push_cast; ring
    · -- c x + c y ≥ p: keep A, μ = a + 1 ≠ a!
      have hhx : c x ≤ ea := hx_blk.1
      apply win_keep_a {x, y} (c x + c y - p) (2 * p - 2 - (c x + c y)) (a + 1) hYsub ⟨x, mem_insert_self _ _⟩
        (by rw [card_pair hxy]; omega) (by omega) _ (by omega)
      rw [sum_pair hxy, hXa_val x hx, hXb_val y hy]
      have h1 : ((p - 1 - c x : ℕ) : ℤ) = (p : ℤ) - 1 - (c x : ℤ) := by omega
      have h2 : ((c x + c y - p : ℕ) : ℤ) = (c x : ℤ) + (c y : ℤ) - (p : ℤ) := by omega
      have h3 : ((2 * p - 2 - (c x + c y) : ℕ) : ℤ) = 2 * (p : ℤ) - 2 - (c x : ℤ) - (c y : ℤ) := by omega
      rw [h1, h2, h3]; ring
  push Not at hpair1
  -- Establish |Xa| ≥ 5 and c u ≥ 1 for all u ∈ Xa!
  have hXa_card5 : 5 ≤ Xa.card := by
    have hle : ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) ≤ (Xa.card : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      calc ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ)
          ≤ ∑ _u ∈ Xa, ((p - 1 : ℕ) : ℤ) := sum_le_sum fun u _ => by omega
        _ = (Xa.card : ℤ) * ((p - 1 : ℕ) : ℤ) := by rw [sum_const, nsmul_eq_mul]
    have hnn : (0 : ℤ) ≤ ∑ u ∈ Xb, ((c u : ℤ) + 1) := sum_nonneg fun u _ => by positivity
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hp1] at hle
    have h4p : (4 * p + 1 : ℤ) ≤ (Xa.card : ℤ) * ((p : ℤ) - 1) := by linarith only [hsum_Xa_ge, hle, hnn]
    by_contra hlt4
    have hle4 : (Xa.card : ℤ) ≤ 4 := by omega
    have hmul : (Xa.card : ℤ) * ((p : ℤ) - 1) ≤ 4 * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hle4 (by omega)
    omega
  have hXa_c_pos : ∀ u ∈ Xa, 1 ≤ c u := by
    intro u hu
    by_contra h0
    have hcu0 : c u = 0 := by omega
    obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < Xa.card) u
    have hw_blk := hblk_a w (mem_filter.mp (mem_filter.mp hw).1).2.1 (mem_filter.mp (mem_filter.mp hw).1).2.2 (mem_filter.mp hw).2
    have hw1 : c w ≤ ea := hw_blk.1
    have hw2 : c w + eb ≤ p - 2 := hw_blk.2
    have hle1 : c u + c w ≤ ea := by rw [hcu0, zero_add]; exact hw1
    have hle2 : c u + c w ≤ p - 2 := by rw [hcu0, zero_add]; omega
    exact absurd hle2 (not_le.mpr (hpair2 u hu w hw hwu.symm hle1))
  have hXa_c_le : ∀ u ∈ Xa, c u ≤ ea ∧ c u + eb ≤ p - 2 := fun u hu =>
    hblk_a u (mem_filter.mp (mem_filter.mp hu).1).2.1 (mem_filter.mp (mem_filter.mp hu).1).2.2 (mem_filter.mp hu).2
  -- Split Xa into L = {c ≤ (p - 1)/2} and H = {c ≥ (p + 1)/2}
  let L := Xa.filter fun u => 2 * c u ≤ p - 1
  let H := Xa.filter fun u => p + 1 ≤ 2 * c u
  have hdisLH : Disjoint L H := by
    rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hLH_eq : L ∪ H = Xa := by
    ext u; simp only [L, H, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      obtain ⟨t, ht⟩ := op
      by_cases h : c u ≤ t
      · exact Or.inl ⟨hu, by omega⟩
      · exact Or.inr ⟨hu, by omega⟩
  -- Subcase 1: ∑_{u ∈ L} c u ≥ p
  by_cases hLsum : p ≤ ∑ u ∈ L, c u
  · -- Sort L in decreasing order of c
    let ls : List (Fin n) := L.toList.mergeSort (fun u w => c w ≤ c u)
    have hls_perm : ls.Perm L.toList := List.mergeSort_perm _ _
    have hls_nodup : ls.Nodup := hls_perm.nodup_iff.mpr L.nodup_toList
    have hls_mem : ∀ u, u ∈ ls ↔ u ∈ L := fun u => by rw [hls_perm.mem_iff, mem_toList]
    have hls_sort : ls.Pairwise (fun u w => c w ≤ c u) := by
      have hpw := List.pairwise_mergeSort (le := fun u w => decide (c w ≤ c u))
        (fun x y z h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
        (fun x y => by by_cases h : c y ≤ c x <;> simp [h]; omega) L.toList
      exact hpw.imp fun h => of_decide_eq_true h
    have hls_sum : (ls.map c).sum = ∑ u ∈ L, c u := by
      rw [(hls_perm.map c).sum_eq, ← List.sum_toFinset c L.nodup_toList,
          show L.toList.toFinset = L by ext u; simp]
    -- Find least r ≤ ls.length with ((ls.take r).map c).sum ≥ p
    have hex_r : ∃ r ≤ ls.length, p ≤ ((ls.take r).map c).sum :=
      ⟨ls.length, le_refl _, by rw [List.take_length, hls_sum]; exact hLsum⟩
    let r := Nat.find hex_r
    have hr_spec : r ≤ ls.length ∧ p ≤ ((ls.take r).map c).sum := Nat.find_spec hex_r
    have hr_min : ∀ k < r, ((ls.take k).map c).sum < p := fun k hk => by
      have hnot := Nat.find_min hex_r hk
      push Not at hnot; exact hnot (by omega)
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have hle2 : r ≤ 2 := by omega
      have hbound : ((ls.take r).map c).sum ≤ (ls.take r).length * ((p - 1) / 2) := by
        have h1 : ∀ x ∈ (ls.take r).map c, x ≤ (p - 1) / 2 := by
          intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          have huL := (hls_mem u).mp (List.mem_of_mem_take hu)
          have := (mem_filter.mp huL).2; omega
        calc ((ls.take r).map c).sum ≤ ((ls.take r).map c).length * ((p - 1) / 2) :=
              List.sum_le_card_nsmul _ _ h1
          _ = (ls.take r).length * ((p - 1) / 2) := by simp
      have hlen : (ls.take r).length ≤ 2 := by rw [List.length_take]; omega
      have h2 : (ls.take r).length * ((p - 1) / 2) ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_right _ hlen
      omega
    have hrm1_lt : r - 1 < ls.length := by omega
    let xr : Fin n := ls[r - 1]'hrm1_lt
    have hxrL : xr ∈ L := (hls_mem xr).mp (List.getElem_mem hrm1_lt)
    have hxrXa : xr ∈ Xa := (mem_filter.mp hxrL).1
    have htake_eq : ls.take r = ls.take (r - 1) ++ [xr] := by
      have := List.take_succ_eq_append_getElem hrm1_lt
      rwa [show r - 1 + 1 = r by omega] at this
    set C_prev := ((ls.take (r - 1)).map c).sum
    set C_r := ((ls.take r).map c).sum
    have hC_prev_lt : C_prev < p := hr_min (r - 1) (by omega)
    have hC_eq : C_r = C_prev + c xr := by
      dsimp [C_r, C_prev]; rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hC_prev_ge : (r - 1) * c xr ≤ C_prev := by
      have hall_ge : ∀ x ∈ (ls.take (r - 1)).map c, c xr ≤ x := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hu
        rw [List.getElem_take] at hidx_eq
        have hlt_r : idx < r - 1 := by rw [List.length_take] at hidx_lt; omega
        have hrel := List.pairwise_iff_getElem.mp hls_sort idx (r - 1) (by omega) hrm1_lt hlt_r
        rwa [hidx_eq] at hrel
      have hlen : ((ls.take (r - 1)).map c).length = r - 1 := by rw [List.length_map, List.length_take]; omega
      calc (r - 1) * c xr = ((ls.take (r - 1)).map c).length * c xr := by rw [hlen]
        _ ≤ ((ls.take (r - 1)).map c).sum := List.card_nsmul_le_sum _ _ hall_ge
    have hcxr1 : 1 ≤ c xr := hXa_c_pos xr hxrXa
    have hi_le_ea : C_r - p ≤ ea := by
      have := (hXa_c_le xr hxrXa).1; omega
    have hir_le_p : (C_r - p) + r ≤ p := by
      have hkeyz : (c xr : ℤ) + (r : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * (c xr : ℤ) + 2 := by
        have hnn : (0 : ℤ) ≤ ((r : ℤ) - 2) * ((c xr : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        have hexp : ((r : ℤ) - 1) * (c xr : ℤ) + 2 - ((c xr : ℤ) + (r : ℤ)) =
            ((r : ℤ) - 2) * ((c xr : ℤ) - 1) := by ring
        have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hsub]; linarith only [hnn, hexp]
      have hkey : c xr + r ≤ (r - 1) * c xr + 2 := by exact_mod_cast hkeyz
      omega
    let Y : Finset (Fin n) := (ls.take r).toFinset
    have hY_nd : (ls.take r).Nodup := hls_nodup.sublist (List.take_sublist r ls)
    have hYcard : Y.card = r := by rw [List.toFinset_card_of_nodup hY_nd, List.length_take]; omega
    have hYXa : Y ⊆ Xa := fun u hu => (mem_filter.mp ((hls_mem u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu)))).1
    have hYX : Y ⊆ X := fun u hu => (mem_filter.mp (hYXa hu)).1
    have hY_sum_c : ∑ u ∈ Y, c u = C_r := by
      rw [List.sum_toFinset _ hY_nd]
    apply win_keep_a Y (C_r - p) (p - r - (C_r - p)) (a - ((r - 2 : ℕ) : ℤ)) hYX
      (card_pos.mp (by omega : 0 < Y.card)) (by omega) hi_le_ea _ (by omega)
    have hsumY : ∑ u ∈ Y, v u = (r : ℤ) * a - (r : ℤ) * ((p : ℤ) - 1) + (C_r : ℤ) := by
      have h1 : ∀ u ∈ Y, v u = a - ((p : ℤ) - 1) + (c u : ℤ) := fun u hu => by
        rw [hXa_val u (hYXa hu)]
        have hclt : c u < p := mixCoeff_lt hp a (a + 1) (v u)
        have : ((p - 1 - c u : ℕ) : ℤ) = (p : ℤ) - 1 - (c u : ℤ) := by omega
        rw [this]; ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
          hYcard, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum, hY_sum_c]
    rw [hsumY]
    have h1 : ((C_r - p : ℕ) : ℤ) = (C_r : ℤ) - (p : ℤ) := by omega
    have h2 : ((p - r - (C_r - p) : ℕ) : ℤ) = 2 * (p : ℤ) - (r : ℤ) - (C_r : ℤ) := by omega
    have h3 : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
    rw [h1, h2, h3]; ring
  push Not at hLsum
  -- Subcase 2: H ≠ ∅ (with ∑_L c ≤ p - 1)
  by_cases hHne : H.Nonempty
  · obtain ⟨xH, hxH⟩ := hHne
    have hea_big : p + 1 ≤ 2 * ea := by
      have h1 := (mem_filter.mp hxH).2
      have h2 := (hXa_c_le xH (mem_filter.mp hxH).1).1
      omega
    -- Bound ∑_L (p - 1 - c) and hence ∑_H (p - 1 - c) ≥ max(p, 2p - ea)!
    have hL_card_le3 : L.card ≤ 3 := by
      by_contra hgt
      obtain ⟨L4, hL4sub, hL4card⟩ := exists_subset_card_eq (show 4 ≤ L.card by omega)
      -- Split L4 into two pairs
      obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < L4.card)
      obtain ⟨u₂, hu₂, hne12⟩ := Finset.exists_mem_ne (by omega : 1 < L4.card) u₁
      let L2 := (L4.erase u₁).erase u₂
      have hL2card : L2.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne12, hu₂⟩), card_erase_of_mem hu₁, hL4card]
      obtain ⟨u₃, hu₃, u₄, hu₄, hne34⟩ := one_lt_card.mp (by omega : 1 < L2.card)
      have hpair_ge : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → min ea (p - 2) + 1 ≤ c x + c y := by
        intro x hx y hy hne
        by_contra hlt
        exact absurd (by omega : c x + c y ≤ p - 2)
          (not_le.mpr (hpair2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by omega)))
      have h12 := hpair_ge u₁ (hL4sub hu₁) u₂ (hL4sub hu₂) hne12.symm
      have hu₃_L4 : u₃ ∈ L4 := (mem_erase.mp (mem_erase.mp hu₃).2).2
      have hu₄_L4 : u₄ ∈ L4 := (mem_erase.mp (mem_erase.mp hu₄).2).2
      have h34 := hpair_ge u₃ (hL4sub hu₃_L4) u₄ (hL4sub hu₄_L4) hne34
      have hsub4 : ({u₁, u₂} ∪ {u₃, u₄} : Finset (Fin n)) ⊆ L := by
        intro u hu; rcases mem_union.mp hu with h | h
        · rcases mem_insert.mp h with rfl | h'
          · exact hL4sub hu₁
          · rw [mem_singleton.mp h']; exact hL4sub hu₂
        · rcases mem_insert.mp h with rfl | h'
          · exact hL4sub hu₃_L4
          · rw [mem_singleton.mp h']; exact hL4sub hu₄_L4
      have hdis1234 : Disjoint ({u₁, u₂} : Finset (Fin n)) {u₃, u₄} := by
        rw [disjoint_left]; intro u h1 h2
        rcases mem_insert.mp h2 with rfl | h2'
        · rcases mem_insert.mp h1 with rfl | h
          · exact (mem_erase.mp (mem_erase.mp hu₃).2).1 rfl
          · exact (mem_erase.mp hu₃).1 (mem_singleton.mp h)
        · rw [mem_singleton.mp h2'] at h1
          rcases mem_insert.mp h1 with rfl | h
          · exact (mem_erase.mp (mem_erase.mp hu₄).2).1 rfl
          · exact (mem_erase.mp hu₄).1 (mem_singleton.mp h)
      have hsum4 : c u₁ + c u₂ + (c u₃ + c u₄) ≤ ∑ u ∈ L, c u := by
        calc c u₁ + c u₂ + (c u₃ + c u₄)
            = ∑ u ∈ ({u₁, u₂} ∪ {u₃, u₄}), c u := by
                rw [sum_union hdis1234, sum_pair hne12.symm, sum_pair hne34]
          _ ≤ ∑ u ∈ L, c u := sum_le_sum_of_subset hsub4
      omega
    have hH_sum_u : max p (2 * p - ea) ≤ ∑ u ∈ H, (p - 1 - c u) := by
      have hsplit : ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) =
          (∑ u ∈ L, ((p - 1 - c u : ℕ) : ℤ)) + ∑ u ∈ H, ((p - 1 - c u : ℕ) : ℤ) := by
        rw [← hLH_eq, sum_union hdisLH]
      have hXb_nn : (0 : ℤ) ≤ ∑ u ∈ Xb, ((c u : ℤ) + 1) := sum_nonneg fun u _ => by positivity
      have hXa_ge : (4 * p + 1 : ℤ) ≤ ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) := by linarith
      have hL_bound : 2 * (∑ u ∈ L, (p - 1 - c u)) ≤ 6 * p - 6 - 3 * ea ∨ ∑ u ∈ L, (p - 1 - c u) ≤ 2 * (p - 1) := by
        by_cases hL3 : L.card = 3
        · left
          obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < L.card)
          have hcard2 : (L.erase u₁).card = 2 := by rw [card_erase_of_mem hu₁, hL3]
          obtain ⟨u₂, hu₂, u₃, hu₃, hne23⟩ := one_lt_card.mp (by omega : 1 < (L.erase u₁).card)
          have hne12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
          have hne13 : u₁ ≠ u₃ := (mem_erase.mp hu₃).1.symm
          have hu₂L : u₂ ∈ L := (mem_erase.mp hu₂).2
          have hu₃L : u₃ ∈ L := (mem_erase.mp hu₃).2
          have hLeq : L = {u₁, u₂, u₃} := by
            symm; apply eq_of_subset_of_card_le
            · intro u hu; rcases mem_insert.mp hu with rfl | h
              · exact hu₁
              · rcases mem_insert.mp h with rfl | h'
                · exact hu₂L
                · rw [mem_singleton.mp h']; exact hu₃L
            · rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23, hL3]
          have hpair_ge : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → min ea (p - 2) + 1 ≤ c x + c y := by
            intro x hx y hy hne
            by_contra hlt
            exact absurd (by omega : c x + c y ≤ p - 2)
              (not_le.mpr (hpair2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by omega)))
          have h12 := hpair_ge u₁ hu₁ u₂ hu₂L hne12
          have h13 := hpair_ge u₁ hu₁ u₃ hu₃L hne13
          have h23 := hpair_ge u₂ hu₂L u₃ hu₃L hne23
          have hsumL_c : ∑ u ∈ L, c u = c u₁ + c u₂ + c u₃ := by
            rw [hLeq, sum_insert (by simp [hne12, hne13]), sum_pair hne23]; ring
          have hea_lt : ea ≤ p - 2 := by omega
          have hsumL_u : ∑ u ∈ L, (p - 1 - c u) = (p - 1 - c u₁) + (p - 1 - c u₂) + (p - 1 - c u₃) := by
            rw [hLeq, sum_insert (by simp [hne12, hne13]), sum_pair hne23]; ring
          have hc1 : c u₁ ≤ p - 1 := by have := mixCoeff_lt hp a (a + 1) (v u₁); omega
          have hc2 : c u₂ ≤ p - 1 := by have := mixCoeff_lt hp a (a + 1) (v u₂); omega
          have hc3 : c u₃ ≤ p - 1 := by have := mixCoeff_lt hp a (a + 1) (v u₃); omega
          omega
        · right
          calc ∑ u ∈ L, (p - 1 - c u) ≤ ∑ _u ∈ L, (p - 1) := sum_le_sum fun _ _ => Nat.sub_le _ _
            _ = L.card * (p - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ 2 * (p - 1) := Nat.mul_le_mul_right _ (by omega)
      have hXa_nat : 4 * p + 1 ≤ (∑ u ∈ L, (p - 1 - c u)) + ∑ u ∈ H, (p - 1 - c u) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hsplit
        rw [← Nat.cast_sum] at hXa_ge
        omega
      rcases hL_bound with h1 | h2 <;> omega
    -- Sort H decreasing in u(x) = p - 1 - c(x) (equivalently d(x) = p - c(x) = u(x) + 1)
    let uf : Fin n → ℕ := fun x => p - 1 - c x
    let df : Fin n → ℕ := fun x => p - c x
    have hH_uf1 : ∀ x ∈ H, 1 ≤ uf x := fun x hx => by
      have := (hXa_c_le x (mem_filter.mp hx).1).2; dsimp [uf]; omega
    have hH_df_lt : ∀ x ∈ H, df x < ea ∧ 2 * uf x ≤ p - 3 := fun x hx => by
      have h1 := (mem_filter.mp hx).2
      have hclt := mixCoeff_lt hp a (a + 1) (v x)
      dsimp [uf, df]; omega
    let hs : List (Fin n) := H.toList.mergeSort (fun x y => uf y ≤ uf x)
    have hhs_perm : hs.Perm H.toList := List.mergeSort_perm _ _
    have hhs_nodup : hs.Nodup := hhs_perm.nodup_iff.mpr H.nodup_toList
    have hhs_mem : ∀ x, x ∈ hs ↔ x ∈ H := fun x => by rw [hhs_perm.mem_iff, mem_toList]
    have hhs_sort : hs.Pairwise (fun x y => uf y ≤ uf x) := by
      have hpw := List.pairwise_mergeSort (le := fun x y => decide (uf y ≤ uf x))
        (fun x y z h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
        (fun x y => by by_cases h : uf y ≤ uf x <;> simp [h]; omega) H.toList
      exact hpw.imp fun h => of_decide_eq_true h
    have hhs_sum : (hs.map uf).sum = ∑ x ∈ H, uf x := by
      rw [(hhs_perm.map uf).sum_eq, ← List.sum_toFinset uf H.nodup_toList,
          show H.toList.toFinset = H by ext u; simp]
    have hex_r : ∃ r ≤ hs.length, p ≤ ((hs.take r).map uf).sum :=
      ⟨hs.length, le_refl _, by rw [List.take_length, hhs_sum]; exact le_trans (le_max_left _ _) hH_sum_u⟩
    let r := Nat.find hex_r
    have hr_spec : r ≤ hs.length ∧ p ≤ ((hs.take r).map uf).sum := Nat.find_spec hex_r
    have hr_min : ∀ k < r, ((hs.take k).map uf).sum < p := fun k hk => by
      have hnot := Nat.find_min hex_r hk; push Not at hnot; exact hnot (by omega)
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have hle2 : r ≤ 2 := by omega
      have hbound : ((hs.take r).map uf).sum ≤ (hs.take r).length * ((p - 3) / 2) := by
        have h1 : ∀ z ∈ (hs.take r).map uf, z ≤ (p - 3) / 2 := by
          intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          have := (hH_df_lt x ((hhs_mem x).mp (List.mem_of_mem_take hx))).2; omega
        calc ((hs.take r).map uf).sum ≤ ((hs.take r).map uf).length * ((p - 3) / 2) :=
              List.sum_le_card_nsmul _ _ h1
          _ = (hs.take r).length * ((p - 3) / 2) := by simp
      have hlen : (hs.take r).length ≤ 2 := by rw [List.length_take]; omega
      have h2 : (hs.take r).length * ((p - 3) / 2) ≤ 2 * ((p - 3) / 2) := Nat.mul_le_mul_right _ hlen
      omega
    have hrm1_lt : r - 1 < hs.length := by omega
    let xr : Fin n := hs[r - 1]'hrm1_lt
    have hxrH : xr ∈ H := (hhs_mem xr).mp (List.getElem_mem hrm1_lt)
    have htake_eq : hs.take r = hs.take (r - 1) ++ [xr] := by
      have := List.take_succ_eq_append_getElem hrm1_lt
      rwa [show r - 1 + 1 = r by omega] at this
    set U_prev := ((hs.take (r - 1)).map uf).sum
    set U_r := ((hs.take r).map uf).sum
    have hU_prev_lt : U_prev < p := hr_min (r - 1) (by omega)
    have hU_eq : U_r = U_prev + uf xr := by
      dsimp [U_r, U_prev]; rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hU_prev_ge : (r - 1) * uf xr ≤ U_prev := by
      have hall_ge : ∀ z ∈ (hs.take (r - 1)).map uf, uf xr ≤ z := by
        intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hx
        rw [List.getElem_take] at hidx_eq
        have hlt_r : idx < r - 1 := by rw [List.length_take] at hidx_lt; omega
        have hrel := List.pairwise_iff_getElem.mp hhs_sort idx (r - 1) (by omega) hrm1_lt hlt_r
        rwa [hidx_eq] at hrel
      have hlen : ((hs.take (r - 1)).map uf).length = r - 1 := by rw [List.length_map, List.length_take]; omega
      calc (r - 1) * uf xr = ((hs.take (r - 1)).map uf).length * uf xr := by rw [hlen]
        _ ≤ ((hs.take (r - 1)).map uf).sum := List.card_nsmul_le_sum _ _ hall_ge
    -- Show D_r = U_r + r ≤ 2*p - 1!
    have hDr_le : U_r + r ≤ 2 * p - 1 := by
      by_cases hu1 : uf xr = 1
      · have hU_p : U_r = p := by omega
        have hr_le_U : r ≤ U_r := by
          have hnd : (hs.take r).Nodup := hhs_nodup.sublist (List.take_sublist r hs)
          have hcard : (hs.take r).toFinset.card = r := by rw [List.toFinset_card_of_nodup hnd, List.length_take]; omega
          have hge : r ≤ ∑ x ∈ (hs.take r).toFinset, uf x := by
            calc r = (hs.take r).toFinset.card * 1 := by rw [hcard, mul_one]
              _ = ∑ _x ∈ (hs.take r).toFinset, 1 := by rw [sum_const, smul_eq_mul]
              _ ≤ ∑ x ∈ (hs.take r).toFinset, uf x := sum_le_sum fun x hx =>
                  hH_uf1 x ((hhs_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
          rwa [List.sum_toFinset uf hnd] at hge
        have hr_lt_p : r < p := by
          by_contra hge
          have hr_eq_p : r = p := by omega
          have hall1 : ∀ x ∈ hs.take r, uf x = 1 := by
            by_contra! hex
            obtain ⟨x₀, hx₀, hne1⟩ := hex
            have hge2 : 2 ≤ uf x₀ := by have := hH_uf1 x₀ ((hhs_mem x₀).mp (List.mem_of_mem_take hx₀)); omega
            have hY_nd : (hs.take r).Nodup := hhs_nodup.sublist (List.take_sublist r hs)
            let Y₀ := (hs.take r).toFinset
            have hsum_gt : p < ∑ x ∈ Y₀, uf x := by
              have hcard_Y₀ : Y₀.card = p := by rw [List.toFinset_card_of_nodup hY_nd, List.length_take]; omega
              have hx₀Y₀ : x₀ ∈ Y₀ := List.mem_toFinset.mpr hx₀
              have hsum_erase : ∑ x ∈ Y₀, uf x = uf x₀ + ∑ x ∈ Y₀.erase x₀, uf x :=
                (add_sum_erase Y₀ uf hx₀Y₀).symm
              have hrest : p - 1 ≤ ∑ x ∈ Y₀.erase x₀, uf x := by
                calc p - 1 = (Y₀.erase x₀).card * 1 := by rw [card_erase_of_mem hx₀Y₀, hcard_Y₀]; ring
                  _ = ∑ _x ∈ Y₀.erase x₀, 1 := by rw [sum_const, smul_eq_mul]
                  _ ≤ ∑ x ∈ Y₀.erase x₀, uf x := sum_le_sum fun x hx =>
                      hH_uf1 x ((hhs_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp (mem_erase.mp hx).2)))
              omega
            rw [List.sum_toFinset uf hY_nd] at hsum_gt
            change p < U_r at hsum_gt
            omega
          have hY_nd : (hs.take r).Nodup := hhs_nodup.sublist (List.take_sublist r hs)
          have hsub : (hs.take r).toFinset ⊆ valSet v (a - 1) := by
            intro x hx
            have hx_t := List.mem_toFinset.mp hx
            have hxXa : x ∈ Xa := (mem_filter.mp ((hhs_mem x).mp (List.mem_of_mem_take hx_t))).1
            have hval := hXa_val x hxXa
            have h1 := hall1 x hx_t
            have hclt := mixCoeff_lt hp a (a + 1) (v x)
            exact mem_filter.mpr ⟨mem_univ _, by rw [hval]; dsimp [uf] at h1; omega⟩
          have hge_p : p ≤ valCount v (a - 1) := by
            have h1 := card_le_card hsub
            rw [List.toFinset_card_of_nodup hY_nd, List.length_take] at h1
            change (min r hs.length) ≤ valCount v (a - 1) at h1
            omega
          have hlt_p := h2blocks (a - 1) (by omega) (by omega)
          omega
        omega
      · have hu2 : 2 ≤ uf xr := by have := hH_uf1 xr hxrH; omega
        have hkeyz : (uf xr : ℤ) + (r : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * (uf xr : ℤ) + 1 := by
          have hnn : (1 : ℤ) ≤ ((r : ℤ) - 2) * ((uf xr : ℤ) - 1) :=
            one_le_mul_of_one_le_of_one_le (by omega) (by omega)
          have hexp : ((r : ℤ) - 1) * (uf xr : ℤ) + 1 - ((uf xr : ℤ) + (r : ℤ)) =
              ((r : ℤ) - 2) * ((uf xr : ℤ) - 1) - 1 := by ring
          have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          rw [hsub]; linarith only [hnn, hexp]
        have hkey : uf xr + r ≤ (r - 1) * uf xr + 1 := by exact_mod_cast hkeyz
        omega
    -- Now find s ∈ [r, hs.length] with 2*p - ea ≤ U_s + s ≤ 2*p - 1 and U_s ≥ p!
    have hex_s : ∃ s, r ≤ s ∧ s ≤ hs.length ∧ 2 * p - ea ≤ ((hs.take s).map uf).sum + s ∧
        ((hs.take s).map uf).sum + s ≤ 2 * p - 1 := by
      by_cases h1 : 2 * p - ea ≤ U_r + r
      · exact ⟨r, le_refl _, hr_spec.1, h1, hDr_le⟩
      · have hex_ge : ∃ s ≤ hs.length, 2 * p - ea ≤ ((hs.take s).map uf).sum + s :=
          ⟨hs.length, le_refl _, by
            rw [List.take_length, hhs_sum]
            have hge := le_trans (le_max_right p (2 * p - ea)) hH_sum_u
            change 2 * p - ea ≤ ∑ x ∈ H, uf x at hge
            omega⟩
        let s := Nat.find hex_ge
        have hs_spec : s ≤ hs.length ∧ 2 * p - ea ≤ ((hs.take s).map uf).sum + s := Nat.find_spec hex_ge
        have hs_gt_r : r < s := by
          by_contra hle
          have hsum_le : ((hs.take s).map uf).sum ≤ U_r := list_sum_take_le hs uf (by omega)
          omega
        have hsm1_lt : s - 1 < hs.length := by omega
        have hsm1_lt_goal : ((hs.take (s - 1)).map uf).sum + (s - 1) < 2 * p - ea := by
          have hnot := Nat.find_min hex_ge (show s - 1 < s by omega)
          push Not at hnot; exact hnot (by omega)
        let xs := hs[s - 1]'hsm1_lt
        have htake_s : hs.take s = hs.take (s - 1) ++ [xs] := by
          have := List.take_succ_eq_append_getElem hsm1_lt
          rwa [show s - 1 + 1 = s by omega] at this
        have hstep : ((hs.take s).map uf).sum + s =
            (((hs.take (s - 1)).map uf).sum + (s - 1)) + df xs := by
          rw [htake_s, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hclt := mixCoeff_lt hp a (a + 1) (v xs)
          have huf1 := hH_uf1 xs ((hhs_mem xs).mp (List.getElem_mem hsm1_lt))
          dsimp [uf, df] at huf1 ⊢; omega
        have hds_lt : df xs < ea := (hH_df_lt xs ((hhs_mem xs).mp (List.getElem_mem hsm1_lt))).1
        exact ⟨s, by omega, hs_spec.1, hs_spec.2, by omega⟩
    obtain ⟨s, hrs, hs_le, hDs_ge, hDs_le⟩ := hex_s
    set U_s := ((hs.take s).map uf).sum
    have hUs_ge : p ≤ U_s := le_trans hr_spec.2 (list_sum_take_le hs uf hrs)
    let Y : Finset (Fin n) := (hs.take s).toFinset
    have hY_nd : (hs.take s).Nodup := hhs_nodup.sublist (List.take_sublist s hs)
    have hYcard : Y.card = s := by rw [List.toFinset_card_of_nodup hY_nd, List.length_take]; omega
    have hYXa : Y ⊆ Xa := fun x hx => (mem_filter.mp ((hhs_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))).1
    have hYX : Y ⊆ X := fun x hx => (mem_filter.mp (hYXa hx)).1
    have hY_sum_u : ∑ x ∈ Y, uf x = U_s := List.sum_toFinset _ hY_nd
    apply win_keep_a Y (2 * p - (U_s + s)) (U_s - p) (a - 1) hYX
      (card_pos.mp (by omega : 0 < Y.card)) (by omega) (by omega) _ (by omega)
    have hsumY : ∑ x ∈ Y, v x = (s : ℤ) * a - (U_s : ℤ) := by
      rw [sum_congr rfl (fun x hx => hXa_val x (hYXa hx)), sum_sub_distrib, sum_const,
          hYcard, nsmul_eq_mul, ← Nat.cast_sum, hY_sum_u]
    rw [hsumY]
    have h1 : ((2 * p - (U_s + s) : ℕ) : ℤ) = 2 * (p : ℤ) - (U_s : ℤ) - (s : ℤ) := by omega
    have h2 : ((U_s - p : ℕ) : ℤ) = (U_s : ℤ) - (p : ℤ) := by omega
    rw [h1, h2]; ring
  -- Subcase 3: H = ∅ (so Xa = L, ∑_{Xa} c ≤ p - 1)!
  have hH_empty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
  have hXa_eq_L : Xa = L := by rw [← hLH_eq, hH_empty, union_empty]
  have hC_tot_lt : ∑ u ∈ Xa, c u < p := by rwa [hXa_eq_L]
  -- Prove W_tot = ∑_{Xa} (c u + 1) ≥ p - eb!
  have hW_ge : p - eb ≤ (∑ u ∈ Xa, c u) + Xa.card := by
    by_cases hXb_emp : Xb = ∅
    · -- ea < c u₁ + c u₂ ≤ ∑_{Xa} c
      obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Xa.card)
      obtain ⟨u₂, hu₂, hne12⟩ := Finset.exists_mem_ne (by omega : 1 < Xa.card) u₁
      have hea_lt : ea < c u₁ + c u₂ := by
        by_contra hge
        have hle_p2 : c u₁ + c u₂ ≤ p - 2 := by
          have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ Xa := by
            intro u hu; rcases mem_insert.mp hu with rfl | h
            · exact hu₁
            · rw [mem_singleton.mp h]; exact hu₂
          have h3_exists : ∃ u₃ ∈ Xa, u₃ ∉ ({u₁, u₂} : Finset (Fin n)) := by
            have : 0 < (Xa \ {u₁, u₂}).card := by
              rw [card_sdiff_of_subset hsub, card_pair hne12.symm]; omega
            obtain ⟨u₃, hu₃⟩ := card_pos.mp this; exact ⟨u₃, (mem_sdiff.mp hu₃).1, (mem_sdiff.mp hu₃).2⟩
          obtain ⟨u₃, hu₃, hu₃_not⟩ := h3_exists
          have hsum3 : c u₁ + c u₂ + c u₃ ≤ ∑ u ∈ Xa, c u := by
            have hsub3 : insert u₃ {u₁, u₂} ⊆ Xa := insert_subset hu₃ hsub
            calc c u₁ + c u₂ + c u₃ = ∑ u ∈ insert u₃ {u₁, u₂}, c u := by
                  rw [sum_insert hu₃_not, sum_pair hne12.symm]; ring
              _ ≤ ∑ u ∈ Xa, c u := sum_le_sum_of_subset hsub3
          have := hXa_c_pos u₃ hu₃
          omega
        exact absurd hle_p2 (not_le.mpr (hpair2 u₁ hu₁ u₂ hu₂ hne12.symm (by omega)))
      have hpair_le : c u₁ + c u₂ ≤ ∑ u ∈ Xa, c u := by
        have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ Xa := by
          intro u hu; rcases mem_insert.mp hu with rfl | h
          · exact hu₁
          · rw [mem_singleton.mp h]; exact hu₂
        calc c u₁ + c u₂ = ∑ u ∈ ({u₁, u₂} : Finset (Fin n)), c u := (sum_pair hne12.symm).symm
          _ ≤ ∑ u ∈ Xa, c u := sum_le_sum_of_subset hsub
      have hXb0 : Xb.card = 0 := by rw [hXb_emp, card_empty]
      omega
    · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hXb_emp
      let c₀ := p - 1 - c y₀
      have hall_c₀ : ∀ x ∈ Xa, c x = c₀ := fun x hx => by
        have := hpair1 x hx y₀ hy₀; dsimp [c₀]; omega
      have hcy₀_lt : c y₀ < p := mixCoeff_lt hp a (a + 1) (v y₀)
      have hc₀_pos : 1 ≤ c₀ := by
        obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < Xa.card)
        rw [← hall_c₀ x₁ hx₁]; exact hXa_c_pos x₁ hx₁
      have hea_lt : ea < 2 * c₀ := by
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Xa.card)
        obtain ⟨u₂, hu₂, hne12⟩ := Finset.exists_mem_ne (by omega : 1 < Xa.card) u₁
        have hsum_c : ∑ u ∈ Xa, c u = Xa.card * c₀ := by
          rw [sum_eq_card_nsmul (b := c₀) hall_c₀, smul_eq_mul]
        have h2c_le : 2 * c₀ ≤ p - 2 := by
          have : 5 * c₀ ≤ Xa.card * c₀ := Nat.mul_le_mul_right c₀ hXa_card5
          omega
        by_contra hge
        exact absurd (by rw [hall_c₀ u₁ hu₁, hall_c₀ u₂ hu₂]; omega : c u₁ + c u₂ ≤ p - 2)
          (not_le.mpr (hpair2 u₁ hu₁ u₂ hu₂ hne12.symm (by rw [hall_c₀ u₁ hu₁, hall_c₀ u₂ hu₂]; omega)))
      have hXb_le : Xb.card + 5 ≤ Xa.card := by
        have hall_y : ∀ y ∈ Xb, c y = p - 1 - c₀ := fun y hy => by
          obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < Xa.card)
          have := hpair1 x₁ hx₁ y hy; have := hall_c₀ x₁ hx₁; omega
        have hsumXa : ∑ u ∈ Xa, ((p - 1 - c u : ℕ) : ℤ) = (Xa.card : ℤ) * ((p - 1 - c₀ : ℕ) : ℤ) := by
          rw [sum_eq_card_nsmul (b := ((p - 1 - c₀ : ℕ) : ℤ)) (fun u hu => by rw [hall_c₀ u hu]), nsmul_eq_mul]
        have hsumXb : ∑ u ∈ Xb, ((c u : ℤ) + 1) = (Xb.card : ℤ) * (((p - 1 - c₀ : ℕ) : ℤ) + 1) := by
          rw [sum_eq_card_nsmul (b := ((p - 1 - c₀ : ℕ) : ℤ) + 1) (fun u hu => by rw [hall_y u hu]), nsmul_eq_mul]
        rw [hsumXa, hsumXb] at hsum_Xa_ge
        have hpos_d : (1 : ℤ) ≤ ((p - 1 - c₀ : ℕ) : ℤ) := by
          have : 5 * c₀ ≤ p - 1 := by
            have hsum_c : ∑ u ∈ Xa, c u = Xa.card * c₀ := by
              rw [sum_eq_card_nsmul (b := c₀) hall_c₀, smul_eq_mul]
            have : 5 * c₀ ≤ Xa.card * c₀ := Nat.mul_le_mul_right c₀ hXa_card5
            omega
          omega
        set d0 : ℤ := ((p - 1 - c₀ : ℕ) : ℤ)
        have hd0_le : d0 ≤ (p : ℤ) - 1 := by dsimp [d0]; omega
        by_contra hlt
        have hdiff : (Xa.card : ℤ) - (Xb.card : ℤ) ≤ 4 := by omega
        have h1 : ((Xa.card : ℤ) - (Xb.card : ℤ)) * d0 ≤ 4 * d0 :=
          mul_le_mul_of_nonneg_right hdiff (by omega)
        have h2 : (4 * p + 1 : ℤ) ≤ ((Xa.card : ℤ) - (Xb.card : ℤ)) * d0 := by
          have : (0 : ℤ) ≤ (eb : ℤ) := Nat.cast_nonneg _
          have : (0 : ℤ) ≤ (Xb.card : ℤ) := Nat.cast_nonneg _
          linarith only [hsum_Xa_ge, this]
        linarith only [h1, h2, hd0_le]
      have hsum_c : ∑ u ∈ Xa, c u = Xa.card * c₀ := by
        rw [sum_eq_card_nsmul (b := c₀) hall_c₀, smul_eq_mul]
      rw [hsum_c]
      have hkey : 2 * Xa.card + 2 * c₀ ≤ Xa.card * c₀ + Xa.card + 2 := by
        have hnn : (0 : ℤ) ≤ ((Xa.card : ℤ) - 2) * ((c₀ : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        have hexp : (Xa.card : ℤ) * (c₀ : ℤ) + (Xa.card : ℤ) + 2 - (2 * (Xa.card : ℤ) + 2 * (c₀ : ℤ)) =
            ((Xa.card : ℤ) - 2) * ((c₀ : ℤ) - 1) := by ring
        have : ((Xa.card * c₀ : ℕ) : ℤ) = (Xa.card : ℤ) * (c₀ : ℤ) := Nat.cast_mul _ _
        linarith only [hnn, hexp, this]
      omega
  -- Now take prefix of Xa.toList!
  let xs : List (Fin n) := Xa.toList
  have hxs_nd : xs.Nodup := Xa.nodup_toList
  have hxs_mem : ∀ u, u ∈ xs ↔ u ∈ Xa := fun u => mem_toList
  let wf : Fin n → ℕ := fun u => c u + 1
  have hxs_sum_w : (xs.map wf).sum = (∑ u ∈ Xa, c u) + Xa.card := by
    rw [← List.sum_toFinset wf hxs_nd, show xs.toFinset = Xa by ext u; simp [xs],
        sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hex_k : ∃ k ≤ xs.length, p - eb ≤ ((xs.take k).map wf).sum :=
    ⟨xs.length, le_refl _, by rw [List.take_length, hxs_sum_w]; exact hW_ge⟩
  let k := Nat.find hex_k
  have hk_spec : k ≤ xs.length ∧ p - eb ≤ ((xs.take k).map wf).sum := Nat.find_spec hex_k
  have hk_min : ∀ t < k, ((xs.take t).map wf).sum < p - eb := fun t ht => by
    have hnot := Nat.find_min hex_k ht; push Not at hnot; exact hnot (by omega)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hle1 : k ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hk0 | hk1
    · rw [hk0, List.take_zero, List.map_nil, List.sum_nil] at hk_spec
      obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Xa.card)
      have := (hXa_c_le u₁ hu₁).2; have := hXa_c_pos u₁ hu₁; omega
    · have hpos : 0 < xs.length := by omega
      let u₁ := xs[0]'hpos
      have hu₁Xa : u₁ ∈ Xa := (hxs_mem u₁).mp (List.getElem_mem hpos)
      have htake1 : xs.take 1 = [u₁] := by
        simpa [u₁] using List.take_succ_eq_append_getElem hpos
      rw [hk1, htake1, List.map_singleton, List.sum_singleton] at hk_spec
      have := (hXa_c_le u₁ hu₁Xa).2; dsimp [wf] at hk_spec; omega
  set W_k := ((xs.take k).map wf).sum
  set C_k := ((xs.take k).map c).sum
  have hWk_eq : W_k = C_k + k := by
    have hnd : (xs.take k).Nodup := hxs_nd.sublist (List.take_sublist k xs)
    have h1 : W_k = ∑ u ∈ (xs.take k).toFinset, (c u + 1) := (List.sum_toFinset wf hnd).symm
    have h2 : C_k = ∑ u ∈ (xs.take k).toFinset, c u := (List.sum_toFinset c hnd).symm
    have hcard : (xs.take k).toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, List.length_take]; omega
    rw [h1, sum_add_distrib, sum_const, hcard, smul_eq_mul, mul_one, ← h2]
  have hCk_lt : C_k < p := by
    have hle : C_k ≤ (xs.map c).sum := by
      have h := list_sum_take_le xs c hk_spec.1
      rwa [List.take_length] at h
    rw [← List.sum_toFinset c hxs_nd, show xs.toFinset = Xa by ext u; simp [xs]] at hle
    change C_k ≤ ∑ u ∈ Xa, c u at hle
    omega
  by_cases hWk_le : W_k ≤ p
  · -- 1-move keeping B! Y = (xs.take k).toFinset, ia = C_k, jb = p - W_k ≤ eb, μ = a - (k - 1) ≠ a + 1!
    let Y := (xs.take k).toFinset
    have hnd : (xs.take k).Nodup := hxs_nd.sublist (List.take_sublist k xs)
    have hYcard : Y.card = k := by rw [List.toFinset_card_of_nodup hnd, List.length_take]; omega
    have hYXa : Y ⊆ Xa := fun u hu => (hxs_mem u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    have hYX : Y ⊆ X := fun u hu => (mem_filter.mp (hYXa hu)).1
    have hYsum_c : ∑ u ∈ Y, c u = C_k := List.sum_toFinset c hnd
    apply win_keep_b Y C_k (p - W_k) (a - ((k - 1 : ℕ) : ℤ)) hYX
      (card_pos.mp (by omega : 0 < Y.card)) (by omega) (by omega) _ (by omega)
    have hsumY : ∑ u ∈ Y, v u = (k : ℤ) * a - (k : ℤ) * ((p : ℤ) - 1) + (C_k : ℤ) := by
      have h1 : ∀ u ∈ Y, v u = a - ((p : ℤ) - 1) + (c u : ℤ) := fun u hu => by
        rw [hXa_val u (hYXa hu)]
        have hclt : c u < p := mixCoeff_lt hp a (a + 1) (v u)
        have : ((p - 1 - c u : ℕ) : ℤ) = (p : ℤ) - 1 - (c u : ℤ) := by omega
        rw [this]; ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
          hYcard, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum, hYsum_c]
    rw [hsumY]
    have h1 : ((p - W_k : ℕ) : ℤ) = (p : ℤ) - (C_k : ℤ) - (k : ℤ) := by omega
    have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [h1, h2]; ring
  · -- W_k ≥ p + 1 ⇒ k ≥ 3! 2-move with Y₁ = {1..k-1} (μ₁ = a - (k - 2)) and Y₂ = {xk} (μ₂ = a ≠ μ₁)!
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2_eq : k = 2 := by omega
      have hsub : (xs.take 2).toFinset ⊆ Xa := fun u hu => (hxs_mem u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
      have hnd2 : (xs.take 2).Nodup := hxs_nd.sublist (List.take_sublist 2 xs)
      have hcard2 : (xs.take 2).toFinset.card = 2 := by rw [List.toFinset_card_of_nodup hnd2, List.length_take]; omega
      have hrem : 3 ≤ (Xa \ (xs.take 2).toFinset).card := by
        rw [card_sdiff_of_subset hsub, hcard2]; omega
      have hrem_sum : 3 ≤ ∑ u ∈ Xa \ (xs.take 2).toFinset, c u := by
        calc 3 ≤ (Xa \ (xs.take 2).toFinset).card * 1 := by omega
          _ = ∑ _u ∈ Xa \ (xs.take 2).toFinset, 1 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ Xa \ (xs.take 2).toFinset, c u := sum_le_sum fun u hu => hXa_c_pos u (mem_sdiff.mp hu).1
      have hsplit := sum_sdiff hsub (f := c)
      have hC2 : C_k = ∑ u ∈ (xs.take 2).toFinset, c u := by
        dsimp [C_k]; rw [hk2_eq, List.sum_toFinset c hnd2]
      omega
    have hkm1_lt : k - 1 < xs.length := by omega
    let xk : Fin n := xs[k - 1]'hkm1_lt
    have hxkXa : xk ∈ Xa := (hxs_mem xk).mp (List.getElem_mem hkm1_lt)
    have htake_k : xs.take k = xs.take (k - 1) ++ [xk] := by
      have := List.take_succ_eq_append_getElem hkm1_lt
      rwa [show k - 1 + 1 = k by omega] at this
    set W_prev := ((xs.take (k - 1)).map wf).sum
    set C_prev := ((xs.take (k - 1)).map c).sum
    have hW_prev_lt : W_prev < p - eb := hk_min (k - 1) (by omega)
    have hW_prev_eq : W_prev = C_prev + (k - 1) := by
      have hnd : (xs.take (k - 1)).Nodup := hxs_nd.sublist (List.take_sublist (k - 1) xs)
      have h1 : W_prev = ∑ u ∈ (xs.take (k - 1)).toFinset, (c u + 1) := (List.sum_toFinset wf hnd).symm
      have h2 : C_prev = ∑ u ∈ (xs.take (k - 1)).toFinset, c u := (List.sum_toFinset c hnd).symm
      have hcard : (xs.take (k - 1)).toFinset.card = k - 1 := by rw [List.toFinset_card_of_nodup hnd, List.length_take]; omega
      rw [h1, sum_add_distrib, sum_const, hcard, smul_eq_mul, mul_one, ← h2]
    have hWk_split : W_k = W_prev + (c xk + 1) := by
      dsimp [W_k, W_prev]; rw [htake_k, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hCk_split : C_k = C_prev + c xk := by
      dsimp [C_k, C_prev]; rw [htake_k, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    let Y₁ := (xs.take (k - 1)).toFinset
    let Y₂ : Finset (Fin n) := {xk}
    have hnd1 : (xs.take (k - 1)).Nodup := hxs_nd.sublist (List.take_sublist (k - 1) xs)
    have hY₁card : Y₁.card = k - 1 := by rw [List.toFinset_card_of_nodup hnd1, List.length_take]; omega
    have hdisY : Disjoint Y₁ Y₂ := by
      rw [disjoint_singleton_right]; intro hmem
      have h1 : xk ∈ xs.take (k - 1) := List.mem_toFinset.mp hmem
      have hnd_k : (xs.take k).Nodup := hxs_nd.sublist (List.take_sublist k xs)
      rw [htake_k, List.nodup_append] at hnd_k
      exact hnd_k.2.2 xk h1 xk (List.mem_singleton_self _) rfl
    have hY₁Xa : Y₁ ⊆ Xa := fun u hu => (hxs_mem u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    have hY₁prop : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ a + 1 := fun u hu => (mem_filter.mp (mem_filter.mp (hY₁Xa hu)).1).2
    have hY₂prop : ∀ u ∈ Y₂, v u ≠ a ∧ v u ≠ a + 1 := fun u hu => by
      rw [mem_singleton.mp hu]; exact (mem_filter.mp (mem_filter.mp hxkXa).1).2
    let ia₁ := C_prev
    let jb₁ := p - W_prev
    let ia₂ := c xk
    let jb₂ := p - 1 - c xk
    have hcxk_lt : c xk < p := mixCoeff_lt hp a (a + 1) (v xk)
    have hia_tot : ia₁ + ia₂ < valCount v a := by dsimp [ia₁, ia₂]; omega
    have hjb_tot : jb₁ + jb₂ < valCount v (a + 1) := by dsimp [jb₁, jb₂]; omega
    obtain ⟨S₁, S₂, hdisS, hS₁card, hS₂card, hsumS₁, hsumS₂, hSX, hArem, hBrem⟩ :=
      mk_two_block_sets (by omega : a ≠ a + 1) hdisY hY₁prop hY₂prop (le_of_lt hia_tot) (le_of_lt hjb_tot)
    have hS₁p : S₁.card = p := by omega
    have hS₂p : S₂.card = p := by rw [hS₂card, card_singleton]; omega
    have hY₁sum_c : ∑ u ∈ Y₁, c u = C_prev := List.sum_toFinset c hnd1
    have hsumS₁' : ∑ u ∈ S₁, v u = (p : ℤ) * (a - ((k - 2 : ℕ) : ℤ)) := by
      rw [hsumS₁]
      have hsumY₁ : ∑ u ∈ Y₁, v u = ((k - 1 : ℕ) : ℤ) * a - ((k - 1 : ℕ) : ℤ) * ((p : ℤ) - 1) + (C_prev : ℤ) := by
        have h1 : ∀ u ∈ Y₁, v u = a - ((p : ℤ) - 1) + (c u : ℤ) := fun u hu => by
          rw [hXa_val u (hY₁Xa hu)]
          have hclt : c u < p := mixCoeff_lt hp a (a + 1) (v u)
          have : ((p - 1 - c u : ℕ) : ℤ) = (p : ℤ) - 1 - (c u : ℤ) := by omega
          rw [this]; ring
        rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
            hY₁card, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum, hY₁sum_c]
      rw [hsumY₁]
      have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have h3 : (jb₁ : ℤ) = (p : ℤ) - (C_prev : ℤ) - ((k : ℤ) - 1) := by dsimp [jb₁]; omega
      rw [h1, h2, h3]; dsimp [ia₁]; ring
    have hsumS₂' : ∑ u ∈ S₂, v u = (p : ℤ) * a := by
      rw [hsumS₂, sum_singleton]
      have hspec := mixMean_spec hp hnd (v xk)
      rw [(mem_filter.mp hxkXa).2] at hspec
      exact hspec.symm
    obtain ⟨x₁, hx₁Y₁⟩ := card_pos.mp (by omega : 0 < Y₁.card)
    have hx₁S₁ : x₁ ∈ S₁ := (hSX x₁ (hY₁prop x₁ hx₁Y₁).1 (hY₁prop x₁ hx₁Y₁).2).1.mpr hx₁Y₁
    have hne₁ := pset_nonconst_of_mem_X h2blocks hS₁p hx₁S₁ (hY₁prop x₁ hx₁Y₁).1 (hY₁prop x₁ hx₁Y₁).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ (S₁ ∪ S₂)).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v (a + 1) \ (S₁ ∪ S₂)).card)
    apply two_pmove_inv hp hv hdisS hS₁p hS₂p hsumS₁' hsumS₂' hne₁ (by omega)
    intro r hr
    refine ⟨ya, yb, ?_⟩
    have hya1 : ya ∉ S₁ := fun h => (mem_sdiff.mp hya).2 (mem_union_left _ h)
    have hya2 : ya ∉ S₂ := fun h => (mem_sdiff.mp hya).2 (mem_union_right _ h)
    have hyb1 : yb ∉ S₁ := fun h => (mem_sdiff.mp hyb).2 (mem_union_left _ h)
    have hyb2 : yb ∉ S₂ := fun h => (mem_sdiff.mp hyb).2 (mem_union_right _ h)
    have h1 : imove S₂ (imove S₁ v (a - ((k - 2 : ℕ) : ℤ))) a ya = a := by
      simp [imove, hya1, hya2, (mem_filter.mp (mem_sdiff.mp hya).1).2]
    have h2 : imove S₂ (imove S₁ v (a - ((k - 2 : ℕ) : ℤ))) a yb = a + 1 := by
      simp [imove, hyb1, hyb2, (mem_filter.mp (mem_sdiff.mp hyb).1).2]
    rw [h1, h2]; exact hF_ne r hr

/- Full Step 3.2: Branch I (all x ∈ X have mixMean ∈ {a, b}). -/
lemma two_blocks_branch1 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = 1)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hbr1 : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      mixMean p a b (v u) = a ∨ mixMean p a b (v u) = b)
    (hblk_a : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      mixMean p a b (v u) = a →
      mixCoeff p a b (v u) ≤ valCount v a - p ∧
      mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2)
    (hblk_b : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      mixMean p a b (v u) = b →
      p - 1 - mixCoeff p a b (v u) ≤ valCount v b - p ∧
      valCount v a - p + 1 ≤ mixCoeff p a b (v u)) :
    Descends p q n v := by
  by_cases hXemp : ∀ u : Fin n, v u = a ∨ v u = b
  · exact two_blocks_X_empty hp hq op hpq hn hv hgcd hab ha0 hb0 hnd ha hb hXemp
  push Not at hXemp
  obtain ⟨x₀, hx₀a, hx₀b⟩ := hXemp
  -- Show (b - a) ∣ (v u - a) for ALL u : Fin n!
  have hdvd_all : ∀ u : Fin n, (b - a) ∣ (v u - a) := by
    intro u
    by_cases hua : v u = a
    · rw [hua, sub_self]; exact dvd_zero _
    by_cases hub : v u = b
    · rw [hub]
    rcases hbr1 u hua hub with hma | hmb
    · have hspec := mixMean_spec hp hnd (v u)
      have hclt := mixCoeff_lt hp a b (v u)
      rw [hma] at hspec
      have hsum : (mixCoeff p a b (v u) : ℤ) + ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      exact ⟨-(((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ)), by linear_combination -hspec - a * hsum⟩
    · have hspec := mixMean_spec hp hnd (v u)
      have hclt := mixCoeff_lt hp a b (v u)
      rw [hmb] at hspec
      have hsum : (mixCoeff p a b (v u) : ℤ) + ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      exact ⟨(mixCoeff p a b (v u) : ℤ) + 1, by linear_combination -hspec - b * hsum⟩
  -- Deduce (b - a) ∣ n!
  have hdvd_na : (b - a) ∣ (n : ℤ) * a := by
    have h1 : (n : ℤ) * a = -(∑ u : Fin n, (v u - a)) := by
      rw [sum_sub_distrib, hv.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1]
    exact dvd_neg.mpr (Finset.dvd_sum fun u _ => hdvd_all u)
  have hcop : Nat.Coprime (b - a).natAbs a.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (b - a).natAbs a.natAbs ∣ Finset.univ.gcd (fun i => (v i).natAbs) := by
      apply Finset.dvd_gcd; intro u _
      have hd1 : (Nat.gcd (b - a).natAbs a.natAbs : ℤ) ∣ v u - a :=
        dvd_trans (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) (hdvd_all u)
      have hd2 : (Nat.gcd (b - a).natAbs a.natAbs : ℤ) ∣ a :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hd3 : (Nat.gcd (b - a).natAbs a.natAbs : ℤ) ∣ v u := by
        have := dvd_add hd1 hd2; simpa using this
      exact Int.natCast_dvd.mp hd3
    rw [hgcd] at hd; exact Nat.dvd_one.mp hd
  have hdn : (b - a).natAbs ∣ n := by
    have h1 : (b - a).natAbs ∣ n * a.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_na
    exact hcop.dvd_of_dvd_mul_right h1
  have hall_q : ∀ r : ℕ, r.Prime → r ∣ (b - a).natAbs → r = q := by
    intro r hrp hrd
    by_contra hrneq
    have hrnep : r ≠ p := fun h => hnd (Int.natCast_dvd.mpr (h ▸ hrd))
    have hrF : r ∈ FSet p q n :=
      mem_erase.mpr ⟨hrneq, mem_erase.mpr ⟨hrnep, Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd hdn, by omega⟩⟩⟩
    obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 r hrF
    have hall : ∀ u, (v u : ZMod r) = a := fun u => by
      apply sub_eq_zero.mp; rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (Int.natCast_dvd.mpr hrd) (hdvd_all u))
    exact hu12 ((hall u₁).trans (hall u₂).symm)
  have hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ (b : ZMod r) := by
    intro r hr heq
    obtain ⟨hrp, _, _, hrneq⟩ := mem_FSet_props hr
    have hd : (r : ℤ) ∣ b - a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr heq.symm)
    exact hrneq (hall_q r hrp (Int.natCast_dvd.mp hd))
  by_cases hq_ba : q ∣ (b - a).natAbs
  · exact two_blocks_q_congruent hp hq op hpq hn hv hab ha hb
      (fun u => dvd_trans (Int.natCast_dvd.mpr hq_ba) (hdvd_all u))
      (dvd_trans hq_ba hdn) hF_ne hx₀a hx₀b
  · have hba1 : b = a + 1 := by
      have hnat1 : (b - a).natAbs = 1 := by
        by_contra hne1
        obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
        exact hq_ba (hall_q r hrp hrd ▸ hrd)
      omega
    subst hba1
    by_cases ha1 : 1 ≤ a
    · exact two_blocks_branch1_D1_pos hp op hn hv h2blocks ha1 ha hb hF_ne hbr1 hblk_a hblk_b
    · have hneg1 : 1 ≤ -(a + 1) := by omega
      apply descends_neg
      have hneg_eq : -(a + 1) + 1 = -a := by ring
      have hnd' : ¬((p : ℤ) ∣ (a + 1) - a) := by
        have := hp.two_le
        rw [show (a + 1) - a = 1 by ring]; intro h; have := Int.le_of_dvd (by omega) h; omega
      refine two_blocks_branch1_D1_pos hp op hn (inv_neg hv) ?_ hneg1
        (by rw [valCount_neg]; exact hb) (by rw [hneg_eq, valCount_neg]; exact ha) ?_ ?_ ?_ ?_
      · intro z hz1 hz2
        have h := h2blocks (-z) (by omega) (by omega)
        rwa [← valCount_neg, neg_neg] at h
      · intro r hr heq
        apply hF_ne r hr
        rw [hneg_eq] at heq
        push_cast at heq ⊢
        exact (neg_inj.mp heq).symm
      · intro u hu1 hu2
        rw [hneg_eq] at hu2 ⊢
        rcases hbr1 u (by omega) (by omega) with hma | hmb
        · right; rw [mixMean_neg hp hnd' (v u), hma]
        · left; rw [mixMean_neg hp hnd' (v u), hmb]
      · intro u hu1 hu2 hmu
        rw [hneg_eq] at hu2 hmu ⊢
        rw [mixMean_neg hp hnd' (v u)] at hmu
        have hmb : mixMean p a (a + 1) (v u) = a + 1 := by omega
        have h := hblk_b u (by omega) (by omega) hmb
        rw [mixCoeff_neg hp hnd' (v u), valCount_neg, valCount_neg]
        have hclt := mixCoeff_lt hp a (a + 1) (v u)
        omega
      · intro u hu1 hu2 hmu
        rw [hneg_eq] at hu2 hmu ⊢
        rw [mixMean_neg hp hnd' (v u)] at hmu
        have hma : mixMean p a (a + 1) (v u) = a := by omega
        have h := hblk_a u (by omega) (by omega) hma
        rw [mixCoeff_neg hp hnd' (v u), valCount_neg, valCount_neg]
        have hclt := mixCoeff_lt hp a (a + 1) (v u)
        have hp2 := hp.two_le
        omega

/- =========================================================================
   Prime-product bounds for F_bad (used in Steps 3.3, 3.4, 3.5).
   ========================================================================= -/

lemma prod_primes_dvd_of_forall {F : Finset ℕ} {n : ℕ}
    (hF : ∀ r ∈ F, r.Prime ∧ r ∣ n) : (∏ r ∈ F, r) ∣ n := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
    rw [prod_insert hrs]
    have hr := hF r (mem_insert_self r s)
    have hs : (∏ x ∈ s, x) ∣ n := ih fun x hx => hF x (mem_insert_of_mem hx)
    have hcop : Nat.Coprime r (∏ x ∈ s, x) := by
      refine Nat.Coprime.prod_right fun x hx => ?_
      have hx' := hF x (mem_insert_of_mem hx)
      exact (Nat.coprime_primes hr.1 hx'.1).mpr (fun h => hrs (h ▸ hx))
    exact hcop.mul_dvd_of_dvd_of_dvd hr.2 hs

lemma seven_pow_ge_add_three (k : ℕ) (hk : 1 ≤ k) : k + 3 ≤ 7 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have ih' := ih (by omega)
      rw [pow_succ]; omega

lemma prime_prod_ge_30_mul_card {F : Finset ℕ} (hF : ∀ r ∈ F, r.Prime) (h4 : 4 ≤ F.card) :
    30 * F.card ≤ ∏ r ∈ F, r := by
  classical
  let S3 : Finset ℕ := {2, 3, 5}
  let F₁ := F ∩ S3
  let F₂ := F \ S3
  have hdis : Disjoint F₁ F₂ := by
    rw [disjoint_left]; intro r h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hunion : F₁ ∪ F₂ = F := by ext r; by_cases hr : r ∈ S3 <;> simp [F₁, F₂, hr]
  have hcard : F₁.card + F₂.card = F.card := by
    rw [← card_union_of_disjoint hdis, hunion]
  have hprod : ∏ r ∈ F, r = (∏ r ∈ F₁, r) * (∏ r ∈ F₂, r) := by
    rw [← hunion, prod_union hdis]
  have hF₁_le : F₁.card ≤ 3 := le_trans (card_le_card inter_subset_right) (by decide)
  have hF₂_ge7 : ∀ r ∈ F₂, 7 ≤ r := by
    intro r hr
    have hrp := hF r (mem_sdiff.mp hr).1
    have hrn := (mem_sdiff.mp hr).2
    have h2 : r ≠ 2 := fun h => hrn (by simp [S3, h])
    have h3 : r ≠ 3 := fun h => hrn (by simp [S3, h])
    have h5 : r ≠ 5 := fun h => hrn (by simp [S3, h])
    have h4' : r ≠ 4 := fun h => by rw [h] at hrp; norm_num at hrp
    have h6 : r ≠ 6 := fun h => by rw [h] at hrp; norm_num at hrp
    have := hrp.two_le; omega
  have hprod₂ : 7 ^ F₂.card ≤ ∏ r ∈ F₂, r := by
    calc 7 ^ F₂.card = ∏ _r ∈ F₂, 7 := by rw [prod_const]
      _ ≤ ∏ r ∈ F₂, r := prod_le_prod' fun r hr => hF₂_ge7 r hr
  have hpow_d : F.card ≤ 7 ^ (F.card - 3) := by
    have := seven_pow_ge_add_three (F.card - 3) (by omega); omega
  rw [hprod]
  have hcase : F₁.card = 0 ∨ F₁.card = 1 ∨ F₁.card = 2 ∨ F₁.card = 3 := by omega
  rcases hcase with h0 | h1 | h2 | h3
  · have hF₂c : F₂.card = F.card := by omega
    have h1' : 1 ≤ ∏ r ∈ F₁, r := by rw [card_eq_zero.mp h0, prod_empty]
    have hpow : 7 ^ F₂.card = 7 ^ 3 * 7 ^ (F.card - 3) := by
      rw [← pow_add, show 3 + (F.card - 3) = F₂.card by omega]
    have h30 : 30 * F.card ≤ 1 * (7 ^ F₂.card) := by rw [hpow]; norm_num at *; omega
    exact le_trans h30 (Nat.mul_le_mul h1' hprod₂)
  · obtain ⟨r₁, hr₁⟩ := card_eq_one.mp h1
    have hr₁_in : r₁ ∈ F₁ := by rw [hr₁]; exact mem_singleton_self r₁
    have hr₁p := hF r₁ (mem_inter.mp hr₁_in).1
    have hprod₁ : 2 ≤ ∏ r ∈ F₁, r := by rw [hr₁, prod_singleton]; exact hr₁p.two_le
    have hpow : 7 ^ F₂.card = 7 ^ 2 * 7 ^ (F.card - 3) := by
      rw [← pow_add, show 2 + (F.card - 3) = F₂.card by omega]
    have h30 : 30 * F.card ≤ 2 * (7 ^ F₂.card) := by rw [hpow]; norm_num at *; omega
    exact le_trans h30 (Nat.mul_le_mul hprod₁ hprod₂)
  · obtain ⟨r₁, r₂, hne, hr12⟩ := card_eq_two.mp h2
    have hr₁_in : r₁ ∈ F₁ := by rw [hr12]; exact mem_insert_self _ _
    have hr₂_in : r₂ ∈ F₁ := by rw [hr12]; exact mem_insert_of_mem (mem_singleton_self _)
    have hr₁p := hF r₁ (mem_inter.mp hr₁_in).1
    have hr₂p := hF r₂ (mem_inter.mp hr₂_in).1
    have hprod₁ : 6 ≤ ∏ r ∈ F₁, r := by
      rw [hr12, prod_pair hne]
      have := hr₁p.two_le; have := hr₂p.two_le
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.mul_le_mul (show 2 ≤ r₁ by omega) (show 3 ≤ r₂ by omega)
      · rw [mul_comm]; exact Nat.mul_le_mul (show 2 ≤ r₂ by omega) (show 3 ≤ r₁ by omega)
    have hpow : 7 ^ F₂.card = 7 * 7 ^ (F.card - 3) := by
      rw [← pow_succ', show F.card - 3 + 1 = F₂.card by omega]
    have h30 : 30 * F.card ≤ 6 * (7 ^ F₂.card) := by rw [hpow]; omega
    exact le_trans h30 (Nat.mul_le_mul hprod₁ hprod₂)
  · have hF₁_eq : F₁ = S3 := eq_of_subset_of_card_le inter_subset_right (by rw [h3]; decide)
    have hprod₁ : ∏ r ∈ F₁, r = 30 := by rw [hF₁_eq]; decide
    have hF₂c : F₂.card = F.card - 3 := by omega
    rw [hprod₁]
    exact le_trans (Nat.mul_le_mul_left 30 hpow_d) (Nat.mul_le_mul_left 30 (hF₂c ▸ hprod₂))

lemma prime_prod_ge_70_of_no3 {F : Finset ℕ} (hF : ∀ r ∈ F, r.Prime)
    (h3 : 3 ≤ F.card) (hno3 : 3 ∉ F) : 70 ≤ ∏ r ∈ F, r := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
  have hle_prod : ∏ r ∈ T, r ≤ ∏ r ∈ F, r :=
    prod_le_prod_of_subset_of_one_le' hTsub fun r hr _ => (hF r hr).one_lt.le
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
  have hcard2 : (T.erase a).card = 2 := by rw [card_erase_of_mem ha, hTcard]
  obtain ⟨b, c, hbc, heq2⟩ := card_eq_two.mp hcard2
  have hbT : b ∈ T := (mem_erase.mp (by rw [heq2]; exact mem_insert_self _ _)).2
  have hcT : c ∈ T := (mem_erase.mp (by rw [heq2]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hab : a ≠ b := (mem_erase.mp (by rw [heq2]; exact mem_insert_self _ _)).1.symm
  have hac : a ≠ c := (mem_erase.mp (by rw [heq2]; exact mem_insert_of_mem (mem_singleton_self _))).1.symm
  have hTeq : T = {a, b, c} := by
    rw [← insert_erase ha, heq2]
  have hprodT : ∏ r ∈ T, r = a * b * c := by
    rw [hTeq, prod_insert (by simp [hab, hac]), prod_pair hbc]; ring
  have hbad : ∀ x ∈ T, 2 ≤ x ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 6 := by
    intro x hx
    have hxp := hF x (hTsub hx)
    refine ⟨hxp.two_le, fun h => hno3 (h ▸ hTsub hx),
      fun h => by rw [h] at hxp; norm_num at hxp,
      fun h => by rw [h] at hxp; norm_num at hxp⟩
  have ha' := hbad a ha; have hb' := hbad b hbT; have hc' := hbad c hcT
  -- Order a, b, c: product of 3 distinct elements from {2, 5, 7, 8, ...} is ≥ 2 * 5 * 7 = 70!
  have h70 : 70 ≤ a * b * c := by
    have hord : ∀ x y z : ℕ, x < y → y < z →
        (2 ≤ x ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 6) →
        (2 ≤ y ∧ y ≠ 3 ∧ y ≠ 4 ∧ y ≠ 6) →
        (2 ≤ z ∧ z ≠ 3 ∧ z ≠ 4 ∧ z ≠ 6) → 70 ≤ x * y * z := by
      intro x y z hxy hyz hx hy hz
      have hx2 : 2 ≤ x := hx.1
      have hy5 : 5 ≤ y := by omega
      have hz7 : 7 ≤ z := by omega
      calc 70 = 2 * 5 * 7 := by norm_num
        _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx2 hy5) hz7
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact hord a b c h1 h2 ha' hb' hc'
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · have := hord a c b h3 h2 ha' hc' hb'; linarith
        · have := hord c a b h3 h1 hc' ha' hb'; linarith
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · have := hord b a c h1 h2 hb' ha' hc'; linarith
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · have := hord b c a h3 h2 hb' hc' ha'; linarith
        · have := hord c b a h3 h1 hc' hb' ha'; linarith
  omega

/- =========================================================================
   Step 3.3: p = 3, Branch II (X_γ ≠ ∅, so valCount v a = 3, valCount v b = 3).
   ========================================================================= -/
lemma two_blocks_p3 {q n : ℕ} (_hq : q.Prime) (_hpq : 3 < q) (hn : 9 < n)
    {v : Fin n → ℤ} (hv : Inv 3 q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < 3)
    (hab : a < b) (hnd : ¬((3 : ℤ) ∣ b - a))
    (ha : valCount v a = 3) (hb : valCount v b = 3)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixCoeff 3 a b (v u) = 0 ∧ mixMean 3 a b (v u) = a) ∨
      (mixCoeff 3 a b (v u) = 2 ∧ mixMean 3 a b (v u) = b) ∨
      mixCoeff 3 a b (v u) = 1) :
    Descends 3 q n v := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  let X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ b
  let Xa := X.filter fun u => mixCoeff 3 a b (v u) = 0
  let Xb := X.filter fun u => mixCoeff 3 a b (v u) = 2
  let Xg := X.filter fun u => mixCoeff 3 a b (v u) = 1
  have hX_card : X.card = n - 6 := by
    have hdis_ab : Disjoint (valSet v a) (valSet v b) := by
      rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
    have hdis_ABX : Disjoint (valSet v a ∪ valSet v b) X := by
      rw [disjoint_left]; intro u h1 h2
      rcases mem_union.mp h1 with hA | hB
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
    have hunion : valSet v a ∪ valSet v b ∪ X = Finset.univ := by
      ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h1 : v u = a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v u = b
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, card_univ, Fintype.card_fin] at hc
    change valCount v a + valCount v b + X.card = n at hc; omega
  have hXa_val : ∀ u ∈ Xa, v u = 3 * a - 2 * b := by
    intro u hu
    have huX := (mem_filter.mp hu).1
    have hc0 := (mem_filter.mp hu).2
    have hspec := mixMean_spec hp3 hnd (v u)
    rcases hsingle u (mem_filter.mp huX).2.1 (mem_filter.mp huX).2.2 with ⟨_, hm⟩ | ⟨hc2, _⟩ | hc1
    · rw [hc0, hm] at hspec; norm_num at hspec; linarith
    · omega
    · omega
  have hXb_val : ∀ u ∈ Xb, v u = 3 * b - 2 * a := by
    intro u hu
    have huX := (mem_filter.mp hu).1
    have hc2 := (mem_filter.mp hu).2
    have hspec := mixMean_spec hp3 hnd (v u)
    rcases hsingle u (mem_filter.mp huX).2.1 (mem_filter.mp huX).2.2 with ⟨hc0, _⟩ | ⟨_, hm⟩ | hc1
    · omega
    · rw [hc2, hm] at hspec; norm_num at hspec; linarith
    · omega
  have hXg_spec : ∀ u ∈ Xg, v u + a + b = 3 * mixMean 3 a b (v u) := by
    intro u hu
    have hc1 := (mem_filter.mp hu).2
    have hspec := mixMean_spec hp3 hnd (v u)
    rw [hc1] at hspec; norm_num at hspec; linarith
  -- Quick win 1: |Xa| ≥ 2 ⇒ S = {x₁, x₂, b} keeps all 3 of A, leaves 2 of B, F-safe!
  by_cases hXa2 : 2 ≤ Xa.card
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := one_lt_card.mp (by omega : 1 < Xa.card)
    have hYprop : ∀ u ∈ ({x₁, x₂} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
      rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp (mem_filter.mp hx₁).1).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp (mem_filter.mp hx₂).1).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ b) hYprop (show 0 ≤ valCount v a by omega) (show 1 ≤ valCount v b by omega)
    have hS3 : S.card = 3 := by rw [hScard, card_pair hne12]
    have hsumS' : ∑ u ∈ S, v u = (3 : ℤ) * (2 * a - b) := by
      rw [hsumS, sum_pair hne12, hXa_val x₁ hx₁, hXa_val x₂ hx₂]; norm_num; ring
    have hx₁S : x₁ ∈ S := (hSX x₁ (hYprop x₁ (mem_insert_self _ _)).1 (hYprop x₁ (mem_insert_self _ _)).2).mpr (mem_insert_self _ _)
    have hne := pset_nonconst_of_mem_X h2blocks hS3 hx₁S (hYprop x₁ (mem_insert_self _ _)).1 (hYprop x₁ (mem_insert_self _ _)).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    apply single_pmove_inv hp3 hv hS3 hsumS' hne (by omega : 3 ≤ (valSet v a \ S).card) (by omega : 2 * a - b ≠ a)
    intro r hr
    by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
            (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
    · push Not at habr
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
      let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
      have h2bad : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
      obtain ⟨u, huBad⟩ := card_pos.mp (by omega : 0 < Bad.card)
      have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
      have hua : v u ≠ a := fun h => hu_ne (by rw [h])
      have hub : v u ≠ b := fun h => hu_ne (by rw [h, ← habr])
      have huS : u ∉ S := by
        intro hmem
        have hu12 := (hSX u hua hub).mp hmem
        rcases mem_insert.mp hu12 with heq | h
        · rw [heq] at hu_ne; apply hu_ne; rw [hXa_val x₁ hx₁]; push_cast; rw [← habr]; ring
        · rw [mem_singleton.mp h] at hu_ne; apply hu_ne; rw [hXa_val x₂ hx₂]; push_cast; rw [← habr]; ring
      refine ⟨u, ya, ?_⟩
      simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu_ne]
  -- Quick win 1b: |Xb| ≥ 2 ⇒ symmetric S = {x₁, x₂, a} keeps all 3 of B!
  by_cases hXb2 : 2 ≤ Xb.card
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := one_lt_card.mp (by omega : 1 < Xb.card)
    have hYprop : ∀ u ∈ ({x₁, x₂} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
      rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp (mem_filter.mp hx₁).1).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp (mem_filter.mp hx₂).1).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ b) hYprop (show 1 ≤ valCount v a by omega) (show 0 ≤ valCount v b by omega)
    have hS3 : S.card = 3 := by rw [hScard, card_pair hne12]
    have hsumS' : ∑ u ∈ S, v u = (3 : ℤ) * (2 * b - a) := by
      rw [hsumS, sum_pair hne12, hXb_val x₁ hx₁, hXb_val x₂ hx₂]; norm_num; ring
    have hx₁S : x₁ ∈ S := (hSX x₁ (hYprop x₁ (mem_insert_self _ _)).1 (hYprop x₁ (mem_insert_self _ _)).2).mpr (mem_insert_self _ _)
    have hne := pset_nonconst_of_mem_X h2blocks hS3 hx₁S (hYprop x₁ (mem_insert_self _ _)).1 (hYprop x₁ (mem_insert_self _ _)).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    apply single_pmove_inv hp3 hv hS3 hsumS' hne (by omega : 3 ≤ (valSet v b \ S).card) (by omega : 2 * b - a ≠ b)
    intro r hr
    by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
            (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
    · push Not at habr
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
      let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
      have h2bad : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
      obtain ⟨u, huBad⟩ := card_pos.mp (by omega : 0 < Bad.card)
      have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
      have hua : v u ≠ a := fun h => hu_ne (by rw [h])
      have hub : v u ≠ b := fun h => hu_ne (by rw [h, ← habr])
      have huS : u ∉ S := by
        intro hmem
        have hu12 := (hSX u hua hub).mp hmem
        rcases mem_insert.mp hu12 with heq | h
        · rw [heq] at hu_ne; apply hu_ne; rw [hXb_val x₁ hx₁]; push_cast; rw [← habr]; ring
        · rw [mem_singleton.mp h] at hu_ne; apply hu_ne; rw [hXb_val x₂ hx₂]; push_cast; rw [← habr]; ring
      refine ⟨u, ya, ?_⟩
      simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu_ne]
  -- Quick win 2a: x ∈ Xa and y ∈ Xg with v y ≠ 5*b - 4*a ⇒ S = {x, y, a} keeps B!
  by_cases hαγ : ∃ x ∈ Xa, ∃ y ∈ Xg, v y ≠ 5 * b - 4 * a
  · obtain ⟨x, hx, y, hy, hvy⟩ := hαγ
    have hxy : x ≠ y := fun h => by
      have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp (h ▸ hy)).2; omega
    have hYprop : ∀ u ∈ ({x, y} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
      rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp (mem_filter.mp hx).1).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp (mem_filter.mp hy).1).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ b) hYprop (show 1 ≤ valCount v a by omega) (show 0 ≤ valCount v b by omega)
    have hS3 : S.card = 3 := by rw [hScard, card_pair hxy]
    let μ := mixMean 3 a b (v y) + a - b
    have hsumS' : ∑ u ∈ S, v u = (3 : ℤ) * μ := by
      rw [hsumS, sum_pair hxy, hXa_val x hx]
      have hg := hXg_spec y hy
      dsimp [μ]; norm_num; linarith
    have hμne : μ ≠ b := fun h => hvy (by have hg := hXg_spec y hy; dsimp [μ] at h; linarith)
    have hxS : x ∈ S := (hSX x (hYprop x (mem_insert_self _ _)).1 (hYprop x (mem_insert_self _ _)).2).mpr (mem_insert_self _ _)
    have hne := pset_nonconst_of_mem_X h2blocks hS3 hxS (hYprop x (mem_insert_self _ _)).1 (hYprop x (mem_insert_self _ _)).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    apply single_pmove_inv hp3 hv hS3 hsumS' hne (by omega : 3 ≤ (valSet v b \ S).card) hμne
    intro r hr
    by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
            (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
    · push Not at habr
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
      let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
      have h2bad : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
      obtain ⟨u, huBad, huy⟩ := Finset.exists_mem_ne (by omega : 1 < Bad.card) y
      have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
      have hua : v u ≠ a := fun h => hu_ne (by rw [h])
      have hub : v u ≠ b := fun h => hu_ne (by rw [h, ← habr])
      have huS : u ∉ S := by
        intro hmem
        rcases mem_insert.mp ((hSX u hua hub).mp hmem) with heq | h
        · rw [heq] at hu_ne; apply hu_ne; rw [hXa_val x hx]; push_cast; rw [← habr]; ring
        · exact huy (mem_singleton.mp h)
      refine ⟨u, ya, ?_⟩
      simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu_ne]
  -- Quick win 2b: x ∈ Xb and y ∈ Xg with v y ≠ 5*a - 4*b ⇒ S = {x, y, b} keeps A!
  by_cases hβγ : ∃ x ∈ Xb, ∃ y ∈ Xg, v y ≠ 5 * a - 4 * b
  · obtain ⟨x, hx, y, hy, hvy⟩ := hβγ
    have hxy : x ≠ y := fun h => by
      have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp (h ▸ hy)).2; omega
    have hYprop : ∀ u ∈ ({x, y} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
      rcases mem_insert.mp hu with rfl | h
      · exact (mem_filter.mp (mem_filter.mp hx).1).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp (mem_filter.mp hy).1).2
    obtain ⟨S, hScard, hsumS, hSX, hArem, hBrem⟩ :=
      mk_block_set (by omega : a ≠ b) hYprop (show 0 ≤ valCount v a by omega) (show 1 ≤ valCount v b by omega)
    have hS3 : S.card = 3 := by rw [hScard, card_pair hxy]
    let μ := mixMean 3 a b (v y) + b - a
    have hsumS' : ∑ u ∈ S, v u = (3 : ℤ) * μ := by
      rw [hsumS, sum_pair hxy, hXb_val x hx]
      have hg := hXg_spec y hy
      dsimp [μ]; norm_num; linarith
    have hμne : μ ≠ a := fun h => hvy (by have hg := hXg_spec y hy; dsimp [μ] at h; linarith)
    have hxS : x ∈ S := (hSX x (hYprop x (mem_insert_self _ _)).1 (hYprop x (mem_insert_self _ _)).2).mpr (mem_insert_self _ _)
    have hne := pset_nonconst_of_mem_X h2blocks hS3 hxS (hYprop x (mem_insert_self _ _)).1 (hYprop x (mem_insert_self _ _)).2
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    apply single_pmove_inv hp3 hv hS3 hsumS' hne (by omega : 3 ≤ (valSet v a \ S).card) hμne
    intro r hr
    by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
            (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
    · push Not at habr
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props hr
      let Bad := Finset.univ.filter fun u => (v u : ZMod r) ≠ a
      have h2bad : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hrn (hv.2.1 r hr) a
      obtain ⟨u, huBad, huy⟩ := Finset.exists_mem_ne (by omega : 1 < Bad.card) y
      have hu_ne : (v u : ZMod r) ≠ a := (mem_filter.mp huBad).2
      have hua : v u ≠ a := fun h => hu_ne (by rw [h])
      have hub : v u ≠ b := fun h => hu_ne (by rw [h, ← habr])
      have huS : u ∉ S := by
        intro hmem
        rcases mem_insert.mp ((hSX u hua hub).mp hmem) with heq | h
        · rw [heq] at hu_ne; apply hu_ne; rw [hXb_val x hx]; push_cast; rw [← habr]; ring
        · exact huy (mem_singleton.mp h)
      refine ⟨u, ya, ?_⟩
      simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hu_ne]
  push Not at hXa2 hXb2 hαγ hβγ
  -- Deduce Xa = ∅ and Xb = ∅, so X = Xg!
  have hpartX : Xa.card + Xb.card + Xg.card = X.card := by
    have hdis1 : Disjoint Xa Xb := by
      rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hdis2 : Disjoint (Xa ∪ Xb) Xg := by
      rw [disjoint_left]; intro u h1 h2
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; have := (mem_filter.mp h2).2; omega)
    have hu : Xa ∪ Xb ∪ Xg = X := by
      ext u; simp only [Xa, Xb, Xg, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro huX
        rcases hsingle u (mem_filter.mp huX).2.1 (mem_filter.mp huX).2.2 with ⟨h, _⟩ | ⟨h, _⟩ | h
        · exact Or.inl (Or.inl ⟨huX, h⟩)
        · exact Or.inl (Or.inr ⟨huX, h⟩)
        · exact Or.inr ⟨huX, h⟩
    have hc := congrArg Finset.card hu
    rwa [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1] at hc
  have hXg_eq_X : Xg = X := by
    have hXa0 : Xa.card = 0 := by
      by_contra hne0
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < Xa.card)
      have hXg_le2 : Xg.card ≤ 2 := by
        have hsub : Xg ⊆ valSet v (5 * b - 4 * a) := fun y hy =>
          mem_filter.mpr ⟨mem_univ _, hαγ x hx y hy⟩
        have h1 : Xg.card ≤ valCount v (5 * b - 4 * a) := card_le_card hsub
        have h2 := h2blocks (5 * b - 4 * a) (by omega) (by omega)
        omega
      have hXb1 : Xb.card = 1 := by omega
      have hXg2 : Xg.card = 2 := by omega
      obtain ⟨xb, hxb⟩ := card_pos.mp (by omega : 0 < Xb.card)
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Xg.card)
      have h1 := hαγ x hx y hy
      have h2 := hβγ xb hxb y hy
      omega
    have hXb0 : Xb.card = 0 := by
      by_contra hne0
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < Xb.card)
      have hXg_le2 : Xg.card ≤ 2 := by
        have hsub : Xg ⊆ valSet v (5 * a - 4 * b) := fun y hy =>
          mem_filter.mpr ⟨mem_univ _, hβγ x hx y hy⟩
        have h1 : Xg.card ≤ valCount v (5 * a - 4 * b) := card_le_card hsub
        have h2 := h2blocks (5 * a - 4 * b) (by omega) (by omega)
        omega
      omega
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  let F_bad := (FSet 3 q n).filter fun r => (a : ZMod r) = (b : ZMod r)
  -- Helper: any 3-subset S ⊆ X such that ∀ r ∈ F_bad, ∃ u ∈ X \ S, (v u : ZMod r) ≠ a wins!
  have win_3sub : ∀ S : Finset (Fin n), S ⊆ X → S.card = 3 →
      (∀ r ∈ F_bad, ∃ u ∈ X \ S, (v u : ZMod r) ≠ a) → Descends 3 q n v := by
    intro S hSX hS3 hsafe
    let μ : ℤ := (∑ u ∈ S, mixMean 3 a b (v u)) - a - b
    have hsumS : ∑ u ∈ S, v u = (3 : ℤ) * μ := by
      have h1 : ∀ u ∈ S, v u = 3 * mixMean 3 a b (v u) - a - b := fun u hu => by
        have hg := hXg_spec u (hXg_eq_X.symm ▸ hSX hu); linarith
      rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hS3,
          ← Finset.mul_sum]
      dsimp [μ]; ring
    obtain ⟨x₀, hx₀S⟩ := card_pos.mp (by omega : 0 < S.card)
    have hne := pset_nonconst_of_mem_X h2blocks hS3 hx₀S
      (mem_filter.mp (hSX hx₀S)).2.1 (mem_filter.mp (hSX hx₀S)).2.2
    have hdisA : Disjoint (valSet v a) S := by
      rw [disjoint_left]; intro u huA huS; exact (mem_filter.mp (hSX huS)).2.1 (mem_filter.mp huA).2
    have hdisB : Disjoint (valSet v b) S := by
      rw [disjoint_left]; intro u huB huS; exact (mem_filter.mp (hSX huS)).2.2 (mem_filter.mp huB).2
    obtain ⟨ya, hya⟩ := card_pos.mp (show 0 < valCount v a by omega)
    obtain ⟨yb, hyb⟩ := card_pos.mp (show 0 < valCount v b by omega)
    have hyaS : ya ∉ S := disjoint_left.mp hdisA hya
    have hybS : yb ∉ S := disjoint_left.mp hdisB hyb
    have hF_ok : ∀ r ∈ FSet 3 q n, ∃ i j : Fin n, ((imove S v μ) i : ZMod r) ≠ (imove S v μ) j := by
      intro r hr
      by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
      · refine ⟨ya, yb, ?_⟩
        simp [imove, hyaS, hybS, (mem_filter.mp hya).2, (mem_filter.mp hyb).2, habr]
      · push Not at habr
        obtain ⟨u, huXS, hu_ne⟩ := hsafe r (mem_filter.mpr ⟨hr, habr⟩)
        refine ⟨u, ya, ?_⟩
        simp [imove, (mem_sdiff.mp huXS).2, hyaS, (mem_filter.mp hya).2, hu_ne]
    by_cases hμa : μ ≠ a
    · exact single_pmove_inv hp3 hv hS3 hsumS hne (by rw [sdiff_eq_left.mpr hdisA]; change 3 ≤ valCount v a; omega) hμa hF_ok
    · exact single_pmove_inv hp3 hv hS3 hsumS hne (by rw [sdiff_eq_left.mpr hdisB]; change 3 ≤ valCount v b; omega) (by omega) hF_ok
  by_cases hn10 : n = 10
  · -- |X| = 4!
    by_cases hcomm : ∃ u ∈ X, ∀ r ∈ F_bad, (v u : ZMod r) ≠ a
    · obtain ⟨u, huX, hu_bad⟩ := hcomm
      exact win_3sub (X.erase u) (erase_subset _ _) (by rw [card_erase_of_mem huX, hX_card, hn10])
        fun r hr => ⟨u, mem_sdiff.mpr ⟨huX, notMem_erase u X⟩, hu_bad r hr⟩
    · push Not at hcomm
      -- F_bad ⊆ {2, 5} since n = 10; must have F_bad = {2, 5} (with 2 ≠ 5, both in F_bad)!
      have hFsub : F_bad ⊆ ({2, 5} : Finset ℕ) := by
        intro r hr
        obtain ⟨hrp, hrn, _, _⟩ := mem_FSet_props (mem_filter.mp hr).1
        rw [hn10] at hrn
        have h10 : 10 = 2 * 5 := by norm_num
        rw [h10] at hrn
        rcases hrp.dvd_mul.mp hrn with h2 | h5
        · rw [((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h2).symm]; simp
        · rw [((Nat.prime_five.dvd_iff_eq hrp.ne_one).mp h5).symm]; simp
      have hF2 : 2 ∈ F_bad := by
        by_contra h2n
        have hF_le1 : F_bad.card ≤ 1 := by
          have hsub : F_bad ⊆ {5} := fun r hr => by
            rcases mem_insert.mp (hFsub hr) with rfl | h
            · exact absurd hr h2n
            · exact h
          exact le_trans (card_le_card hsub) (by simp)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF_le1 with h0 | h1
        · obtain ⟨u, huX⟩ := card_pos.mp (by omega : 0 < X.card)
          obtain ⟨r, hr, _⟩ := hcomm u huX
          rw [card_eq_zero.mp h0] at hr; exact notMem_empty _ hr
        · obtain ⟨r, hr_eq⟩ := card_eq_one.mp h1
          have hrF : r ∈ F_bad := by rw [hr_eq]; exact mem_singleton_self r
          obtain ⟨_, hrn, _, _⟩ := mem_FSet_props (mem_filter.mp hrF).1
          have h2b := card_not_congr_ge_two hv.1 hrn (hv.2.1 r (mem_filter.mp hrF).1) a
          obtain ⟨u, huB⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun u => (v u : ZMod r) ≠ a).card)
          have hune := (mem_filter.mp huB).2
          have huX : u ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hune (by rw [h]),
            fun h => hune (by rw [h, ← (mem_filter.mp hrF).2])⟩
          obtain ⟨r', hr'F, hr'eq⟩ := hcomm u huX
          rw [hr_eq, mem_singleton] at hr'F; subst hr'F; exact hune hr'eq
      have hF5 : 5 ∈ F_bad := by
        by_contra h5n
        have hsub : F_bad ⊆ {2} := fun r hr => by
          rcases mem_insert.mp (hFsub hr) with rfl | h
          · exact mem_singleton_self 2
          · exact absurd (mem_singleton.mp h ▸ hr) h5n
        have hFeq : F_bad = {2} := eq_of_subset_of_card_le hsub (by
          rw [card_singleton]; exact card_pos.mpr ⟨2, hF2⟩)
        obtain ⟨_, hrn, _, _⟩ := mem_FSet_props (mem_filter.mp hF2).1
        have h2b := card_not_congr_ge_two hv.1 hrn (hv.2.1 2 (mem_filter.mp hF2).1) a
        obtain ⟨u, huB⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun u => (v u : ZMod 2) ≠ a).card)
        have hune := (mem_filter.mp huB).2
        have huX : u ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hune (by rw [h]),
          fun h => hune (by rw [h, ← (mem_filter.mp hF2).2])⟩
        obtain ⟨r', hr'F, hr'eq⟩ := hcomm u huX
        rw [hFeq, mem_singleton] at hr'F; subst hr'F; exact hune hr'eq
      -- Pick x₁ ∈ F₂, x₃ ∈ F₅; they are distinct because hcomm says no u is in both F₂ and F₅!
      have h2b2 := card_not_congr_ge_two hv.1 (mem_FSet_props (mem_filter.mp hF2).1).2.1
        (hv.2.1 2 (mem_filter.mp hF2).1) a
      have h2b5 := card_not_congr_ge_two hv.1 (mem_FSet_props (mem_filter.mp hF5).1).2.1
        (hv.2.1 5 (mem_filter.mp hF5).1) a
      let B2 := Finset.univ.filter fun u => (v u : ZMod 2) ≠ a
      let B5 := Finset.univ.filter fun u => (v u : ZMod 5) ≠ a
      have h2b2' : 2 ≤ B2.card := h2b2
      have h2b5' : 2 ≤ B5.card := h2b5
      obtain ⟨x₁, hx₁B2, x₂, hx₂B2, hne12⟩ := one_lt_card.mp (by omega : 1 < B2.card)
      obtain ⟨x₃, hx₃B5, x₄, hx₄B5, hne34⟩ := one_lt_card.mp (by omega : 1 < B5.card)
      have hB2_sub : B2 ⊆ X := fun u hu => mem_filter.mpr ⟨mem_univ _,
        fun h => (mem_filter.mp hu).2 (by rw [h]),
        fun h => (mem_filter.mp hu).2 (by rw [h, ← (mem_filter.mp hF2).2])⟩
      have hB5_sub : B5 ⊆ X := fun u hu => mem_filter.mpr ⟨mem_univ _,
        fun h => (mem_filter.mp hu).2 (by rw [h]),
        fun h => (mem_filter.mp hu).2 (by rw [h, ← (mem_filter.mp hF5).2])⟩
      have hdis25 : Disjoint B2 B5 := by
        rw [disjoint_left]; intro u hu2 hu5
        obtain ⟨r, hrF, hreq⟩ := hcomm u (hB2_sub hu2)
        rcases mem_insert.mp (hFsub hrF) with rfl | h5
        · exact (mem_filter.mp hu2).2 hreq
        · rw [mem_singleton.mp h5] at hreq; exact (mem_filter.mp hu5).2 hreq
      have hne13 : x₁ ≠ x₃ := fun h => disjoint_left.mp hdis25 hx₁B2 (h ▸ hx₃B5)
      have hdisY : Disjoint ({x₁} : Finset (Fin n)) {x₃} := disjoint_singleton.mpr hne13
      have hY₁ : ∀ u ∈ ({x₁} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
        rw [mem_singleton.mp hu]; exact (mem_filter.mp (hB2_sub hx₁B2)).2
      have hY₂ : ∀ u ∈ ({x₃} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
        rw [mem_singleton.mp hu]; exact (mem_filter.mp (hB5_sub hx₃B5)).2
      obtain ⟨S₁, S₂, hdisS, hS₁c, hS₂c, hsumS₁, hsumS₂, hSX, hArem, hBrem⟩ :=
        mk_two_block_sets (by omega : a ≠ b) hdisY hY₁ hY₂ (by omega : 1 + 1 ≤ valCount v a) (by omega : 1 + 1 ≤ valCount v b)
      have hS₁3 : S₁.card = 3 := by rw [hS₁c, card_singleton]
      have hS₂3 : S₂.card = 3 := by rw [hS₂c, card_singleton]
      let μ₁ := mixMean 3 a b (v x₁)
      let μ₂ := mixMean 3 a b (v x₃)
      have hsumS₁' : ∑ u ∈ S₁, v u = (3 : ℤ) * μ₁ := by
        rw [hsumS₁, sum_singleton]; norm_num; exact hXg_spec x₁ (hXg_eq_X.symm ▸ hB2_sub hx₁B2)
      have hsumS₂' : ∑ u ∈ S₂, v u = (3 : ℤ) * μ₂ := by
        rw [hsumS₂, sum_singleton]; norm_num; exact hXg_spec x₃ (hXg_eq_X.symm ▸ hB5_sub hx₃B5)
      have hμne : μ₁ ≠ μ₂ := by
        intro heq
        have h1 : (μ₁ : ZMod 2) ≠ a := mixMean_ne_mod_of_Fbad hp3 (mem_filter.mp hF2).1 hnd
          (mem_filter.mp hF2).2 (mem_filter.mp hx₁B2).2
        have h2 : (μ₂ : ZMod 2) = a := by
          have hx₃_eq : (v x₃ : ZMod 2) = a := by
            by_contra hne; exact disjoint_left.mp hdis25 (mem_filter.mpr ⟨mem_univ _, hne⟩) hx₃B5
          have hspec := hXg_spec x₃ (hXg_eq_X.symm ▸ hB5_sub hx₃B5)
          have hmod := congrArg (fun z : ℤ => (z : ZMod 2)) hspec
          push_cast at hmod
          rw [hx₃_eq, ← (mem_filter.mp hF2).2] at hmod
          have h3_1 : (3 : ZMod 2) = 1 := rfl
          have h2_0 : (2 : ZMod 2) = 0 := rfl
          rw [h3_1] at hmod
          linear_combination -hmod + (a : ZMod 2) * h2_0
        exact h1 (heq ▸ h2)
      have hx₁S₁ : x₁ ∈ S₁ := (hSX x₁ (hY₁ x₁ (mem_singleton_self _)).1 (hY₁ x₁ (mem_singleton_self _)).2).1.mpr (mem_singleton_self _)
      have hne₁ := pset_nonconst_of_mem_X h2blocks hS₁3 hx₁S₁
        (hY₁ x₁ (mem_singleton_self _)).1 (hY₁ x₁ (mem_singleton_self _)).2
      obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ (S₁ ∪ S₂)).card)
      obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ (S₁ ∪ S₂)).card)
      apply two_pmove_inv hp3 hv hdisS hS₁3 hS₂3 hsumS₁' hsumS₂' hne₁ hμne
      intro r hr
      have hya1 : ya ∉ S₁ := fun h => (mem_sdiff.mp hya).2 (mem_union_left _ h)
      have hya2 : ya ∉ S₂ := fun h => (mem_sdiff.mp hya).2 (mem_union_right _ h)
      have hyb1 : yb ∉ S₁ := fun h => (mem_sdiff.mp hyb).2 (mem_union_left _ h)
      have hyb2 : yb ∉ S₂ := fun h => (mem_sdiff.mp hyb).2 (mem_union_right _ h)
      by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
      · refine ⟨ya, yb, ?_⟩
        simp [imove, hya1, hya2, hyb1, hyb2,
              (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
      · push Not at habr
        have hrFb : r ∈ F_bad := mem_filter.mpr ⟨hr, habr⟩
        rcases mem_insert.mp (hFsub hrFb) with rfl | h5
        · have hx₂_not : x₂ ∉ S₁ ∧ x₂ ∉ S₂ := by
            have hX2 := (mem_filter.mp (hB2_sub hx₂B2)).2
            have h := hSX x₂ hX2.1 hX2.2
            refine ⟨fun hm => hne12 (mem_singleton.mp (h.1.mp hm)).symm,
                    fun hm => disjoint_left.mp hdis25 hx₂B2 (mem_singleton.mp (h.2.mp hm) ▸ hx₃B5)⟩
          refine ⟨x₂, ya, ?_⟩
          simp [imove, hx₂_not.1, hx₂_not.2, hya1, hya2,
                (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp hx₂B2).2]
        · rw [mem_singleton.mp h5]
          have hx₄_not : x₄ ∉ S₁ ∧ x₄ ∉ S₂ := by
            have hX4 := (mem_filter.mp (hB5_sub hx₄B5)).2
            have h := hSX x₄ hX4.1 hX4.2
            refine ⟨fun hm => disjoint_left.mp hdis25 (mem_singleton.mp (h.1.mp hm) ▸ hx₁B2) hx₄B5,
                    fun hm => hne34 (mem_singleton.mp (h.2.mp hm)).symm⟩
          refine ⟨x₄, ya, ?_⟩
          simp [imove, hx₄_not.1, hx₄_not.2, hya1, hya2,
                (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp hx₄B5).2]
  · -- n ≥ 11: reserve one u_r ∈ F_r per r ∈ F_bad, then |X \ U_res| ≥ 3!
    have hn11 : 11 ≤ n := by omega
    have hF_card_le : F_bad.card + 9 ≤ n := by
      by_cases hd3 : F_bad.card ≤ 2
      · omega
      · have hd3' : 3 ≤ F_bad.card := by omega
        have hno3 : 3 ∉ F_bad := fun h => (mem_FSet_props (mem_filter.mp h).1).2.2.1 rfl
        have hprod_dvd : (∏ r ∈ F_bad, r) ∣ n := prod_primes_dvd_of_forall fun r hr =>
          ⟨(mem_FSet_props (mem_filter.mp hr).1).1, (mem_FSet_props (mem_filter.mp hr).1).2.1⟩
        have hprod_le : ∏ r ∈ F_bad, r ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
        by_cases hd4 : 4 ≤ F_bad.card
        · have h30 := prime_prod_ge_30_mul_card (fun r hr => (mem_FSet_props (mem_filter.mp hr).1).1) hd4
          have : 30 * F_bad.card ≤ n := le_trans h30 hprod_le; omega
        · have h70 := prime_prod_ge_70_of_no3 (fun r hr => (mem_FSet_props (mem_filter.mp hr).1).1) hd3' hno3
          have : 70 ≤ n := le_trans h70 hprod_le; omega
    -- For each r ∈ F_bad, pick u_r ∈ X with (v u_r : ZMod r) ≠ a
    have hex_u : ∀ r ∈ F_bad, ∃ u ∈ X, (v u : ZMod r) ≠ a := by
      intro r hr
      obtain ⟨_, hrn, _, _⟩ := mem_FSet_props (mem_filter.mp hr).1
      have h2b := card_not_congr_ge_two hv.1 hrn (hv.2.1 r (mem_filter.mp hr).1) a
      obtain ⟨u, huB⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun u => (v u : ZMod r) ≠ a).card)
      have hune := (mem_filter.mp huB).2
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, fun h => hune (by rw [h]),
        fun h => hune (by rw [h, ← (mem_filter.mp hr).2])⟩, hune⟩
    let pick : ℕ → Fin n := fun r =>
      if hr : r ∈ F_bad then (hex_u r hr).choose else ⟨0, by omega⟩
    let U_res := F_bad.image pick
    have hU_card : U_res.card ≤ F_bad.card := card_image_le
    have hX_rem : 3 ≤ (X \ U_res).card := by
      have h1 : X.card - U_res.card ≤ (X \ U_res).card := le_card_sdiff U_res X
      omega
    obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq hX_rem
    apply win_3sub S (hSsub.trans sdiff_subset) hS3
    intro r hr
    refine ⟨pick r, mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
    · have hspec := (hex_u r hr).choose_spec
      simpa [pick, hr] using hspec.1
    · intro hmem
      exact (mem_sdiff.mp (hSsub hmem)).2 (mem_image_of_mem pick hr)
    · have hspec := (hex_u r hr).choose_spec
      simpa [pick, hr] using hspec.2

/- =========================================================================
   Step 3.4: p ≥ 5, Branch II, d ≥ 3, |X| ≤ 2*d - 1.
   Unified Single-Element Bootstrap:
     (1) Asymmetric V / Vᶜ Theorem
     (2) Ping-Pong Lemma
     (3) two_blocks_small_X
   ========================================================================= -/

lemma asymmetric_V_Vc {p s d₁ d₂ c₀ r : ℕ} (hp : p.Prime) (op : Odd p)
    (hs3 : 3 ≤ s) (h4s : 4 * s + 5 ≤ p)
    (hdsum : d₁ + d₂ ≤ 2 * s + 1) (hd₁1 : 1 ≤ d₁) (hd₂1 : 1 ≤ d₂)
    (hd₁ : d₁ ≤ s + 2) (hd₂ : d₂ ≤ s + 2)
    (hc₀1 : 1 ≤ c₀) (hc₀_half : 2 * c₀ ≤ p - 1)
    (hr : r.Prime) (hr5 : 5 ≤ r) :
    ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ ≤ p ∧
      k₁ + (k₁ * c₀) % p ≤ p - 1 ∧
      k₂ + (k₂ * c₀) % p ≤ p - 1 ∧
      (k₁ * c₀) % p + (k₂ * c₀) % p ≤ p - d₁ ∧
      (p - k₁ - (k₁ * c₀) % p) + (p - k₂ - (k₂ * c₀) % p) ≤ p - d₂ ∧
      ¬((r : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ)) := by
  let V : ℕ → Prop := fun k => k + (k * c₀) % p < p
  have hp_pos : 0 < p := hp.pos
  have hmod_ne0 : ∀ k, 1 ≤ k → k < p → (k * c₀) % p ≠ 0 := by
    intro k hk1 hkp h0
    have hdvd : p ∣ k * c₀ := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hdvd with hk | hc
    · have := Nat.le_of_dvd (by omega) hk; omega
    · have := Nat.le_of_dvd (by omega) hc; omega
  have hV_ne_p : ∀ k, 1 ≤ k → k < p → k + (k * c₀) % p ≠ p := by
    intro k hk1 hkp heq
    have hdvd : p ∣ k * (c₀ + 1) := by
      have h1 : (k * (c₀ + 1)) % p = (k + k * c₀) % p := by ring_nf
      rw [Nat.dvd_iff_mod_eq_zero, h1, Nat.add_mod, Nat.mod_eq_of_lt hkp, heq, Nat.mod_self]
    rcases hp.dvd_mul.mp hdvd with hk | hc
    · have := Nat.le_of_dvd (by omega) hk; omega
    · have := Nat.le_of_dvd (by omega) hc; omega
  have hmod_neg : ∀ k, 1 ≤ k → k < p → ((p - k) * c₀) % p = p - (k * c₀) % p := by
    intro k hk1 hkp
    have hne0 := hmod_ne0 k hk1 hkp
    have hlt := Nat.mod_lt (k * c₀) hp_pos
    have hsum : ((p - k) * c₀ + k * c₀) % p = 0 := by
      have : (p - k) * c₀ + k * c₀ = p * c₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hkp)]
      rw [this, Nat.mul_mod_right]
    have hadd : (((p - k) * c₀) % p + (k * c₀) % p) % p = 0 := by
      rwa [← Nat.add_mod]
    have hlt1 := Nat.mod_lt ((p - k) * c₀) hp_pos
    have hdvd := Nat.dvd_of_mod_eq_zero hadd
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : m = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with h0 | h2
      · have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      · have : 2 * p ≤ p * m := by nlinarith
        omega
    rw [hm1, mul_one] at hm; omega
  have hV_symm : ∀ k, 1 ≤ k → k < p → (V (p - k) ↔ ¬ V k) := by
    intro k hk1 hkp
    have hmn := hmod_neg k hk1 hkp
    have hnep := hV_ne_p k hk1 hkp
    have hlt := Nat.mod_lt (k * c₀) hp_pos
    dsimp [V]; rw [hmn]; omega
  -- Key step lemma: for any t ≥ 1 with d₁ ≤ t*c₀ and t*(c₀+1) ≤ p - d₂,
  -- any k with 1 ≤ k, k + t < p, V k, ¬V(k+t) yields a valid pair (k, p - (k+t))!
  have pair_of_step : ∀ t k, 1 ≤ t → d₁ ≤ t * c₀ → t * (c₀ + 1) ≤ p - d₂ →
      1 ≤ k → k + t < p → V k → ¬ V (k + t) →
      (k * c₀) % p + ((p - (k + t)) * c₀) % p ≤ p - d₁ ∧
      (p - k - (k * c₀) % p) + (p - (p - (k + t)) - ((p - (k + t)) * c₀) % p) ≤ p - d₂ ∧
      V (p - (k + t)) := by
    intro t k ht1 htc htc1 hk1 hkt hVk hnVkt
    have hV2 : V (p - (k + t)) := (hV_symm (k + t) (by omega) hkt).mpr hnVkt
    have hmn := hmod_neg (k + t) (by omega) hkt
    have htc_lt : t * c₀ < p := by
      have : t * c₀ + t = t * (c₀ + 1) := by ring
      omega
    -- No wrap: (k * c₀) % p + t * c₀ < p!
    have hnowrap : (k * c₀) % p + t * c₀ < p := by
      by_contra hwrap
      have hmod_kt : ((k + t) * c₀) % p = (k * c₀) % p + t * c₀ - p := by
        have h1 : (k + t) * c₀ = k * c₀ + t * c₀ := by ring
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt htc_lt]
        have hlt1 := Nat.mod_lt (k * c₀) hp_pos
        conv_lhs => rw [show (k * c₀) % p + t * c₀ = p + ((k * c₀) % p + t * c₀ - p) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hlt_p : (k + t) + ((k + t) * c₀) % p < p := by
        rw [hmod_kt]
        have : t * (c₀ + 1) = t * c₀ + t := by ring
        dsimp [V] at hVk; omega
      exact hnVkt hlt_p
    have hmod_kt : ((k + t) * c₀) % p = (k * c₀) % p + t * c₀ := by
      have h1 : (k + t) * c₀ = k * c₀ + t * c₀ := by ring
      rw [h1, Nat.add_mod, Nat.mod_eq_of_lt htc_lt, Nat.mod_eq_of_lt hnowrap]
    refine ⟨?_, ?_, hV2⟩
    · rw [hmn, hmod_kt]; omega
    · rw [hmn, hmod_kt]
      have : t * (c₀ + 1) = t * c₀ + t := by ring
      dsimp [V] at hVk; omega
  let t₀ : ℕ := (d₁ + c₀ - 1) / c₀
  have ht₀1 : 1 ≤ t₀ := by
    dsimp [t₀]; exact Nat.div_pos (by omega) (by omega)
  have ht₀_ge : d₁ ≤ t₀ * c₀ := by
    have h := Nat.div_add_mod (d₁ + c₀ - 1) c₀
    have hm := Nat.mod_lt (d₁ + c₀ - 1) (show 0 < c₀ by omega)
    dsimp [t₀]; rw [mul_comm]; omega
  have ht₀_prev : (t₀ - 1) * c₀ ≤ d₁ - 1 := by
    have h := Nat.div_add_mod (d₁ + c₀ - 1) c₀
    have : t₀ * c₀ ≤ d₁ + c₀ - 1 := by dsimp [t₀]; rw [mul_comm]; omega
    have hmul : (t₀ - 1) * c₀ + c₀ = t₀ * c₀ := by
      conv_lhs => rhs; rw [← one_mul c₀]
      rw [← Nat.add_mul, Nat.sub_add_cancel ht₀1]
    omega
  by_cases hcase1 : (t₀ + 1) * (c₀ + 1) ≤ p - d₂
  · -- Case 1: both t₀ and t₀ + 1 work! Take least y ≥ t₀ + 2 with ¬V y!
    have hV1 : V 1 := by
      dsimp [V]; rw [one_mul, Nat.mod_eq_of_lt (by omega)]; omega
    have hnVp1 : ¬ V (p - 1) := by
      intro h; exact ((hV_symm 1 (by omega) (by omega)).mp h) hV1
    have ht₀2_lt : t₀ + 2 ≤ p - 1 := by
      have : (t₀ + 1) * 2 ≤ (t₀ + 1) * (c₀ + 1) := Nat.mul_le_mul_left (t₀ + 1) (by omega)
      omega
    have hex_y : ∃ y, t₀ + 2 ≤ y ∧ y < p ∧ ¬ V y := ⟨p - 1, ht₀2_lt, by omega, hnVp1⟩
    let y := Nat.find hex_y
    have hy_spec : t₀ + 2 ≤ y ∧ y < p ∧ ¬ V y := Nat.find_spec hex_y
    have hy_min : ∀ z, 1 ≤ z → z < y → V z := by
      intro z hz1 hzy
      by_cases hle : z ≤ t₀ + 1
      · have hzc : z * c₀ < p := by
          have : z * (c₀ + 1) ≤ (t₀ + 1) * (c₀ + 1) := Nat.mul_le_mul_right _ hle
          have : z * c₀ + z = z * (c₀ + 1) := by ring
          omega
        dsimp [V]; rw [Nat.mod_eq_of_lt hzc]
        have : z * (c₀ + 1) ≤ (t₀ + 1) * (c₀ + 1) := Nat.mul_le_mul_right _ hle
        have : z + z * c₀ = z * (c₀ + 1) := by ring
        omega
      · by_contra hnVz
        have hnot := Nat.find_min hex_y hzy
        exact hnot ⟨by omega, by omega, hnVz⟩
    have hka_V : V (y - t₀) := hy_min (y - t₀) (by omega) (by omega)
    have hkb_V : V (y - (t₀ + 1)) := hy_min (y - (t₀ + 1)) (by omega) (by omega)
    have ht₀_c1 : t₀ * (c₀ + 1) ≤ p - d₂ := le_trans (Nat.mul_le_mul_right _ (by omega)) hcase1
    have ht₀1_ge : d₁ ≤ (t₀ + 1) * c₀ := le_trans ht₀_ge (Nat.mul_le_mul_right _ (by omega))
    have hpa := pair_of_step t₀ (y - t₀) ht₀1 ht₀_ge ht₀_c1 (by omega) (by omega) hka_V
      (by rw [Nat.sub_add_cancel (by omega)]; exact hy_spec.2.2)
    have hpb := pair_of_step (t₀ + 1) (y - (t₀ + 1)) (by omega) ht₀1_ge hcase1 (by omega) (by omega) hkb_V
      (by rw [Nat.sub_add_cancel (by omega)]; exact hy_spec.2.2)
    by_cases hda : ¬((r : ℤ) ∣ ((y - t₀ : ℕ) : ℤ) - ((p - y : ℕ) : ℤ))
    · refine ⟨y - t₀, p - y, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hda⟩
      · dsimp [V] at hka_V; omega
      · have := hpa.2.2; rw [Nat.sub_add_cancel (by omega)] at this; dsimp [V] at this; omega
      · simpa [Nat.sub_add_cancel (by omega : t₀ ≤ y)] using hpa.1
      · simpa [Nat.sub_add_cancel (by omega : t₀ ≤ y)] using hpa.2.1
    · push Not at hda
      have hdb : ¬((r : ℤ) ∣ ((y - (t₀ + 1) : ℕ) : ℤ) - ((p - y : ℕ) : ℤ)) := by
        intro hdb'
        have h1 : (((y - t₀ : ℕ) : ℤ) - ((p - y : ℕ) : ℤ)) -
            (((y - (t₀ + 1) : ℕ) : ℤ) - ((p - y : ℕ) : ℤ)) = 1 := by omega
        have hd1 : (r : ℤ) ∣ 1 := h1 ▸ dvd_sub hda hdb'
        have := Int.le_of_dvd (by omega) hd1; omega
      refine ⟨y - (t₀ + 1), p - y, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hdb⟩
      · dsimp [V] at hkb_V; omega
      · have := hpb.2.2; rw [Nat.sub_add_cancel (by omega)] at this; dsimp [V] at this; omega
      · simpa [Nat.sub_add_cancel (by omega : t₀ + 1 ≤ y)] using hpb.1
      · simpa [Nat.sub_add_cancel (by omega : t₀ + 1 ≤ y)] using hpb.2.1
  · -- Case 2: p - d₂ < (t₀ + 1) * (c₀ + 1) ⇒ t₀ = 1!
    push Not at hcase1
    have ht₀_eq1 : t₀ = 1 := by
      by_contra hne1
      by_cases h2 : t₀ = 2
      · rw [h2] at ht₀_prev hcase1
        have hc₀_le : c₀ ≤ d₁ - 1 := by omega
        have : 3 * (c₀ + 1) ≤ 3 * d₁ := by omega
        omega
      · have ht3 : 3 ≤ t₀ := by omega
        have hkeyz : 2 * (c₀ : ℤ) + (t₀ : ℤ) + 1 ≤ ((t₀ - 1 : ℕ) : ℤ) * (c₀ : ℤ) + 4 := by
          have hnn : (0 : ℤ) ≤ ((t₀ : ℤ) - 3) * ((c₀ : ℤ) - 1) := mul_nonneg (by omega) (by omega)
          have hexp : ((t₀ : ℤ) - 1) * (c₀ : ℤ) + 4 - (2 * (c₀ : ℤ) + (t₀ : ℤ) + 1) =
              ((t₀ : ℤ) - 3) * ((c₀ : ℤ) - 1) := by ring
          have hsub : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
          rw [hsub]; linarith only [hnn, hexp]
        have hkey : 2 * c₀ + t₀ + 1 ≤ (t₀ - 1) * c₀ + 4 := by exact_mod_cast hkeyz
        have hexp2 : (t₀ + 1) * (c₀ + 1) = (t₀ - 1) * c₀ + (2 * c₀ + t₀ + 1) := by
          have hmul : (t₀ - 1) * c₀ + c₀ = t₀ * c₀ := by
            conv_lhs => rhs; rw [← one_mul c₀]
            rw [← Nat.add_mul, Nat.sub_add_cancel ht₀1]
          linarith [show (t₀ + 1) * (c₀ + 1) = t₀ * c₀ + c₀ + t₀ + 1 by ring]
        omega
    obtain ⟨m, hm⟩ := op
    have hc₀_le_m : c₀ ≤ m := by omega
    let w := m - c₀
    have hc₀_eq : c₀ = m - w := by omega
    have h2w : 2 * w ≤ d₂ := by rw [ht₀_eq1] at hcase1; omega
    have hm_ge : 2 * s + 2 ≤ m := by omega
    have hm_3w : 3 * w + 1 ≤ m := by omega
    have hm_7w : 7 * w ≤ 3 * m + 5 := by omega
    have hc₀_ge : d₁ ≤ c₀ := by rw [ht₀_eq1, one_mul] at ht₀_ge; exact ht₀_ge
    have hc₀1_le : c₀ + 1 ≤ p - d₂ := by omega
    -- Helper to finish from k ∈ {m+1, m+2, m+3} with V k, ¬V(k+1), |2k - 2m| ∈ {2, 4, 6}
    have finish_t1 : ∀ k, 1 ≤ k → k + 1 < p → V k → ¬ V (k + 1) →
        ¬((r : ℤ) ∣ (k : ℤ) - ((p - (k + 1) : ℕ) : ℤ)) →
        ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ ≤ p ∧
          k₁ + (k₁ * c₀) % p ≤ p - 1 ∧ k₂ + (k₂ * c₀) % p ≤ p - 1 ∧
          (k₁ * c₀) % p + (k₂ * c₀) % p ≤ p - d₁ ∧
          (p - k₁ - (k₁ * c₀) % p) + (p - k₂ - (k₂ * c₀) % p) ≤ p - d₂ ∧
          ¬((r : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ)) := by
      intro k hk1 hkp hVk hnVk1 hnd_r
      have hp1 := pair_of_step 1 k (le_refl 1) (by omega) (by omega) hk1 hkp hVk hnVk1
      refine ⟨k, p - (k + 1), hk1, by omega, by omega, ?_, ?_, hp1.1, hp1.2.1, hnd_r⟩
      · dsimp [V] at hVk; omega
      · have := hp1.2.2; dsimp [V] at this; omega
    by_cases heven : c₀ % 2 = 0
    · -- Even c₀ = 2*q: V(m+1) and ¬V(m+2), Δ = 2!
      let q₀ := c₀ / 2
      have h2q : 2 * q₀ = c₀ := by omega
      have hmod1 : ((m + 1) * c₀) % p = q₀ := by
        have hmul : (m + 1) * c₀ = p * q₀ + q₀ := by rw [← h2q, hm]; ring
        rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hV1 : V (m + 1) := by dsimp [V]; rw [hmod1]; omega
      have hmod2 : ((m + 2) * c₀) % p = q₀ + c₀ := by
        have hmul : (m + 2) * c₀ = (m + 1) * c₀ + c₀ := by ring
        rw [hmul, Nat.add_mod, hmod1, Nat.mod_eq_of_lt (show c₀ < p by omega),
            Nat.mod_eq_of_lt (show q₀ + c₀ < p by omega)]
      have hnV2 : ¬ V (m + 2) := by dsimp [V]; rw [hmod2]; omega
      apply finish_t1 (m + 1) (by omega) (by omega) hV1 hnV2
      have hdiff : ((m + 1 : ℕ) : ℤ) - ((p - (m + 1 + 1) : ℕ) : ℤ) = 2 := by omega
      rw [hdiff]; intro hd; have := Int.le_of_dvd (by omega) hd; omega
    · -- Odd c₀ = 2*q + 1: V(m+2), check V(m+3)!
      have hodd : (m - w + 1) % 2 = 0 := by omega
      let u := (m - w + 1) / 2
      have h2u : 2 * u = m - w + 1 := by omega
      let rem2 := (m - 1 - 3 * w) / 2
      have h2rem2 : 2 * rem2 = m - 1 - 3 * w := by omega
      have hmod2 : ((m + 2) * c₀) % p = rem2 := by
        have hmul2 : 2 * ((m + 2) * c₀) = 2 * (p * u + rem2) := by
          have hsub1 : (c₀ : ℤ) = (m : ℤ) - (w : ℤ) := by omega
          have hsub2 : (2 : ℤ) * (u : ℤ) = (m : ℤ) - (w : ℤ) + 1 := by omega
          have hsub3 : (2 : ℤ) * (rem2 : ℤ) = (m : ℤ) - 1 - 3 * (w : ℤ) := by omega
          have hsub4 : (p : ℤ) = 2 * (m : ℤ) + 1 := by omega
          have hz : (2 : ℤ) * (((m + 2 : ℕ) : ℤ) * (c₀ : ℤ)) = (2 : ℤ) * ((p : ℤ) * (u : ℤ) + (rem2 : ℤ)) := by
            push_cast
            linear_combination 2 * ((m : ℤ) + 2) * hsub1 - (p : ℤ) * hsub2 - hsub3 - ((m : ℤ) - (w : ℤ) + 1) * hsub4
          exact_mod_cast hz
        have hmul : (m + 2) * c₀ = p * u + rem2 := by omega
        rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hV2 : V (m + 2) := by dsimp [V]; rw [hmod2]; omega
      by_cases hV3 : V (m + 3)
      · -- Both V(m+2) and V(m+3) ⇒ ¬V(m+4), Δ = 6!
        have hmod3 : ((m + 3) * c₀) % p = rem2 + c₀ := by
          have hmul : (m + 3) * c₀ = (m + 2) * c₀ + c₀ := by ring
          rw [hmul, Nat.add_mod, hmod2, Nat.mod_eq_of_lt (show c₀ < p by omega),
              Nat.mod_eq_of_lt (show rem2 + c₀ < p by omega)]
        have hV3' : (m + 3) + (rem2 + c₀) < p := by dsimp [V] at hV3; rwa [hmod3] at hV3
        have hmod4 : ((m + 4) * c₀) % p = rem2 + 2 * c₀ := by
          have hmul : (m + 4) * c₀ = (m + 3) * c₀ + c₀ := by ring
          rw [hmul, Nat.add_mod, hmod3, Nat.mod_eq_of_lt (show c₀ < p by omega),
              Nat.mod_eq_of_lt (show rem2 + c₀ + c₀ < p by omega)]
          ring
        have hnV4 : ¬ V (m + 4) := by dsimp [V]; rw [hmod4]; omega
        apply finish_t1 (m + 3) (by omega) (by omega) hV3 hnV4
        have hdiff : ((m + 3 : ℕ) : ℤ) - ((p - (m + 3 + 1) : ℕ) : ℤ) = 6 := by omega
        rw [hdiff]; intro hd
        have hr6 : r ∣ 6 := Int.natCast_dvd.mp hd
        have hle6 : r ≤ 6 := Nat.le_of_dvd (by omega) hr6
        have h6 : r = 5 ∨ r = 6 := by omega
        rcases h6 with rfl | rfl
        · norm_num at hr6
        · norm_num at hr
      · -- V(m+2) and ¬V(m+3), Δ = 4!
        apply finish_t1 (m + 2) (by omega) (by omega) hV2 hV3
        have hdiff : ((m + 2 : ℕ) : ℤ) - ((p - (m + 2 + 1) : ℕ) : ℤ) = 4 := by omega
        rw [hdiff]; intro hd; have := Int.le_of_dvd (by omega) hd; omega

/- Ping-Pong step lemma: given M (p copies of u), z (1 copy of wz), A_rem (copies of a),
   with v_p(u - a) = k ≥ 1, p^(k+1) ∣ (wz - a), and (u : ZMod r) ≠ a ∨ (wz : ZMod r) ≠ a,
   reaches a state with p copies of u* having p ∤ (u* - a), p ∤ (u* - b), (u* : ZMod r) ≠ a,
   consuming at most 2 elements of A_rem and leaving everything outside M ∪ {z} ∪ A_rem untouched! -/
lemma ping_pong_loop {p q n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrnep : r ≠ p) {a b : ℤ} (_hnd : ¬((p : ℤ) ∣ b - a)) :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (w : Fin n → ℤ) (M A_rem : Finset (Fin n)) (z : Fin n) (u wz : ℤ),
    M.card = p → z ∉ M → Disjoint M A_rem → z ∉ A_rem → 2 ≤ A_rem.card →
    (∀ i ∈ M, w i = u) → w z = wz → (∀ i ∈ A_rem, w i = a) →
    ((p : ℤ) ^ k ∣ u - a) → ¬((p : ℤ) ^ (k + 1) ∣ u - a) →
    ((p : ℤ) ^ (k + 1) ∣ wz - a) →
    ((u : ZMod r) ≠ a ∨ (wz : ZMod r) ≠ a) →
    ∃ (w' : Fin n → ℤ) (M' A_rem' : Finset (Fin n)) (u' : ℤ),
      Relation.ReflTransGen (Step p q) (fun i => (w i : ℚ)) (fun i => (w' i : ℚ)) ∧
      ∑ i, w' i = ∑ i, w i ∧
      energy w' ≤ energy w ∧
      M'.card = p ∧ (∀ i ∈ M', w' i = u') ∧
      A_rem' ⊆ A_rem ∧ A_rem.card - 2 ≤ A_rem'.card ∧
      (∀ i ∈ A_rem', w' i = a) ∧
      Disjoint M' A_rem' ∧
      (∀ i, i ∉ M → i ≠ z → i ∉ A_rem → w' i = w i ∧ i ∉ M') ∧
      ¬((p : ℤ) ∣ u' - a) ∧ ¬((p : ℤ) ∣ u' - b) ∧ (u' : ZMod r) ≠ a := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ w M A_rem z u wz hMc hzM hdisMA hzA hAc hMu hwz hAa hpk hnpk1 hpk1z hmodr
    by_cases hk0 : k = 0
    · -- Base case k + 1 = 1!
      subst hk0
      rw [pow_one] at hpk
      obtain ⟨c_u, hc_u⟩ := hpk
      obtain ⟨c_w, hc_w⟩ := hpk1z
      have hpcu : ¬((p : ℤ) ∣ c_u) := by
        intro hd; apply hnpk1
        obtain ⟨m, hm⟩ := hd
        exact ⟨m, by rw [hc_u, hm]; ring⟩
      let ustar : ℕ → ℤ := fun t => a + ((p : ℤ) - (t : ℤ)) * c_u + (p : ℤ) * c_w
      have hnot_a : ∀ t, 1 ≤ t → t ≤ 3 → ¬((p : ℤ) ∣ ustar t - a) := by
        intro t ht1 ht3 hd
        apply hpcu
        have h1 : ustar t - a = (p : ℤ) * (c_u + c_w) - (t : ℤ) * c_u := by dsimp [ustar]; ring
        rw [h1] at hd
        have hd2 : (p : ℤ) ∣ (t : ℤ) * c_u := by
          have := dvd_sub (dvd_mul_right (p : ℤ) (c_u + c_w)) hd; simpa using this
        have hcop : IsCoprime (p : ℤ) (t : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime]
          exact hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by omega) h; omega
        exact hcop.dvd_of_dvd_mul_left hd2
      have hb_atmost1 : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ 3 → 1 ≤ t₂ → t₂ ≤ 3 →
          ((p : ℤ) ∣ ustar t₁ - b) → ((p : ℤ) ∣ ustar t₂ - b) → t₁ = t₂ := by
        intro t₁ t₂ h1a h1b h2a h2b hd1 hd2
        have hsub : (p : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) * c_u := by
          have h := dvd_sub hd1 hd2
          have heq : (ustar t₁ - b) - (ustar t₂ - b) = ((t₂ : ℤ) - (t₁ : ℤ)) * c_u := by dsimp [ustar]; ring
          rwa [heq] at h
        have hnd' : ¬((p : ℤ) ∣ c_u) := hpcu
        have hd_diff : (p : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ) := by
          have hnat : p ∣ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs * c_u.natAbs := by
            have := Int.natAbs_dvd_natAbs.mpr hsub
            simpa [Int.natAbs_mul] using this
          rcases hp.dvd_mul.mp hnat with h1 | h2
          · exact Int.natCast_dvd.mpr h1
          · exact absurd (Int.natCast_dvd.mpr h2) hnd'
        have hle := Int.natAbs_dvd_natAbs.mpr hd_diff
        by_contra hne
        have hpos : 0 < ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := by omega
        have := Nat.le_of_dvd hpos (by simpa using hle)
        omega
      have hr_atmost1 : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ 3 → 1 ≤ t₂ → t₂ ≤ 3 →
          (ustar t₁ : ZMod r) = a → (ustar t₂ : ZMod r) = a → t₁ = t₂ := by
        intro t₁ t₂ h1a h1b h2a h2b hr1 hr2
        let : Fact r.Prime := ⟨hr⟩
        have hpr0 : (p : ZMod r) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_iff_eq hr.ne_one]; exact hrnep.symm
        by_cases hcu0 : (c_u : ZMod r) = 0
        · exfalso
          have hur : (u : ZMod r) = a := by
            have h1 := congrArg (fun x : ℤ => (x : ZMod r)) hc_u
            push_cast at h1; rw [hcu0, mul_zero] at h1; exact sub_eq_zero.mp h1
          have hwr : (wz : ZMod r) ≠ a := hmodr.resolve_left (not_not.mpr hur)
          have hcw0 : (c_w : ZMod r) ≠ 0 := by
            intro h0; apply hwr
            have h1 := congrArg (fun x : ℤ => (x : ZMod r)) hc_w
            push_cast at h1; rw [h0, mul_zero] at h1; exact sub_eq_zero.mp h1
          have h1 : ((ustar t₁ - a : ℤ) : ZMod r) = 0 := by push_cast; exact sub_eq_zero.mpr hr1
          have h2 : ustar t₁ - a = ((p : ℤ) - (t₁ : ℤ)) * c_u + (p : ℤ) * c_w := by dsimp [ustar]; ring
          rw [h2] at h1; push_cast at h1; rw [hcu0, mul_zero, zero_add] at h1
          exact mul_ne_zero hpr0 hcw0 h1
        · have hsub : (((t₂ : ℤ) - (t₁ : ℤ) : ℤ) : ZMod r) * (c_u : ZMod r) = 0 := by
            have h1 : ((ustar t₁ - ustar t₂ : ℤ) : ZMod r) = 0 := by push_cast; rw [hr1, hr2, sub_self]
            have h2 : ustar t₁ - ustar t₂ = ((t₂ : ℤ) - (t₁ : ℤ)) * c_u := by dsimp [ustar]; ring
            rw [h2] at h1; simpa using h1
          have hd : (r : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hsub).resolve_right hcu0)
          by_contra hne
          have hpos : 0 < ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := by omega
          have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hd)
          omega
      have hex_t : ∃ t, 1 ≤ t ∧ t ≤ 3 ∧ ¬((p : ℤ) ∣ ustar t - b) ∧ (ustar t : ZMod r) ≠ a := by
        by_cases h1 : ¬((p : ℤ) ∣ ustar 1 - b) ∧ (ustar 1 : ZMod r) ≠ a
        · exact ⟨1, by omega, by omega, h1.1, h1.2⟩
        by_cases h2 : ¬((p : ℤ) ∣ ustar 2 - b) ∧ (ustar 2 : ZMod r) ≠ a
        · exact ⟨2, by omega, by omega, h2.1, h2.2⟩
        by_cases h3 : ¬((p : ℤ) ∣ ustar 3 - b) ∧ (ustar 3 : ZMod r) ≠ a
        · exact ⟨3, by omega, by omega, h3.1, h3.2⟩
        exfalso
        -- Pigeonhole on {1, 2, 3} with 2 failure conditions each occurring ≤ 1 time!
        by_cases hb1 : (p : ℤ) ∣ ustar 1 - b
        · have h2r : (ustar 2 : ZMod r) = a := by
            by_contra hn; exact h2 ⟨fun hb2 => by have := hb_atmost1 1 2 (by omega) (by omega) (by omega) (by omega) hb1 hb2; omega, hn⟩
          have h3r : (ustar 3 : ZMod r) = a := by
            by_contra hn; exact h3 ⟨fun hb3 => by have := hb_atmost1 1 3 (by omega) (by omega) (by omega) (by omega) hb1 hb3; omega, hn⟩
          have := hr_atmost1 2 3 (by omega) (by omega) (by omega) (by omega) h2r h3r; omega
        · have h1r : (ustar 1 : ZMod r) = a := by by_contra hn; exact h1 ⟨hb1, hn⟩
          have hb2 : (p : ℤ) ∣ ustar 2 - b := by
            by_contra hn; exact h2 ⟨hn, fun hr2 => by have := hr_atmost1 1 2 (by omega) (by omega) (by omega) (by omega) h1r hr2; omega⟩
          have hb3 : (p : ℤ) ∣ ustar 3 - b := by
            by_contra hn; exact h3 ⟨hn, fun hr3 => by have := hr_atmost1 1 3 (by omega) (by omega) (by omega) (by omega) h1r hr3; omega⟩
          have := hb_atmost1 2 3 (by omega) (by omega) (by omega) (by omega) hb2 hb3; omega
      obtain ⟨t, ht1, ht3, hnb, hnr⟩ := hex_t
      obtain ⟨M₁, hM₁sub, hM₁card⟩ := exists_subset_card_eq (show p - t ≤ M.card by omega)
      obtain ⟨A₁, hA₁sub, hA₁card⟩ := exists_subset_card_eq (show t - 1 ≤ A_rem.card by omega)
      let S := insert z (M₁ ∪ A₁)
      have hdisMA₁ : Disjoint M₁ A₁ := Disjoint.mono hM₁sub hA₁sub hdisMA
      have hz_not : z ∉ M₁ ∪ A₁ := by
        intro hm; rcases mem_union.mp hm with h | h
        · exact hzM (hM₁sub h)
        · exact hzA (hA₁sub h)
      have hScard : S.card = p := by
        rw [card_insert_of_notMem hz_not, card_union_of_disjoint hdisMA₁, hM₁card, hA₁card]; omega
      have hsumS : ∑ i ∈ S, w i = (S.card : ℤ) * ustar t := by
        rw [hScard, sum_insert hz_not, sum_union hdisMA₁, hwz,
            sum_eq_card_nsmul (b := u) (fun i hi => hMu i (hM₁sub hi)),
            sum_eq_card_nsmul (b := a) (fun i hi => hAa i (hA₁sub hi)),
            hM₁card, hA₁card, nsmul_eq_mul, nsmul_eq_mul]
        have hu_eq : u = a + (p : ℤ) * c_u := by linarith
        have hw_eq : wz = a + (p : ℤ) ^ 2 * c_w := by
          have : (0 + 1 + 1 : ℕ) = 2 := rfl
          rw [this] at hc_w; linarith
        have h1 : ((p - t : ℕ) : ℤ) = (p : ℤ) - (t : ℤ) := by omega
        have h2 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rw [hu_eq, hw_eq, h1, h2]; dsimp [ustar]; ring
      let w' := imove S w (ustar t)
      refine ⟨w', S, A_rem \ A₁, ustar t,
        Relation.ReflTransGen.single (imove_step (Or.inl hScard) (by rw [hScard]; exact hp.pos) hsumS),
        imove_sum hsumS, imove_energy_le hsumS,
        hScard, fun i hi => by simp [w', imove, hi],
        sdiff_subset, by rw [card_sdiff_of_subset hA₁sub, hA₁card]; omega,
        fun i hi => by
          obtain ⟨hiAr, hinA₁⟩ := mem_sdiff.mp hi
          have hiS : i ∉ S := fun hm => by
            rcases mem_insert.mp hm with rfl | hMA
            · exact hzA hiAr
            · rcases mem_union.mp hMA with hM | hA
              · exact disjoint_left.mp hdisMA (hM₁sub hM) hiAr
              · exact hinA₁ hA
          simp [w', imove, hiS, hAa i hiAr], ?_, ?_,
        hnot_a t ht1 ht3, hnb, hnr⟩
      · rw [disjoint_left]; intro i hiS hiA
        obtain ⟨hiAr, hinA₁⟩ := mem_sdiff.mp hiA
        rcases mem_insert.mp hiS with rfl | hMA
        · exact hzA hiAr
        · rcases mem_union.mp hMA with hM | hA
          · exact disjoint_left.mp hdisMA (hM₁sub hM) hiAr
          · exact hinA₁ hA
      · intro i hiM hiz hiA
        have hiS : i ∉ S := by
          intro hmem; rcases mem_insert.mp hmem with rfl | hMA
          · exact hiz rfl
          · rcases mem_union.mp hMA with hM | hA
            · exact hiM (hM₁sub hM)
            · exact hiA (hA₁sub hA)
        exact ⟨by simp [w', imove, hiS], hiS⟩
    · -- Inductive step: k ≥ 1 (so k + 1 ≥ 2)!
      have hk1 : 1 ≤ k := by omega
      obtain ⟨y, hyM⟩ := card_pos.mp (by omega : 0 < M.card)
      let S := insert z (M.erase y)
      have hz_not : z ∉ M.erase y := fun h => hzM (mem_erase.mp h).2
      have hScard : S.card = p := by
        rw [card_insert_of_notMem hz_not, card_erase_of_mem hyM, hMc]; omega
      obtain ⟨c_u, hc_u⟩ := hpk
      obtain ⟨c_w, hc_w⟩ := hpk1z
      let u₁ : ℤ := a + (p : ℤ) ^ k * (((p : ℤ) - 1) * c_u + (p : ℤ) * c_w)
      have hsumS : ∑ i ∈ S, w i = (S.card : ℤ) * u₁ := by
        rw [hScard, sum_insert hz_not, hwz,
            sum_eq_card_nsmul (b := u) (fun i hi => hMu i (mem_erase.mp hi).2),
            card_erase_of_mem hyM, hMc, nsmul_eq_mul]
        have hu_eq : u = a + (p : ℤ) ^ (k + 1) * c_u := by linarith
        have hw_eq : wz = a + (p : ℤ) ^ (k + 1 + 1) * c_w := by linarith
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [hu_eq, hw_eq, hp1]; dsimp [u₁]; ring
      let w₁ := imove S w u₁
      have hstep : Step p q (fun i => (w i : ℚ)) (fun i => (w₁ i : ℚ)) :=
        imove_step (Or.inl hScard) (by rw [hScard]; exact hp.pos) hsumS
      have hy_notS : y ∉ S := by
        intro hm; rcases mem_insert.mp hm with rfl | h
        · exact hzM hyM
        · exact (mem_erase.mp h).1 rfl
      have hdisSA : Disjoint S A_rem := by
        rw [disjoint_left]; intro i hiS hiA
        rcases mem_insert.mp hiS with rfl | hM
        · exact hzA hiA
        · exact disjoint_left.mp hdisMA (mem_erase.mp hM).2 hiA
      have hyA : y ∉ A_rem := fun h => disjoint_left.mp hdisMA hyM h
      have hpk_u1 : (p : ℤ) ^ k ∣ u₁ - a := ⟨((p : ℤ) - 1) * c_u + (p : ℤ) * c_w, by dsimp [u₁]; ring⟩
      have hnpk1_u1 : ¬((p : ℤ) ^ (k + 1) ∣ u₁ - a) := by
        intro hd
        apply hnpk1
        have h1 : u₁ - a = (p : ℤ) ^ k * (((p : ℤ) - 1) * c_u + (p : ℤ) * c_w) := by dsimp [u₁]; ring
        rw [h1, pow_succ] at hd
        have hd' : (p : ℤ) ∣ ((p : ℤ) - 1) * c_u + (p : ℤ) * c_w := by
          obtain ⟨m, hm⟩ := hd
          have hpos : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by omega)
          have hm' : (p : ℤ) ^ k * (((p : ℤ) - 1) * c_u + (p : ℤ) * c_w) = (p : ℤ) ^ k * ((p : ℤ) * m) := by linarith
          exact ⟨m, mul_left_cancel₀ hpos hm'⟩
        have hd_cu : (p : ℤ) ∣ c_u := by
          have h2 : c_u = (p : ℤ) * (c_u + c_w) - (((p : ℤ) - 1) * c_u + (p : ℤ) * c_w) := by ring
          rw [h2]; exact dvd_sub (dvd_mul_right _ _) hd'
        obtain ⟨m, hm⟩ := hd_cu
        exact ⟨m, by rw [hc_u, hm]; ring⟩
      have hmodr1 : (u₁ : ZMod r) ≠ a ∨ (u : ZMod r) ≠ a := by
        by_contra! hboth
        obtain ⟨hu1a, hua⟩ := hboth
        have hwa : (wz : ZMod r) = a := by
          have h1 : (p : ℤ) * u₁ = ((p : ℤ) - 1) * u + wz := by
            have hu_eq : u = a + (p : ℤ) ^ (k + 1) * c_u := by linarith
            have hw_eq : wz = a + (p : ℤ) ^ (k + 1 + 1) * c_w := by linarith
            rw [hu_eq, hw_eq]; dsimp [u₁]; ring
          have hm := congrArg (fun x : ℤ => (x : ZMod r)) h1
          push_cast at hm; rw [hu1a, hua] at hm
          linear_combination -hm
        rcases hmodr with h | h
        · exact h hua
        · exact h hwa
      obtain ⟨w', M', A_rem', u', hpath, hsum', hen', hM'c, hM'u, hA'sub, hA'c, hA'a, hdisM'A', hout, hna, hnb, hnr⟩ :=
        ih hk1 w₁ S A_rem y u₁ u hScard hy_notS hdisSA hyA hAc
          (fun i hi => by simp [w₁, imove, hi])
          (by simp [w₁, imove, hy_notS, hMu y hyM])
          (fun i hi => by simp [w₁, imove, disjoint_left.mp hdisSA.symm hi, hAa i hi])
          hpk_u1 hnpk1_u1 ⟨c_u, hc_u⟩ hmodr1
      refine ⟨w', M', A_rem', u', Relation.ReflTransGen.head hstep hpath,
        by rw [hsum', imove_sum hsumS], le_trans hen' (imove_energy_le hsumS),
        hM'c, hM'u, hA'sub, hA'c, hA'a, hdisM'A', ?_, hna, hnb, hnr⟩
      intro i hiM hiz hiA
      have hiS : i ∉ S := fun hm => by
        rcases mem_insert.mp hm with rfl | hM
        · exact hiz rfl
        · exact hiM (mem_erase.mp hM).2
      have hiy : i ≠ y := fun h => hiM (h ▸ hyM)
      have ho := hout i hiS hiy hiA
      exact ⟨by rw [ho.1]; simp [w₁, imove, hiS], ho.2⟩

/- Standalone helper for the final two disjoint p-moves of Step 3.4. -/
lemma small_X_finish_two_moves {p q n r : ℕ} (hp : p.Prime) (hrp : r.Prime)
    {v w₂ : Fin n → ℤ} (hv : Inv p q n v)
    (hpath : Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) (fun i => (w₂ i : ℚ)))
    (hsum2 : ∑ i, w₂ i = 0) (hen2 : energy w₂ < energy v)
    {a b u_star : ℤ} (habr : (a : ZMod r) = (b : ZMod r)) (hnr : (u_star : ZMod r) ≠ a)
    {M₂ A_rem2 B_rem2 : Finset (Fin n)} {x₁ : Fin n}
    (hM2c : M₂.card = p) (hM2u : ∀ i ∈ M₂, w₂ i = u_star)
    (hdisM2A2 : Disjoint M₂ A_rem2) (hdisM2B2 : Disjoint M₂ B_rem2) (hdisA2B2 : Disjoint A_rem2 B_rem2)
    (hA2a : ∀ i ∈ A_rem2, w₂ i = a) (hB2b : ∀ i ∈ B_rem2, w₂ i = b)
    (hX2 : ∀ i : Fin n, v i ≠ a → v i ≠ b → i ≠ x₁ → w₂ i = v i ∧ i ∉ M₂ ∧ i ∉ A_rem2 ∧ i ∉ B_rem2)
    (k₁ i₁ j₁ k₂ i₂ j₂ : ℕ)
    (htot1 : k₁ + i₁ + j₁ = p) (htot2 : k₂ + i₂ + j₂ = p)
    (hktot : k₁ + k₂ ≤ p) (hitot : i₁ + i₂ + 1 ≤ A_rem2.card) (hjtot : j₁ + j₂ + 1 ≤ B_rem2.card)
    (hdvd1 : (p : ℤ) ∣ (k₁ : ℤ) * u_star + (i₁ : ℤ) * a + (j₁ : ℤ) * b)
    (hdvd2 : (p : ℤ) ∣ (k₂ : ℤ) * u_star + (i₂ : ℤ) * a + (j₂ : ℤ) * b)
    (hnd_k : ¬((r : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ))) :
    Descends p q n v := by
  right
  obtain ⟨μ₁, hμ₁⟩ := hdvd1
  obtain ⟨μ₂, hμ₂⟩ := hdvd2
  obtain ⟨M₂₁, hM₂₁sub, hM₂₁c⟩ := exists_subset_card_eq (show k₁ ≤ M₂.card by omega)
  obtain ⟨M₂₂, hM₂₂sub, hM₂₂c⟩ := exists_subset_card_eq (show k₂ ≤ (M₂ \ M₂₁).card by
    rw [card_sdiff_of_subset hM₂₁sub, hM₂₁c]; omega)
  obtain ⟨A₂₁, hA₂₁sub, hA₂₁c⟩ := exists_subset_card_eq (show i₁ ≤ A_rem2.card by omega)
  obtain ⟨A₂₂, hA₂₂sub, hA₂₂c⟩ := exists_subset_card_eq (show i₂ ≤ (A_rem2 \ A₂₁).card by
    rw [card_sdiff_of_subset hA₂₁sub, hA₂₁c]; omega)
  obtain ⟨B₂₁, hB₂₁sub, hB₂₁c⟩ := exists_subset_card_eq (show j₁ ≤ B_rem2.card by omega)
  obtain ⟨B₂₂, hB₂₂sub, hB₂₂c⟩ := exists_subset_card_eq (show j₂ ≤ (B_rem2 \ B₂₁).card by
    rw [card_sdiff_of_subset hB₂₁sub, hB₂₁c]; omega)
  have hM₂₂sub' : M₂₂ ⊆ M₂ := hM₂₂sub.trans sdiff_subset
  have hA₂₂sub' : A₂₂ ⊆ A_rem2 := hA₂₂sub.trans sdiff_subset
  have hB₂₂sub' : B₂₂ ⊆ B_rem2 := hB₂₂sub.trans sdiff_subset
  have hdisM12 : Disjoint M₂₁ M₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hM₂₂sub h2)).2 h1
  have hdisA12 : Disjoint A₂₁ A₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hA₂₂sub h2)).2 h1
  have hdisB12 : Disjoint B₂₁ B₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hB₂₂sub h2)).2 h1
  let S₂ := M₂₁ ∪ (A₂₁ ∪ B₂₁)
  let S₃ := M₂₂ ∪ (A₂₂ ∪ B₂₂)
  have hdisAB1 : Disjoint A₂₁ B₂₁ := hdisA2B2.mono hA₂₁sub hB₂₁sub
  have hdisAB2 : Disjoint A₂₂ B₂₂ := hdisA2B2.mono hA₂₂sub' hB₂₂sub'
  have hdisMAB1 : Disjoint M₂₁ (A₂₁ ∪ B₂₁) :=
    disjoint_union_right.mpr ⟨hdisM2A2.mono hM₂₁sub hA₂₁sub, hdisM2B2.mono hM₂₁sub hB₂₁sub⟩
  have hdisMAB2 : Disjoint M₂₂ (A₂₂ ∪ B₂₂) :=
    disjoint_union_right.mpr ⟨hdisM2A2.mono hM₂₂sub' hA₂₂sub', hdisM2B2.mono hM₂₂sub' hB₂₂sub'⟩
  have hdisS23 : Disjoint S₂ S₃ := by
    rw [disjoint_left]; intro u hu1 hu2
    rcases mem_union.mp hu1 with hM1 | hAB1
    · rcases mem_union.mp hu2 with hM2 | hAB2
      · exact disjoint_left.mp hdisM12 hM1 hM2
      · rcases mem_union.mp hAB2 with hA2 | hB2
        · exact disjoint_left.mp hdisM2A2 (hM₂₁sub hM1) (hA₂₂sub' hA2)
        · exact disjoint_left.mp hdisM2B2 (hM₂₁sub hM1) (hB₂₂sub' hB2)
    · rcases mem_union.mp hAB1 with hA1 | hB1
      · rcases mem_union.mp hu2 with hM2 | hAB2
        · exact disjoint_left.mp hdisM2A2 (hM₂₂sub' hM2) (hA₂₁sub hA1)
        · rcases mem_union.mp hAB2 with hA2 | hB2
          · exact disjoint_left.mp hdisA12 hA1 hA2
          · exact disjoint_left.mp hdisA2B2 (hA₂₁sub hA1) (hB₂₂sub' hB2)
      · rcases mem_union.mp hu2 with hM2 | hAB2
        · exact disjoint_left.mp hdisM2B2 (hM₂₂sub' hM2) (hB₂₁sub hB1)
        · rcases mem_union.mp hAB2 with hA2 | hB2
          · exact disjoint_left.mp hdisA2B2 (hA₂₂sub' hA2) (hB₂₁sub hB1)
          · exact disjoint_left.mp hdisB12 hB1 hB2
  have hS₂c : S₂.card = p := by
    rw [card_union_of_disjoint hdisMAB1, card_union_of_disjoint hdisAB1, hM₂₁c, hA₂₁c, hB₂₁c]; omega
  have hS₃c : S₃.card = p := by
    rw [card_union_of_disjoint hdisMAB2, card_union_of_disjoint hdisAB2, hM₂₂c, hA₂₂c, hB₂₂c]; omega
  have hsumS₂ : ∑ u ∈ S₂, w₂ u = (S₂.card : ℤ) * μ₁ := by
    rw [hS₂c, sum_union hdisMAB1, sum_union hdisAB1,
        sum_eq_card_nsmul (b := u_star) (fun u hu => hM2u u (hM₂₁sub hu)),
        sum_eq_card_nsmul (b := a) (fun u hu => hA2a u (hA₂₁sub hu)),
        sum_eq_card_nsmul (b := b) (fun u hu => hB2b u (hB₂₁sub hu)),
        hM₂₁c, hA₂₁c, hB₂₁c, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  let w₃ := imove S₂ w₂ μ₁
  have hsumS₃ : ∑ u ∈ S₃, w₃ u = (S₃.card : ℤ) * μ₂ := by
    have heq : ∑ u ∈ S₃, w₃ u = ∑ u ∈ S₃, w₂ u :=
      sum_congr rfl fun u hu => by simp [w₃, imove, disjoint_left.mp hdisS23.symm hu]
    rw [heq, hS₃c, sum_union hdisMAB2, sum_union hdisAB2,
        sum_eq_card_nsmul (b := u_star) (fun u hu => hM2u u (hM₂₂sub' hu)),
        sum_eq_card_nsmul (b := a) (fun u hu => hA2a u (hA₂₂sub' hu)),
        sum_eq_card_nsmul (b := b) (fun u hu => hB2b u (hB₂₂sub' hu)),
        hM₂₂c, hA₂₂c, hB₂₂c, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  let w₄ := imove S₃ w₃ μ₂
  have hstep2 : Step p q (fun i => (w₂ i : ℚ)) (fun i => (w₃ i : ℚ)) :=
    imove_step (Or.inl hS₂c) (by rw [hS₂c]; exact hp.pos) hsumS₂
  have hstep3 : Step p q (fun i => (w₃ i : ℚ)) (fun i => (w₄ i : ℚ)) :=
    imove_step (Or.inl hS₃c) (by rw [hS₃c]; exact hp.pos) hsumS₃
  have hμne : μ₁ ≠ μ₂ := by
    intro heq
    let : Fact r.Prime := ⟨hrp⟩
    have hdiff_z : (p : ℤ) * (μ₁ - μ₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * (u_star - a) + ((j₁ : ℤ) - (j₂ : ℤ)) * (b - a) := by
      have h1 : (p : ℤ) = (k₁ : ℤ) + (i₁ : ℤ) + (j₁ : ℤ) := by omega
      have h2 : (p : ℤ) = (k₂ : ℤ) + (i₂ : ℤ) + (j₂ : ℤ) := by omega
      linear_combination -hμ₁ + hμ₂ - a * h1 + a * h2
    rw [heq, sub_self, mul_zero] at hdiff_z
    have hmod := congrArg (fun z : ℤ => (z : ZMod r)) hdiff_z
    push_cast at hmod
    rw [← habr, sub_self, mul_zero, add_zero] at hmod
    have hu_ne0 : ((u_star : ZMod r) - (a : ZMod r)) ≠ 0 := sub_ne_zero.mpr hnr
    have hk_zero : ((k₁ : ZMod r) - (k₂ : ZMod r)) = 0 :=
      (mul_eq_zero.mp hmod.symm).resolve_right hu_ne0
    apply hnd_k
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hk_zero)
  have hA_surv : 0 < (A_rem2 \ (A₂₁ ∪ A₂₂)).card := by
    rw [card_sdiff_of_subset (union_subset hA₂₁sub hA₂₂sub'), card_union_of_disjoint hdisA12, hA₂₁c, hA₂₂c]; omega
  have hB_surv : 0 < (B_rem2 \ (B₂₁ ∪ B₂₂)).card := by
    rw [card_sdiff_of_subset (union_subset hB₂₁sub hB₂₂sub'), card_union_of_disjoint hdisB12, hB₂₁c, hB₂₂c]; omega
  obtain ⟨ya, hya⟩ := card_pos.mp hA_surv
  obtain ⟨yb, hyb⟩ := card_pos.mp hB_surv
  have hya_out : ya ∉ S₂ ∧ ya ∉ S₃ := by
    obtain ⟨hyaA, hyan⟩ := mem_sdiff.mp hya
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2A2 (hM₂₁sub hM) hyaA
      · rcases mem_union.mp hAB with hA | hB
        · exact hyan (mem_union_left _ hA)
        · exact disjoint_left.mp hdisA2B2 hyaA (hB₂₁sub hB)
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2A2 (hM₂₂sub' hM) hyaA
      · rcases mem_union.mp hAB with hA | hB
        · exact hyan (mem_union_right _ hA)
        · exact disjoint_left.mp hdisA2B2 hyaA (hB₂₂sub' hB)
  have hyb_out : yb ∉ S₂ ∧ yb ∉ S₃ := by
    obtain ⟨hybB, hybn⟩ := mem_sdiff.mp hyb
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2B2 (hM₂₁sub hM) hybB
      · rcases mem_union.mp hAB with hA | hB
        · exact disjoint_left.mp hdisA2B2 (hA₂₁sub hA) hybB
        · exact hybn (mem_union_left _ hB)
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2B2 (hM₂₂sub' hM) hybB
      · rcases mem_union.mp hAB with hA | hB
        · exact disjoint_left.mp hdisA2B2 (hA₂₂sub' hA) hybB
        · exact hybn (mem_union_right _ hB)
  refine ⟨w₄, (hpath.tail hstep2).tail hstep3,
    ⟨by rw [imove_sum hsumS₃, imove_sum hsumS₂, hsum2], ?_, μ₁, μ₂, hμne, ?_, ?_⟩,
    lt_of_le_of_lt (le_trans (imove_energy_le hsumS₃) (imove_energy_le hsumS₂)) hen2⟩
  · intro r' hr'
    by_cases habr' : (a : ZMod r') ≠ (b : ZMod r')
    · refine ⟨ya, yb, ?_⟩
      simp [w₄, w₃, imove, hya_out.1, hya_out.2, hyb_out.1, hyb_out.2,
            hA2a ya (mem_sdiff.mp hya).1, hB2b yb (mem_sdiff.mp hyb).1, habr']
    · push Not at habr'
      obtain ⟨_, hr'n, _, _⟩ := mem_FSet_props hr'
      let Bad := Finset.univ.filter fun u => (v u : ZMod r') ≠ a
      have h2b : 2 ≤ Bad.card := card_not_congr_ge_two hv.1 hr'n (hv.2.1 r' hr') a
      obtain ⟨u, huB, hux1⟩ := Finset.exists_mem_ne (by omega : 1 < Bad.card) x₁
      have hune : (v u : ZMod r') ≠ a := (mem_filter.mp huB).2
      obtain ⟨hw2u, huM2, huA2, huB2⟩ := hX2 u (fun h => hune (by rw [h])) (fun h => hune (by rw [h, ← habr'])) hux1
      have huS2 : u ∉ S₂ := fun hm => by
        rcases mem_union.mp hm with hM | hAB
        · exact huM2 (hM₂₁sub hM)
        · rcases mem_union.mp hAB with hA | hB
          · exact huA2 (hA₂₁sub hA)
          · exact huB2 (hB₂₁sub hB)
      have huS3 : u ∉ S₃ := fun hm => by
        rcases mem_union.mp hm with hM | hAB
        · exact huM2 (hM₂₂sub' hM)
        · rcases mem_union.mp hAB with hA | hB
          · exact huA2 (hA₂₂sub' hA)
          · exact huB2 (hB₂₂sub' hB)
      refine ⟨u, ya, ?_⟩
      simp [w₄, w₃, imove, huS2, huS3, hya_out.1, hya_out.2, hw2u, hA2a ya (mem_sdiff.mp hya).1, hune]
  · apply le_trans (by omega : p ≤ S₂.card)
    apply card_le_card; intro u hu
    exact mem_filter.mpr ⟨mem_univ _, by simp [w₄, w₃, imove, disjoint_left.mp hdisS23 hu, hu]⟩
  · exact le_trans (by omega : p ≤ S₃.card) valCount_imove_ge_self

/- Full Step 3.4: p ≥ 5, Branch II, d ≥ 3, |X| ≤ 2*d - 1. -/
lemma two_blocks_small_X {p q n : ℕ} (hp : p.Prime) (op : Odd p) (hp5 : 5 ≤ p)
    (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hsingle_gamma : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a ∧ mixMean p a b (v u) ≠ b) →
      valCount v a - p + 1 ≤ mixCoeff p a b (v u) ∧
      mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2)
    (hX_small : (Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ b).card ≤
      2 * ((FSet p q n).filter fun r => (a : ZMod r) = (b : ZMod r)).card - 1)
    (hgam_ne : ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧
      valCount v a - p + 1 ≤ mixCoeff p a b (v u) ∧
      mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2) :
    Descends p q n v := by
  set ea := valCount v a - p
  set eb := valCount v b - p
  set X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ b
  set F_bad := (FSet p q n).filter fun r => (a : ZMod r) = (b : ZMod r)
  set d := F_bad.card
  obtain ⟨xg0, hxg0a, hxg0b, hxg0_1, hxg0_2⟩ := hgam_ne
  have hea_eb : ea + eb ≤ p - 3 := by omega
  let s := p - ea - eb
  have hs3 : 3 ≤ s := by omega
  -- Partition Finset.univ = valSet v a ∪ valSet v b ∪ X
  have hpart : valCount v a + valCount v b + X.card = n := by
    have hdis_ab : Disjoint (valSet v a) (valSet v b) := by
      rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
    have hdis_ABX : Disjoint (valSet v a ∪ valSet v b) X := by
      rw [disjoint_left]; intro u h1 h2
      rcases mem_union.mp h1 with hA | hB
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
    have hunion : valSet v a ∪ valSet v b ∪ X = Finset.univ := by
      ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h1 : v u = a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v u = b
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, card_univ, Fintype.card_fin] at hc
    exact hc
  have hX_ge : s + 1 ≤ X.card := by omega
  have hd3 : 3 ≤ d := by omega
  have hs_le : s ≤ 2 * d - 2 := by omega
  -- Prove 4 * s + 5 ≤ p from prime-product bounds on F_bad!
  have h4s : 4 * s + 5 ≤ p := by
    have hprod_dvd : (∏ r ∈ F_bad, r) ∣ n := prod_primes_dvd_of_forall fun r hr =>
      ⟨(mem_FSet_props (mem_filter.mp hr).1).1, (mem_FSet_props (mem_filter.mp hr).1).2.1⟩
    have hprod_le : ∏ r ∈ F_bad, r ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    by_cases hd4 : 4 ≤ d
    · have h30 := prime_prod_ge_30_mul_card (fun r hr => (mem_FSet_props (mem_filter.mp hr).1).1) hd4
      have : 30 * d ≤ n := le_trans h30 hprod_le; omega
    · have hd_eq3 : d = 3 := by omega
      have hn_le : n ≤ 3 * p + 2 := by omega
      have hno3 : 3 ∉ F_bad := by
        intro h3
        have h3n : 3 ∣ n := (mem_FSet_props (mem_filter.mp h3).1).2.1
        omega
      have h70 := prime_prod_ge_70_of_no3 (fun r hr => (mem_FSet_props (mem_filter.mp hr).1).1) hd3 hno3
      have : 70 ≤ n := le_trans h70 hprod_le; omega
  -- Pick r ∈ F_bad with r ≥ 5!
  have hex_r5 : ∃ r ∈ F_bad, 5 ≤ r := by
    have hrem : 0 < (F_bad \ ({2, 3} : Finset ℕ)).card := by
      have h1 : F_bad.card - ({2, 3} : Finset ℕ).card ≤ (F_bad \ ({2, 3} : Finset ℕ)).card :=
        le_card_sdiff _ _
      have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
      omega
    obtain ⟨r, hr⟩ := card_pos.mp hrem
    obtain ⟨hrF, hrn23⟩ := mem_sdiff.mp hr
    have hrp := (mem_FSet_props (mem_filter.mp hrF).1).1
    have h2 : r ≠ 2 := fun h => hrn23 (by simp [h])
    have h3 : r ≠ 3 := fun h => hrn23 (by simp [h])
    have h4 : r ≠ 4 := fun h => by rw [h] at hrp; norm_num at hrp
    have := hrp.two_le
    exact ⟨r, hrF, by omega⟩
  obtain ⟨r, hrF, hr5⟩ := hex_r5
  obtain ⟨hrp, hrn, hrnep, _⟩ := mem_FSet_props (mem_filter.mp hrF).1
  have habr : (a : ZMod r) = (b : ZMod r) := (mem_filter.mp hrF).2
  -- Pick x₁ ∈ F_r (so x₁ ∈ X_γ and (v x₁ : ZMod r) ≠ a)
  have h2bad := card_not_congr_ge_two hv.1 hrn (hv.2.1 r (mem_filter.mp hrF).1) a
  obtain ⟨x₁, hx₁B⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun u => (v u : ZMod r) ≠ a).card)
  have hx₁_ne : (v x₁ : ZMod r) ≠ a := (mem_filter.mp hx₁B).2
  have hx₁a : v x₁ ≠ a := fun h => hx₁_ne (by rw [h])
  have hx₁b : v x₁ ≠ b := fun h => hx₁_ne (by rw [h, ← habr])
  have hx₁_u0_ne : (mixMean p a b (v x₁) : ZMod r) ≠ a :=
    mixMean_ne_mod_of_Fbad hp (mem_filter.mp hrF).1 hnd habr hx₁_ne
  have hx₁_gam := hsingle_gamma x₁ hx₁a hx₁b ⟨fun h => hx₁_u0_ne (by rw [h]), fun h => hx₁_u0_ne (by rw [h, ← habr])⟩
  -- Move 1: S₁ = {x₁} ∪ A₁ ∪ B₁
  let c₁ := mixCoeff p a b (v x₁)
  let j₁ := p - 1 - c₁
  let u₀ := mixMean p a b (v x₁)
  have hc₁_lt : c₁ < p := mixCoeff_lt hp a b (v x₁)
  have hY₁ : ∀ u ∈ ({x₁} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
    rw [mem_singleton.mp hu]; exact ⟨hx₁a, hx₁b⟩
  obtain ⟨S₁, hS₁c, hsumS₁, hS₁X, hArem1, hBrem1⟩ :=
    mk_block_set (by omega : a ≠ b) hY₁ (show c₁ ≤ valCount v a by omega) (show j₁ ≤ valCount v b by omega)
  have hS₁p : S₁.card = p := by rw [hS₁c, card_singleton]; omega
  have hsumS₁' : ∑ u ∈ S₁, v u = (S₁.card : ℤ) * u₀ := by
    rw [hS₁p, hsumS₁, sum_singleton]; exact (mixMean_spec hp hnd (v x₁)).symm
  have hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w := by
    have hx₁S₁ : x₁ ∈ S₁ := (hS₁X x₁ hx₁a hx₁b).mpr (mem_singleton_self _)
    have hc₁_pos : 1 ≤ c₁ := by omega
    have hlt_a : (valSet v a \ S₁).card < valCount v a := by omega
    have hex_a : ∃ u ∈ valSet v a, u ∈ S₁ := by
      by_contra! hdis
      have := sdiff_eq_left.mpr (disjoint_left.mpr hdis); rw [this] at hlt_a; exact lt_irrefl _ hlt_a
    obtain ⟨ua, hua, huaS⟩ := hex_a
    exact ⟨x₁, hx₁S₁, ua, huaS, by rw [(mem_filter.mp hua).2]; exact hx₁a⟩
  let w₁ := imove S₁ v u₀
  have hstep1 : Step p q (fun i => (v i : ℚ)) (fun i => (w₁ i : ℚ)) :=
    imove_step (Or.inl hS₁p) (by rw [hS₁p]; exact hp.pos) hsumS₁'
  have hen1 : energy w₁ < energy v := imove_energy_lt_of_ne hsumS₁' hne₁
  let A_rem1 := valSet v a \ S₁
  let B_rem1 := valSet v b \ S₁
  have hma1 : p - s + 2 ≤ A_rem1.card := by dsimp [A_rem1, s]; omega
  have hmb1 : p - s + 2 ≤ B_rem1.card := by dsimp [B_rem1, s]; omega
  -- Phase 2: Reach (w₂, M₂, A_rem2, B_rem2, u*) with p ∤ (u* - a), p ∤ (u* - b), (u* : ZMod r) ≠ a,
  -- and (d_a, d_b) ∈ {(s+2, s-1), (s-1, s+2)}!
  have hphase2 : ∃ (w₂ : Fin n → ℤ) (M₂ A_rem2 B_rem2 : Finset (Fin n)) (u_star : ℤ) (da db : ℕ),
      Relation.ReflTransGen (Step p q) (fun i => (w₁ i : ℚ)) (fun i => (w₂ i : ℚ)) ∧
      ∑ i, w₂ i = 0 ∧ energy w₂ ≤ energy w₁ ∧
      M₂.card = p ∧ (∀ i ∈ M₂, w₂ i = u_star) ∧
      A_rem2 ⊆ A_rem1 ∧ B_rem2 ⊆ B_rem1 ∧
      Disjoint M₂ A_rem2 ∧ Disjoint M₂ B_rem2 ∧ Disjoint A_rem2 B_rem2 ∧
      (∀ i ∈ A_rem2, w₂ i = a) ∧ (∀ i ∈ B_rem2, w₂ i = b) ∧
      (∀ i, i ∈ X → i ≠ x₁ → w₂ i = v i ∧ i ∉ M₂ ∧ i ∉ A_rem2 ∧ i ∉ B_rem2) ∧
      p - da + 1 ≤ A_rem2.card ∧ p - db + 1 ≤ B_rem2.card ∧
      da + db ≤ 2 * s + 1 ∧ 1 ≤ da ∧ 1 ≤ db ∧ da ≤ s + 2 ∧ db ≤ s + 2 ∧
      ¬((p : ℤ) ∣ u_star - a) ∧ ¬((p : ℤ) ∣ u_star - b) ∧ (u_star : ZMod r) ≠ a := by
    have hdisA1B1 : Disjoint A_rem1 B_rem1 := by
      rw [disjoint_left]; intro i h1 h2
      have := (mem_filter.mp (mem_sdiff.mp h1).1).2.symm.trans (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
    have hdisS1A1 : Disjoint S₁ A_rem1 := disjoint_sdiff_self_right.mono_left (subset_refl _)
    have hdisS1B1 : Disjoint S₁ B_rem1 := disjoint_sdiff_self_right.mono_left (subset_refl _)
    have hX_out : ∀ i, i ∈ X → i ≠ x₁ → i ∉ S₁ ∧ i ∉ A_rem1 ∧ i ∉ B_rem1 := by
      intro i hiX hix1
      have hia := (mem_filter.mp hiX).2.1
      have hib := (mem_filter.mp hiX).2.2
      refine ⟨fun hm => hix1 (mem_singleton.mp ((hS₁X i hia hib).mp hm)),
        fun hm => hia (mem_filter.mp (mem_sdiff.mp hm).1).2,
        fun hm => hib (mem_filter.mp (mem_sdiff.mp hm).1).2⟩
    by_cases hpa : (p : ℤ) ∣ u₀ - a
    · -- Ping-pong on A_rem1!
      have hu₀_nea : u₀ ≠ a := fun h => hx₁_u0_ne (by dsimp [u₀] at h; rw [h])
      let k := (u₀ - a).natAbs.factorization p
      have hk1 : 1 ≤ k := by
        have hd_nat : p ∣ (u₀ - a).natAbs := Int.natCast_dvd.mp hpa
        have hpos : 0 < (u₀ - a).natAbs.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_nea)) hd_nat
        exact hpos
      have hpk : (p : ℤ) ^ k ∣ u₀ - a := by
        have := Nat.ordProj_dvd (u₀ - a).natAbs p
        exact Int.natCast_dvd.mpr (by simpa [k] using this)
      have hnpk1 : ¬((p : ℤ) ^ (k + 1) ∣ u₀ - a) := by
        intro hd
        have hd_nat : p ^ (k + 1) ∣ (u₀ - a).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr hd
          simpa [Int.natAbs_pow] using this
        have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
          (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_nea))).mpr hd_nat p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hfac
        change k + 1 ≤ k at hfac; omega
      obtain ⟨z₀, hz₀⟩ := card_pos.mp (by omega : 0 < A_rem1.card)
      let A_rem0 := A_rem1.erase z₀
      have hA0c : 2 ≤ A_rem0.card := by rw [card_erase_of_mem hz₀]; omega
      obtain ⟨w', M', A_rem', u', hpath, hsum', hen', hM'c, hM'u, hA'sub, hA'c, hA'a, hdisM'A', hout, hna, hnb, hnr⟩ :=
        ping_pong_loop hp hp5 hrp hr5 hrnep hnd k hk1 w₁ S₁ A_rem0 z₀ u₀ a
          hS₁p (fun hm => disjoint_left.mp hdisS1A1 hm hz₀)
          (hdisS1A1.mono_right (erase_subset _ _)) (notMem_erase z₀ A_rem1) hA0c
          (fun i hi => by simp [w₁, imove, hi])
          (by simp [w₁, imove, (mem_sdiff.mp hz₀).2, (mem_filter.mp (mem_sdiff.mp hz₀).1).2])
          (fun i hi => by
            have hi1 := (mem_erase.mp hi).2
            simp [w₁, imove, (mem_sdiff.mp hi1).2, (mem_filter.mp (mem_sdiff.mp hi1).1).2])
          hpk hnpk1 (by rw [sub_self]; exact dvd_zero _) (Or.inl hx₁_u0_ne)
      have hB_out : ∀ i ∈ B_rem1, w' i = b ∧ i ∉ M' := by
        intro i hiB
        have hiS1 : i ∉ S₁ := disjoint_left.mp hdisS1B1.symm hiB
        have hiz0 : i ≠ z₀ := fun h => disjoint_left.mp hdisA1B1 (h ▸ hz₀) hiB
        have hiA0 : i ∉ A_rem0 := fun h => disjoint_left.mp hdisA1B1 (erase_subset _ _ h) hiB
        have ho := hout i hiS1 hiz0 hiA0
        exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1, (mem_filter.mp (mem_sdiff.mp hiB).1).2], ho.2⟩
      refine ⟨w', M', A_rem', B_rem1, u', s + 2, s - 1, hpath,
        by rw [hsum', imove_sum hsumS₁', hv.1], hen', hM'c, hM'u,
        hA'sub.trans (erase_subset _ _), subset_refl _, hdisM'A',
        disjoint_right.mpr fun i hi => (hB_out i hi).2,
        hdisA1B1.mono_left (hA'sub.trans (erase_subset _ _)),
        hA'a, fun i hi => (hB_out i hi).1, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega, hna, hnb, hnr⟩
      · intro i hiX hix1
        obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hiX hix1
        have hiz0 : i ≠ z₀ := fun h => hiA1 (h ▸ hz₀)
        have hiA0 : i ∉ A_rem0 := fun h => hiA1 (erase_subset _ _ h)
        have ho := hout i hiS1 hiz0 hiA0
        exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1], ho.2, fun h => hiA0 (hA'sub h), hiB1⟩
      · rw [card_erase_of_mem hz₀] at hA'c; omega
      · omega
    · by_cases hpb : (p : ℤ) ∣ u₀ - b
      · -- Ping-pong on B_rem1 (symmetric with a ↔ b)!
        have hnd_ba : ¬((p : ℤ) ∣ a - b) := fun h => hnd (by have := dvd_neg.mpr h; simpa using this)
        have hu₀_neb_mod : (u₀ : ZMod r) ≠ b := by rw [← habr]; exact hx₁_u0_ne
        have hu₀_neb : u₀ ≠ b := fun h => hu₀_neb_mod (by rw [h])
        let k := (u₀ - b).natAbs.factorization p
        have hk1 : 1 ≤ k := by
          have hd_nat : p ∣ (u₀ - b).natAbs := Int.natCast_dvd.mp hpb
          exact Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_neb)) hd_nat
        have hpk : (p : ℤ) ^ k ∣ u₀ - b := by
          have := Nat.ordProj_dvd (u₀ - b).natAbs p
          exact Int.natCast_dvd.mpr (by simpa [k] using this)
        have hnpk1 : ¬((p : ℤ) ^ (k + 1) ∣ u₀ - b) := by
          intro hd
          have hd_nat : p ^ (k + 1) ∣ (u₀ - b).natAbs := by
            have := Int.natAbs_dvd_natAbs.mpr hd
            simpa [Int.natAbs_pow] using this
          have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
            (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_neb))).mpr hd_nat p
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hfac
          change k + 1 ≤ k at hfac; omega
        obtain ⟨z₀, hz₀⟩ := card_pos.mp (by omega : 0 < B_rem1.card)
        let B_rem0 := B_rem1.erase z₀
        have hB0c : 2 ≤ B_rem0.card := by rw [card_erase_of_mem hz₀]; omega
        obtain ⟨w', M', B_rem', u', hpath, hsum', hen', hM'c, hM'u, hB'sub, hB'c, hB'b, hdisM'B', hout, hnb, hna, hnr⟩ :=
          ping_pong_loop hp hp5 hrp hr5 hrnep hnd_ba k hk1 w₁ S₁ B_rem0 z₀ u₀ b
            hS₁p (fun hm => disjoint_left.mp hdisS1B1 hm hz₀)
            (hdisS1B1.mono_right (erase_subset _ _)) (notMem_erase z₀ B_rem1) hB0c
            (fun i hi => by simp [w₁, imove, hi])
            (by simp [w₁, imove, (mem_sdiff.mp hz₀).2, (mem_filter.mp (mem_sdiff.mp hz₀).1).2])
            (fun i hi => by
              have hi1 := (mem_erase.mp hi).2
              simp [w₁, imove, (mem_sdiff.mp hi1).2, (mem_filter.mp (mem_sdiff.mp hi1).1).2])
            hpk hnpk1 (by rw [sub_self]; exact dvd_zero _) (Or.inl hu₀_neb_mod)
        have hA_out : ∀ i ∈ A_rem1, w' i = a ∧ i ∉ M' := by
          intro i hiA
          have hiS1 : i ∉ S₁ := disjoint_left.mp hdisS1A1.symm hiA
          have hiz0 : i ≠ z₀ := fun h => disjoint_left.mp hdisA1B1 hiA (h ▸ hz₀)
          have hiB0 : i ∉ B_rem0 := fun h => disjoint_left.mp hdisA1B1 hiA (erase_subset _ _ h)
          have ho := hout i hiS1 hiz0 hiB0
          exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1, (mem_filter.mp (mem_sdiff.mp hiA).1).2], ho.2⟩
        refine ⟨w', M', A_rem1, B_rem', u', s - 1, s + 2, hpath,
          by rw [hsum', imove_sum hsumS₁', hv.1], hen', hM'c, hM'u,
          subset_refl _, hB'sub.trans (erase_subset _ _),
          disjoint_right.mpr fun i hi => (hA_out i hi).2, hdisM'B',
          hdisA1B1.mono_right (hB'sub.trans (erase_subset _ _)),
          fun i hi => (hA_out i hi).1, hB'b, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega,
          hna, hnb, by rw [habr]; exact hnr⟩
        · intro i hiX hix1
          obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hiX hix1
          have hiz0 : i ≠ z₀ := fun h => hiB1 (h ▸ hz₀)
          have hiB0 : i ∉ B_rem0 := fun h => hiB1 (erase_subset _ _ h)
          have ho := hout i hiS1 hiz0 hiB0
          exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1], ho.2, hiA1, fun h => hiB0 (hB'sub h)⟩
        · omega
        · rw [card_erase_of_mem hz₀] at hB'c; omega
      · -- Neither p ∣ (u₀ - a) nor p ∣ (u₀ - b): no ping-pong needed!
        refine ⟨w₁, S₁, A_rem1, B_rem1, u₀, s - 1, s - 1, Relation.ReflTransGen.refl,
          by rw [imove_sum hsumS₁', hv.1], le_refl _, hS₁p, fun i hi => by simp [w₁, imove, hi],
          subset_refl _, subset_refl _, hdisS1A1, hdisS1B1, hdisA1B1,
          fun i hi => by simp [w₁, imove, (mem_sdiff.mp hi).2, (mem_filter.mp (mem_sdiff.mp hi).1).2],
          fun i hi => by simp [w₁, imove, (mem_sdiff.mp hi).2, (mem_filter.mp (mem_sdiff.mp hi).1).2],
          fun i hiX hix1 => by
            obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hiX hix1
            exact ⟨by simp [w₁, imove, hiS1], hiS1, hiA1, hiB1⟩,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpa, hpb, hx₁_u0_ne⟩
  obtain ⟨w₂, M₂, A_rem2, B_rem2, u_star, da, db, hpath2, hsum2, hen2, hM2c, hM2u,
    hA2sub, hB2sub, hdisM2A2, hdisM2B2, hdisA2B2, hA2a, hB2b, hX2, hma2, hmb2,
    hdsum, hda1, hdb1, hda_le, hdb_le, hna, hnb, hnr⟩ := hphase2
  -- Phase 3: Apply asymmetric_V_Vc to c₀ = mixCoeff p a b u_star (or swapped if c₀ > (p-1)/2)!
  let c₀ := mixCoeff p a b u_star
  have hc₀_lt : c₀ < p := mixCoeff_lt hp a b u_star
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0
    have hd := mixCoeff_dvd hp hnd u_star
    dsimp [c₀] at h0; rw [h0] at hd
    have heq : u_star + ((0 : ℕ) : ℤ) * a + ((p - 1 - 0 : ℕ) : ℤ) * b = (p : ℤ) * b + (u_star - b) := by
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq] at hd
    exact hnb (by have := dvd_sub hd (dvd_mul_right (p : ℤ) b); simpa using this)
  have hc₀_nep1 : c₀ ≠ p - 1 := by
    intro hp1
    have hd := mixCoeff_dvd hp hnd u_star
    dsimp [c₀] at hp1; rw [hp1] at hd
    have heq : u_star + ((p - 1 : ℕ) : ℤ) * a + ((p - 1 - (p - 1) : ℕ) : ℤ) * b = (p : ℤ) * a + (u_star - a) := by
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq] at hd
    exact hna (by have := dvd_sub hd (dvd_mul_right (p : ℤ) a); simpa using this)
  have finish_two_moves := small_X_finish_two_moves hp hrp hv (Relation.ReflTransGen.head hstep1 hpath2)
    hsum2 (lt_of_le_of_lt hen2 hen1) habr hnr hM2c hM2u hdisM2A2 hdisM2B2 hdisA2B2 hA2a hB2b
    (fun i hia hib hix1 => hX2 i (mem_filter.mpr ⟨mem_univ _, hia, hib⟩) hix1)
  -- Helper: divisibility of k * u_star + ((k*c₀)%p) * a + (p - k - (k*c₀)%p) * b by p!
  have hdvd_k : ∀ k, k + (k * c₀) % p ≤ p →
      (p : ℤ) ∣ (k : ℤ) * u_star + (((k * c₀) % p : ℕ) : ℤ) * a + ((p - k - (k * c₀) % p : ℕ) : ℤ) * b := by
    intro k hk_le
    let : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + (-1 - (c₀ : ZMod p)) * (b : ZMod p) = 0 := by
      have hd := mixCoeff_dvd hp hnd u_star
      have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      have hj : ((p - 1 - c₀ : ℕ) : ZMod p) = -1 - (c₀ : ZMod p) := by
        have htot : ((c₀ + (p - 1 - c₀) + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show c₀ + (p - 1 - c₀) + 1 = p by omega]
        rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
      push_cast at hm; change (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + ((p - 1 - c₀ : ℕ) : ZMod p) * (b : ZMod p) = 0 at hm
      rwa [hj] at hm
    have hi_mod : (((k * c₀) % p : ℕ) : ZMod p) = (k : ZMod p) * (c₀ : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
    have hj_mod : ((p - k - (k * c₀) % p : ℕ) : ZMod p) = -(k : ZMod p) - (((k * c₀) % p : ℕ) : ZMod p) := by
      have htot : ((k + (k * c₀) % p + (p - k - (k * c₀) % p) : ℕ) : ZMod p) = (p : ZMod p) := by
        rw [show k + (k * c₀) % p + (p - k - (k * c₀) % p) = p by omega]
      rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
    push_cast; rw [hj_mod, hi_mod]; linear_combination (k : ZMod p) * h1
  by_cases hhalf : 2 * c₀ ≤ p - 1
  · obtain ⟨k₁, k₂, hk1, hk2, hksum, hv1, hv2, hisum, hjsum, hnd_k⟩ :=
      asymmetric_V_Vc hp op hs3 h4s hdsum hda1 hdb1 hda_le hdb_le (by omega) hhalf hrp hr5
    exact finish_two_moves k₁ ((k₁ * c₀) % p) (p - k₁ - (k₁ * c₀) % p)
      k₂ ((k₂ * c₀) % p) (p - k₂ - (k₂ * c₀) % p)
      (by omega) (by omega) hksum (by omega) (by omega)
      (hdvd_k k₁ (by omega)) (hdvd_k k₂ (by omega)) hnd_k
  · -- Swap a and b: c₀' = p - 1 - c₀ satisfies 1 ≤ c₀' ≤ (p-1)/2!
    let c₀' := p - 1 - c₀
    have hc₀'_half : 2 * c₀' ≤ p - 1 := by omega
    obtain ⟨k₁, k₂, hk1, hk2, hksum, hv1, hv2, hjsum, hisum, hnd_k⟩ :=
      asymmetric_V_Vc hp op hs3 h4s (by omega : db + da ≤ 2 * s + 1) hdb1 hda1 hdb_le hda_le (by omega) hc₀'_half hrp hr5
    -- Note: with swapped (a, b), i' = p - k - (k*c₀')%p and j' = (k*c₀')%p!
    have hdvd_swap : ∀ k, k + (k * c₀') % p ≤ p →
        (p : ℤ) ∣ (k : ℤ) * u_star + ((p - k - (k * c₀') % p : ℕ) : ℤ) * a + (((k * c₀') % p : ℕ) : ℤ) * b := by
      intro k hk_le
      let : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : (u_star : ZMod p) + (-1 - (c₀' : ZMod p)) * (a : ZMod p) + (c₀' : ZMod p) * (b : ZMod p) = 0 := by
        have hd := mixCoeff_dvd hp hnd u_star
        have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        have hc_eq : (c₀ : ZMod p) = -1 - (c₀' : ZMod p) := by
          have htot : ((c₀ + c₀' + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
            rw [show c₀ + c₀' + 1 = p by dsimp [c₀']; omega]
          rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
        push_cast at hm
        change (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + (c₀' : ZMod p) * (b : ZMod p) = 0 at hm
        rwa [hc_eq] at hm
      have hj_mod : (((k * c₀') % p : ℕ) : ZMod p) = (k : ZMod p) * (c₀' : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      have hi_mod : ((p - k - (k * c₀') % p : ℕ) : ZMod p) = -(k : ZMod p) - (((k * c₀') % p : ℕ) : ZMod p) := by
        have htot : ((k + (k * c₀') % p + (p - k - (k * c₀') % p) : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show k + (k * c₀') % p + (p - k - (k * c₀') % p) = p by omega]
        rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
      push_cast; rw [hi_mod, hj_mod]; linear_combination (k : ZMod p) * h1
    exact finish_two_moves k₁ (p - k₁ - (k₁ * c₀') % p) ((k₁ * c₀') % p)
      k₂ (p - k₂ - (k₂ * c₀') % p) ((k₂ * c₀') % p)
      (by omega) (by omega) hksum (by omega) (by omega)
      (hdvd_swap k₁ (by omega)) (hdvd_swap k₂ (by omega)) hnd_k

/- =========================================================================
   Step 3.5 Toolkit: Valid subsets, merge identities, 1/2-move helpers,
   and generalized bootstrap from a valid block Y₁.
   ========================================================================= -/

noncomputable def subSumC {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : ℕ :=
  ∑ u ∈ Y, mixCoeff p a b (v u)

noncomputable def subI {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : ℕ :=
  subSumC p a b v Y % p

noncomputable def subQ {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : ℕ :=
  subSumC p a b v Y / p

noncomputable def subJ {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : ℕ :=
  p - Y.card - subI p a b v Y

noncomputable def subMean {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : ℤ :=
  (∑ u ∈ Y, mixMean p a b (v u)) - (subQ p a b v Y : ℤ) * a -
    ((Y.card : ℤ) - 1 - (subQ p a b v Y : ℤ)) * b

def ValidSub {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) : Prop :=
  Y.Nonempty ∧ Y.card + subI p a b v Y ≤ p

lemma subSumC_eq_mul_add {n : ℕ} (p : ℕ) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) :
    subSumC p a b v Y = p * subQ p a b v Y + subI p a b v Y := by
  unfold subQ subI; exact (Nat.div_add_mod _ _).symm

lemma subI_lt {n : ℕ} {p : ℕ} (hp : p.Prime) (a b : ℤ) (v : Fin n → ℤ) (Y : Finset (Fin n)) :
    subI p a b v Y < p := Nat.mod_lt _ hp.pos

lemma validSub_sum {n : ℕ} {p : ℕ} (hp : p.Prime) {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a))
    (v : Fin n → ℤ) {Y : Finset (Fin n)} (hY : ValidSub p a b v Y) :
    (∑ u ∈ Y, v u) + (subI p a b v Y : ℤ) * a + (subJ p a b v Y : ℤ) * b =
      (p : ℤ) * subMean p a b v Y := by
  have hspec : ∀ u ∈ Y, v u = (p : ℤ) * mixMean p a b (v u) - (mixCoeff p a b (v u) : ℤ) * a -
      ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) * b := fun u _ => by
    have h := mixMean_spec hp hnd (v u); linarith
  have hsum_v : ∑ u ∈ Y, v u = (p : ℤ) * (∑ u ∈ Y, mixMean p a b (v u)) -
      (subSumC p a b v Y : ℤ) * a - ((Y.card * (p - 1) - subSumC p a b v Y : ℕ) : ℤ) * b := by
    rw [sum_congr rfl hspec, sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.sum_mul]
    have h1 : (∑ u ∈ Y, (mixCoeff p a b (v u) : ℤ)) = (subSumC p a b v Y : ℤ) := by
      unfold subSumC; push_cast; rfl
    have h2 : ∑ u ∈ Y, ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) =
        ((Y.card * (p - 1) - subSumC p a b v Y : ℕ) : ℤ) := by
      have hle_sum : subSumC p a b v Y ≤ Y.card * (p - 1) := by
        unfold subSumC
        calc ∑ u ∈ Y, mixCoeff p a b (v u)
            ≤ ∑ _u ∈ Y, (p - 1) := sum_le_sum fun u _ => by have := mixCoeff_lt hp a b (v u); omega
          _ = Y.card * (p - 1) := by rw [sum_const, smul_eq_mul]
      rw [Nat.cast_sub hle_sum, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hterm : ∀ u ∈ Y, ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) =
          (p : ℤ) - 1 - (mixCoeff p a b (v u) : ℤ) := fun u _ => by
        have := mixCoeff_lt hp a b (v u); omega
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, h1]
    rw [h1, h2]
  have hle_sum : subSumC p a b v Y ≤ Y.card * (p - 1) := by
    unfold subSumC
    calc ∑ u ∈ Y, mixCoeff p a b (v u)
        ≤ ∑ _u ∈ Y, (p - 1) := sum_le_sum fun u _ => by have := mixCoeff_lt hp a b (v u); omega
      _ = Y.card * (p - 1) := by rw [sum_const, smul_eq_mul]
  have hdiv : (subSumC p a b v Y : ℤ) = (p : ℤ) * (subQ p a b v Y : ℤ) + (subI p a b v Y : ℤ) := by
    exact_mod_cast subSumC_eq_mul_add p a b v Y
  have hJ : (subJ p a b v Y : ℤ) = (p : ℤ) - (Y.card : ℤ) - (subI p a b v Y : ℤ) := by
    unfold subJ; have := hY.2; omega
  have hcast : ((Y.card * (p - 1) - subSumC p a b v Y : ℕ) : ℤ) =
      (Y.card : ℤ) * ((p : ℤ) - 1) - (subSumC p a b v Y : ℤ) := by
    rw [Nat.cast_sub hle_sum, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hsum_v, hcast, hdiv, hJ]
  unfold subMean; ring

lemma validSub_single {n : ℕ} {p : ℕ} (hp : p.Prime) (a b : ℤ) (v : Fin n → ℤ) (x : Fin n) :
    ValidSub p a b v {x} ∧
    subI p a b v {x} = mixCoeff p a b (v x) ∧
    subJ p a b v {x} = p - 1 - mixCoeff p a b (v x) ∧
    subMean p a b v {x} = mixMean p a b (v x) := by
  have hclt := mixCoeff_lt hp a b (v x)
  have hsc : subSumC p a b v {x} = mixCoeff p a b (v x) := by simp [subSumC]
  have hi : subI p a b v {x} = mixCoeff p a b (v x) := by
    unfold subI; rw [hsc, Nat.mod_eq_of_lt hclt]
  have hq : subQ p a b v {x} = 0 := by
    unfold subQ; rw [hsc, Nat.div_eq_of_lt hclt]
  refine ⟨⟨singleton_nonempty x, by rw [card_singleton, hi]; omega⟩, hi, ?_, ?_⟩
  · unfold subJ; rw [card_singleton, hi]
  · unfold subMean; rw [sum_singleton, hq, card_singleton]; ring

lemma validSub_mod_r {p q n r : ℕ} (hp : p.Prime) (_hr : r ∈ FSet p q n)
    {a b : ℤ} (hnd : ¬((p : ℤ) ∣ b - a)) (habr : (a : ZMod r) = (b : ZMod r))
    (v : Fin n → ℤ) {Y : Finset (Fin n)} (hY : ValidSub p a b v Y) :
    (p : ZMod r) * ((subMean p a b v Y : ZMod r) - (a : ZMod r)) =
      ∑ u ∈ Y, ((v u : ZMod r) - (a : ZMod r)) := by
  have hsum := validSub_sum hp hnd v hY
  have hmod := congrArg (fun z : ℤ => (z : ZMod r)) hsum
  push_cast at hmod
  rw [← habr] at hmod
  have htot : ((Y.card + subI p a b v Y + subJ p a b v Y : ℕ) : ZMod r) = (p : ZMod r) := by
    have h := hY.2; unfold subJ; rw [show Y.card + subI p a b v Y + (p - Y.card - subI p a b v Y) = p by omega]
  push_cast at htot
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linear_combination -hmod + (a : ZMod r) * htot

lemma validSub_union_cases {n : ℕ} {p : ℕ} (hp : p.Prime) (a b : ℤ) (v : Fin n → ℤ)
    {Y₁ Y₂ : Finset (Fin n)} (hdis : Disjoint Y₁ Y₂)
    (h1 : ValidSub p a b v Y₁) (h2 : ValidSub p a b v Y₂) :
    (subI p a b v Y₁ + subI p a b v Y₂ < p ∧ subJ p a b v Y₁ + subJ p a b v Y₂ < p ∧
      ¬ ValidSub p a b v (Y₁ ∪ Y₂)) ∨
    (subI p a b v Y₁ + subI p a b v Y₂ < p ∧ p ≤ subJ p a b v Y₁ + subJ p a b v Y₂ ∧
      ValidSub p a b v (Y₁ ∪ Y₂) ∧
      subI p a b v (Y₁ ∪ Y₂) = subI p a b v Y₁ + subI p a b v Y₂ ∧
      subJ p a b v (Y₁ ∪ Y₂) = subJ p a b v Y₁ + subJ p a b v Y₂ - p ∧
      subMean p a b v (Y₁ ∪ Y₂) = subMean p a b v Y₁ + subMean p a b v Y₂ - b) ∨
    (p ≤ subI p a b v Y₁ + subI p a b v Y₂ ∧
      ValidSub p a b v (Y₁ ∪ Y₂) ∧
      subI p a b v (Y₁ ∪ Y₂) = subI p a b v Y₁ + subI p a b v Y₂ - p ∧
      subJ p a b v (Y₁ ∪ Y₂) = subJ p a b v Y₁ + subJ p a b v Y₂ ∧
      subMean p a b v (Y₁ ∪ Y₂) = subMean p a b v Y₁ + subMean p a b v Y₂ - a) := by
  have hi1 := subI_lt hp a b v Y₁
  have hi2 := subI_lt hp a b v Y₂
  have hsc_u : subSumC p a b v (Y₁ ∪ Y₂) = subSumC p a b v Y₁ + subSumC p a b v Y₂ :=
    sum_union hdis
  have hcard_u : (Y₁ ∪ Y₂).card = Y₁.card + Y₂.card := card_union_of_disjoint hdis
  have hsum_eq : subSumC p a b v (Y₁ ∪ Y₂) =
      p * (subQ p a b v Y₁ + subQ p a b v Y₂) + (subI p a b v Y₁ + subI p a b v Y₂) := by
    rw [hsc_u, subSumC_eq_mul_add p a b v Y₁, subSumC_eq_mul_add p a b v Y₂]; ring
  have hJ1 : Y₁.card + subI p a b v Y₁ + subJ p a b v Y₁ = p := by
    unfold subJ; have := h1.2; omega
  have hJ2 : Y₂.card + subI p a b v Y₂ + subJ p a b v Y₂ = p := by
    unfold subJ; have := h2.2; omega
  by_cases hsumI : subI p a b v Y₁ + subI p a b v Y₂ < p
  · have hi_u : subI p a b v (Y₁ ∪ Y₂) = subI p a b v Y₁ + subI p a b v Y₂ := by
      change subSumC p a b v (Y₁ ∪ Y₂) % p = _
      rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsumI]
    have hq_u : subQ p a b v (Y₁ ∪ Y₂) = subQ p a b v Y₁ + subQ p a b v Y₂ := by
      change subSumC p a b v (Y₁ ∪ Y₂) / p = _
      rw [hsum_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hsumI, add_zero]
    by_cases hsumJ : subJ p a b v Y₁ + subJ p a b v Y₂ < p
    · left; refine ⟨hsumI, hsumJ, fun hv => ?_⟩
      have := hv.2; rw [hcard_u, hi_u] at this; omega
    · right; left
      refine ⟨hsumI, by omega, ⟨h1.1.mono subset_union_left, by rw [hcard_u, hi_u]; omega⟩,
        hi_u, by unfold subJ; rw [hcard_u, hi_u]; omega, ?_⟩
      unfold subMean; rw [sum_union hdis, hq_u, hcard_u]; push_cast; ring
  · right; right
    have hlt_rem : subI p a b v Y₁ + subI p a b v Y₂ - p < p := by omega
    have hsum_eq2 : subSumC p a b v (Y₁ ∪ Y₂) =
        p * (subQ p a b v Y₁ + subQ p a b v Y₂ + 1) + (subI p a b v Y₁ + subI p a b v Y₂ - p) := by
      rw [hsum_eq, Nat.mul_succ]; omega
    have hi_u : subI p a b v (Y₁ ∪ Y₂) = subI p a b v Y₁ + subI p a b v Y₂ - p := by
      change subSumC p a b v (Y₁ ∪ Y₂) % p = _
      rw [hsum_eq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    have hq_u : subQ p a b v (Y₁ ∪ Y₂) = subQ p a b v Y₁ + subQ p a b v Y₂ + 1 := by
      change subSumC p a b v (Y₁ ∪ Y₂) / p = _
      rw [hsum_eq2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_rem, add_zero]
    refine ⟨by omega, ⟨h1.1.mono subset_union_left, by rw [hcard_u, hi_u]; omega⟩,
      hi_u, by unfold subJ; rw [hcard_u, hi_u]; omega, ?_⟩
    unfold subMean; rw [sum_union hdis, hq_u, hcard_u]; push_cast; ring

lemma validSub_union_of_not_valid_pair {n : ℕ} {p : ℕ} (hp : p.Prime) (a b : ℤ) (v : Fin n → ℤ)
    {B : Finset (Fin n)} {y₁ y₂ : Fin n}
    (hB : ValidSub p a b v B) (hiB : 1 ≤ subI p a b v B) (hjB : 1 ≤ subJ p a b v B)
    (hy1 : y₁ ∉ B) (hy2 : y₂ ∉ B) (h12 : y₁ ≠ y₂)
    (hpair_inv : ¬ ValidSub p a b v {y₁, y₂}) :
    ValidSub p a b v (B ∪ {y₁, y₂}) ∧
    subI p a b v (B ∪ {y₁, y₂}) = subI p a b v B - 1 ∧
    subJ p a b v (B ∪ {y₁, y₂}) = subJ p a b v B - 1 := by
  have hs1 := validSub_single hp a b v y₁
  have hs2 := validSub_single hp a b v y₂
  have hdis12 : Disjoint ({y₁} : Finset (Fin n)) {y₂} := disjoint_singleton.mpr h12
  have hun : ({y₁} : Finset (Fin n)) ∪ {y₂} = {y₁, y₂} := by ext u; simp
  have hcases := validSub_union_cases hp a b v hdis12 hs1.1 hs2.1
  rw [hun] at hcases
  rcases hcases with ⟨hi12, hj12, _⟩ | ⟨_, _, hv, _⟩ | ⟨_, hv, _⟩
  · have hc1 : mixCoeff p a b (v y₁) < p := mixCoeff_lt hp a b (v y₁)
    have hc2 : mixCoeff p a b (v y₂) < p := mixCoeff_lt hp a b (v y₂)
    rw [hs1.2.1, hs2.2.1] at hi12
    rw [hs1.2.2.1, hs2.2.2.1] at hj12
    have hsum_c : mixCoeff p a b (v y₁) + mixCoeff p a b (v y₂) = p - 1 := by omega
    have hdisB : Disjoint B {y₁, y₂} := by
      rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
      · exact hy1
      · rw [mem_singleton.mp h]; exact hy2
    have hsc : subSumC p a b v (B ∪ {y₁, y₂}) =
        p * (subQ p a b v B + 1) + (subI p a b v B - 1) := by
      rw [show subSumC p a b v (B ∪ {y₁, y₂}) = subSumC p a b v B + subSumC p a b v {y₁, y₂} from sum_union hdisB,
          subSumC_eq_mul_add p a b v B]
      have hsc12 : subSumC p a b v {y₁, y₂} = mixCoeff p a b (v y₁) + mixCoeff p a b (v y₂) := by
        unfold subSumC; rw [sum_pair h12]
      rw [hsc12, hsum_c, Nat.mul_succ]; omega
    have hiBlt := subI_lt hp a b v B
    have hi_u : subI p a b v (B ∪ {y₁, y₂}) = subI p a b v B - 1 := by
      change subSumC p a b v (B ∪ {y₁, y₂}) % p = _
      rw [hsc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcard_u : (B ∪ {y₁, y₂}).card = B.card + 2 := by
      rw [card_union_of_disjoint hdisB, card_pair h12]
    have hJB : B.card + subI p a b v B + subJ p a b v B = p := by
      unfold subJ; have := hB.2; omega
    refine ⟨⟨hB.1.mono subset_union_left, by rw [hcard_u, hi_u]; omega⟩, hi_u, ?_⟩
    unfold subJ; rw [hcard_u, hi_u]; omega
  · exact absurd hv hpair_inv
  · exact absurd hv hpair_inv

/- Win by a single valid subset Y ⊆ X with FSet-safety! -/
lemma validSub_win_1move {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    {Y : Finset (Fin n)} (hYX : ∀ u ∈ Y, v u ≠ a ∧ v u ≠ b) (hY : ValidSub p a b v Y)
    (hwin : (subI p a b v Y ≤ valCount v a - p ∧ subMean p a b v Y ≠ a) ∨
            (subJ p a b v Y ≤ valCount v b - p ∧ subMean p a b v Y ≠ b))
    (hsafe : ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) →
      (subMean p a b v Y : ZMod r) ≠ a ∨
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y ∧ (v u : ZMod r) ≠ a) :
    Descends p q n v := by
  let i := subI p a b v Y
  let j := subJ p a b v Y
  let μ := subMean p a b v Y
  have htot : Y.card + i + j = p := by unfold i j subJ; have := hY.2; omega
  obtain ⟨S, hSc, hsumS, hSX, hArem, hBrem⟩ :=
    mk_block_set (by omega : a ≠ b) hYX (show i ≤ valCount v a by omega) (show j ≤ valCount v b by omega)
  have hSp : S.card = p := by rw [hSc]; exact htot
  have hsumS' : ∑ u ∈ S, v u = (p : ℤ) * μ := by
    rw [hsumS]; exact validSub_sum hp hnd v hY
  obtain ⟨x₀, hx₀Y⟩ := hY.1
  have hx₀S : x₀ ∈ S := (hSX x₀ (hYX x₀ hx₀Y).1 (hYX x₀ hx₀Y).2).mpr hx₀Y
  have hne : ∃ u ∈ S, ∃ w ∈ S, v u ≠ v w :=
    pset_nonconst_of_mem_X h2blocks hSp hx₀S (hYX x₀ hx₀Y).1 (hYX x₀ hx₀Y).2
  have hYpos : 1 ≤ Y.card := card_pos.mpr hY.1
  have hF_ok : ∀ r ∈ FSet p q n, ∃ u w : Fin n, ((imove S v μ) u : ZMod r) ≠ (imove S v μ) w := by
    intro r hr
    obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ S).card)
    obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ S).card)
    by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
    · refine ⟨ya, yb, ?_⟩
      simp [imove, (mem_sdiff.mp hya).2, (mem_sdiff.mp hyb).2,
            (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
    · push Not at habr
      rcases hsafe r hr habr with hμr | ⟨u, hua, hub, huY, hur⟩
      · refine ⟨x₀, ya, ?_⟩
        simp only [imove, if_pos hx₀S, if_neg (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2]
        exact hμr
      · have huS : u ∉ S := fun hm => huY ((hSX u hua hub).mp hm)
        refine ⟨u, ya, ?_⟩
        simp [imove, huS, (mem_sdiff.mp hya).2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hur]
  rcases hwin with ⟨hi_le, hμa⟩ | ⟨hj_le, hμb⟩
  · exact single_pmove_inv hp hv hSp hsumS' hne (by omega : p ≤ (valSet v a \ S).card) hμa hF_ok
  · exact single_pmove_inv hp hv hSp hsumS' hne (by omega : p ≤ (valSet v b \ S).card) hμb hF_ok

/- Win by two disjoint valid subsets Y₁, Y₂ ⊆ X with FSet-safety! -/
lemma validSub_win_2move {p q n : ℕ} (hp : p.Prime) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    {Y₁ Y₂ : Finset (Fin n)} (hdis : Disjoint Y₁ Y₂)
    (hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b) (hY₂X : ∀ u ∈ Y₂, v u ≠ a ∧ v u ≠ b)
    (hY₁ : ValidSub p a b v Y₁) (hY₂ : ValidSub p a b v Y₂)
    (hμne : subMean p a b v Y₁ ≠ subMean p a b v Y₂)
    (hi_lt : subI p a b v Y₁ + subI p a b v Y₂ < valCount v a)
    (hj_lt : subJ p a b v Y₁ + subJ p a b v Y₂ < valCount v b)
    (hsafe : ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) →
      (subMean p a b v Y₁ : ZMod r) ≠ a ∨ (subMean p a b v Y₂ : ZMod r) ≠ a ∨
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y₁ ∧ u ∉ Y₂ ∧ (v u : ZMod r) ≠ a) :
    Descends p q n v := by
  let i₁ := subI p a b v Y₁; let j₁ := subJ p a b v Y₁; let μ₁ := subMean p a b v Y₁
  let i₂ := subI p a b v Y₂; let j₂ := subJ p a b v Y₂; let μ₂ := subMean p a b v Y₂
  have htot1 : Y₁.card + i₁ + j₁ = p := by unfold i₁ j₁ subJ; have := hY₁.2; omega
  have htot2 : Y₂.card + i₂ + j₂ = p := by unfold i₂ j₂ subJ; have := hY₂.2; omega
  obtain ⟨S₁, S₂, hdisS, hS₁c, hS₂c, hsum₁, hsum₂, hSX, hArem, hBrem⟩ :=
    mk_two_block_sets (by omega : a ≠ b) hdis hY₁X hY₂X (by omega : i₁ + i₂ ≤ valCount v a)
      (by omega : j₁ + j₂ ≤ valCount v b)
  have hS₁p : S₁.card = p := by rw [hS₁c]; exact htot1
  have hS₂p : S₂.card = p := by rw [hS₂c]; exact htot2
  have hsum₁' : ∑ u ∈ S₁, v u = (p : ℤ) * μ₁ := by rw [hsum₁]; exact validSub_sum hp hnd v hY₁
  have hsum₂' : ∑ u ∈ S₂, v u = (p : ℤ) * μ₂ := by rw [hsum₂]; exact validSub_sum hp hnd v hY₂
  obtain ⟨x₁, hx₁Y⟩ := hY₁.1
  obtain ⟨x₂, hx₂Y⟩ := hY₂.1
  have hx₁S₁ : x₁ ∈ S₁ := (hSX x₁ (hY₁X x₁ hx₁Y).1 (hY₁X x₁ hx₁Y).2).1.mpr hx₁Y
  have hx₂S₂ : x₂ ∈ S₂ := (hSX x₂ (hY₂X x₂ hx₂Y).1 (hY₂X x₂ hx₂Y).2).2.mpr hx₂Y
  have hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w :=
    pset_nonconst_of_mem_X h2blocks hS₁p hx₁S₁ (hY₁X x₁ hx₁Y).1 (hY₁X x₁ hx₁Y).2
  apply two_pmove_inv hp hv hdisS hS₁p hS₂p hsum₁' hsum₂' hne₁ hμne
  intro r hr
  obtain ⟨ya, hya⟩ := card_pos.mp (by omega : 0 < (valSet v a \ (S₁ ∪ S₂)).card)
  obtain ⟨yb, hyb⟩ := card_pos.mp (by omega : 0 < (valSet v b \ (S₁ ∪ S₂)).card)
  have hya1 : ya ∉ S₁ := fun h => (mem_sdiff.mp hya).2 (mem_union_left _ h)
  have hya2 : ya ∉ S₂ := fun h => (mem_sdiff.mp hya).2 (mem_union_right _ h)
  have hyb1 : yb ∉ S₁ := fun h => (mem_sdiff.mp hyb).2 (mem_union_left _ h)
  have hyb2 : yb ∉ S₂ := fun h => (mem_sdiff.mp hyb).2 (mem_union_right _ h)
  by_cases habr : (a : ZMod r) ≠ (b : ZMod r)
  · refine ⟨ya, yb, ?_⟩
    simp [imove, hya1, hya2, hyb1, hyb2,
          (mem_filter.mp (mem_sdiff.mp hya).1).2, (mem_filter.mp (mem_sdiff.mp hyb).1).2, habr]
  · push Not at habr
    rcases hsafe r hr habr with hμ1r | hμ2r | ⟨u, hua, hub, hu1, hu2, hur⟩
    · refine ⟨x₁, ya, ?_⟩
      simp only [imove, if_neg (disjoint_left.mp hdisS hx₁S₁), if_pos hx₁S₁, if_neg hya2, if_neg hya1,
                 (mem_filter.mp (mem_sdiff.mp hya).1).2]
      exact hμ1r
    · refine ⟨x₂, ya, ?_⟩
      simp only [imove, if_pos hx₂S₂, if_neg hya2, if_neg hya1, (mem_filter.mp (mem_sdiff.mp hya).1).2]
      exact hμ2r
    · have huS1 : u ∉ S₁ := fun hm => hu1 ((hSX u hua hub).1.mp hm)
      have huS2 : u ∉ S₂ := fun hm => hu2 ((hSX u hua hub).2.mp hm)
      refine ⟨u, ya, ?_⟩
      simp [imove, huS1, huS2, hya1, hya2, (mem_filter.mp (mem_sdiff.mp hya).1).2, hur]

/- Standalone finish helper for bootstrap_from_valid (same as small_X_finish_two_moves with U_res safety). -/
lemma bootstrap_finish_two_moves {p q n r : ℕ} (hp : p.Prime) (hrp : r.Prime)
    {v w₂ : Fin n → ℤ} (_hv : Inv p q n v)
    (hpath : Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) (fun i => (w₂ i : ℚ)))
    (hsum2 : ∑ i, w₂ i = 0) (hen2 : energy w₂ < energy v)
    {a b u_star : ℤ} (habr : (a : ZMod r) = (b : ZMod r)) (hnr : (u_star : ZMod r) ≠ a)
    {M₂ A_rem2 B_rem2 : Finset (Fin n)}
    (hM2c : M₂.card = p) (hM2u : ∀ i ∈ M₂, w₂ i = u_star)
    (hdisM2A2 : Disjoint M₂ A_rem2) (hdisM2B2 : Disjoint M₂ B_rem2) (hdisA2B2 : Disjoint A_rem2 B_rem2)
    (hA2a : ∀ i ∈ A_rem2, w₂ i = a) (hB2b : ∀ i ∈ B_rem2, w₂ i = b)
    (hF_safe : ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
      ∃ u : Fin n, (v u : ZMod r') ≠ a ∧ w₂ u = v u ∧ u ∉ M₂ ∧ u ∉ A_rem2 ∧ u ∉ B_rem2)
    (k₁ i₁ j₁ k₂ i₂ j₂ : ℕ)
    (htot1 : k₁ + i₁ + j₁ = p) (htot2 : k₂ + i₂ + j₂ = p)
    (hktot : k₁ + k₂ ≤ p) (hitot : i₁ + i₂ + 1 ≤ A_rem2.card) (hjtot : j₁ + j₂ + 1 ≤ B_rem2.card)
    (hdvd1 : (p : ℤ) ∣ (k₁ : ℤ) * u_star + (i₁ : ℤ) * a + (j₁ : ℤ) * b)
    (hdvd2 : (p : ℤ) ∣ (k₂ : ℤ) * u_star + (i₂ : ℤ) * a + (j₂ : ℤ) * b)
    (hnd_k : ¬((r : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ))) :
    Descends p q n v := by
  right
  obtain ⟨μ₁, hμ₁⟩ := hdvd1
  obtain ⟨μ₂, hμ₂⟩ := hdvd2
  obtain ⟨M₂₁, hM₂₁sub, hM₂₁c⟩ := exists_subset_card_eq (show k₁ ≤ M₂.card by omega)
  obtain ⟨M₂₂, hM₂₂sub, hM₂₂c⟩ := exists_subset_card_eq (show k₂ ≤ (M₂ \ M₂₁).card by
    rw [card_sdiff_of_subset hM₂₁sub, hM₂₁c]; omega)
  obtain ⟨A₂₁, hA₂₁sub, hA₂₁c⟩ := exists_subset_card_eq (show i₁ ≤ A_rem2.card by omega)
  obtain ⟨A₂₂, hA₂₂sub, hA₂₂c⟩ := exists_subset_card_eq (show i₂ ≤ (A_rem2 \ A₂₁).card by
    rw [card_sdiff_of_subset hA₂₁sub, hA₂₁c]; omega)
  obtain ⟨B₂₁, hB₂₁sub, hB₂₁c⟩ := exists_subset_card_eq (show j₁ ≤ B_rem2.card by omega)
  obtain ⟨B₂₂, hB₂₂sub, hB₂₂c⟩ := exists_subset_card_eq (show j₂ ≤ (B_rem2 \ B₂₁).card by
    rw [card_sdiff_of_subset hB₂₁sub, hB₂₁c]; omega)
  have hM₂₂sub' : M₂₂ ⊆ M₂ := hM₂₂sub.trans sdiff_subset
  have hA₂₂sub' : A₂₂ ⊆ A_rem2 := hA₂₂sub.trans sdiff_subset
  have hB₂₂sub' : B₂₂ ⊆ B_rem2 := hB₂₂sub.trans sdiff_subset
  have hdisM12 : Disjoint M₂₁ M₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hM₂₂sub h2)).2 h1
  have hdisA12 : Disjoint A₂₁ A₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hA₂₂sub h2)).2 h1
  have hdisB12 : Disjoint B₂₁ B₂₂ := by rw [disjoint_left]; intro u h1 h2; exact (mem_sdiff.mp (hB₂₂sub h2)).2 h1
  let S₂ := M₂₁ ∪ (A₂₁ ∪ B₂₁)
  let S₃ := M₂₂ ∪ (A₂₂ ∪ B₂₂)
  have hdisAB1 : Disjoint A₂₁ B₂₁ := hdisA2B2.mono hA₂₁sub hB₂₁sub
  have hdisAB2 : Disjoint A₂₂ B₂₂ := hdisA2B2.mono hA₂₂sub' hB₂₂sub'
  have hdisMAB1 : Disjoint M₂₁ (A₂₁ ∪ B₂₁) :=
    disjoint_union_right.mpr ⟨hdisM2A2.mono hM₂₁sub hA₂₁sub, hdisM2B2.mono hM₂₁sub hB₂₁sub⟩
  have hdisMAB2 : Disjoint M₂₂ (A₂₂ ∪ B₂₂) :=
    disjoint_union_right.mpr ⟨hdisM2A2.mono hM₂₂sub' hA₂₂sub', hdisM2B2.mono hM₂₂sub' hB₂₂sub'⟩
  have hdisS23 : Disjoint S₂ S₃ := by
    rw [disjoint_left]; intro u hu1 hu2
    rcases mem_union.mp hu1 with hM1 | hAB1
    · rcases mem_union.mp hu2 with hM2 | hAB2
      · exact disjoint_left.mp hdisM12 hM1 hM2
      · rcases mem_union.mp hAB2 with hA2 | hB2
        · exact disjoint_left.mp hdisM2A2 (hM₂₁sub hM1) (hA₂₂sub' hA2)
        · exact disjoint_left.mp hdisM2B2 (hM₂₁sub hM1) (hB₂₂sub' hB2)
    · rcases mem_union.mp hAB1 with hA1 | hB1
      · rcases mem_union.mp hu2 with hM2 | hAB2
        · exact disjoint_left.mp hdisM2A2 (hM₂₂sub' hM2) (hA₂₁sub hA1)
        · rcases mem_union.mp hAB2 with hA2 | hB2
          · exact disjoint_left.mp hdisA12 hA1 hA2
          · exact disjoint_left.mp hdisA2B2 (hA₂₁sub hA1) (hB₂₂sub' hB2)
      · rcases mem_union.mp hu2 with hM2 | hAB2
        · exact disjoint_left.mp hdisM2B2 (hM₂₂sub' hM2) (hB₂₁sub hB1)
        · rcases mem_union.mp hAB2 with hA2 | hB2
          · exact disjoint_left.mp hdisA2B2 (hA₂₂sub' hA2) (hB₂₁sub hB1)
          · exact disjoint_left.mp hdisB12 hB1 hB2
  have hS₂c : S₂.card = p := by
    rw [card_union_of_disjoint hdisMAB1, card_union_of_disjoint hdisAB1, hM₂₁c, hA₂₁c, hB₂₁c]; omega
  have hS₃c : S₃.card = p := by
    rw [card_union_of_disjoint hdisMAB2, card_union_of_disjoint hdisAB2, hM₂₂c, hA₂₂c, hB₂₂c]; omega
  have hsumS₂ : ∑ u ∈ S₂, w₂ u = (S₂.card : ℤ) * μ₁ := by
    rw [hS₂c, sum_union hdisMAB1, sum_union hdisAB1,
        sum_eq_card_nsmul (b := u_star) (fun u hu => hM2u u (hM₂₁sub hu)),
        sum_eq_card_nsmul (b := a) (fun u hu => hA2a u (hA₂₁sub hu)),
        sum_eq_card_nsmul (b := b) (fun u hu => hB2b u (hB₂₁sub hu)),
        hM₂₁c, hA₂₁c, hB₂₁c, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  let w₃ := imove S₂ w₂ μ₁
  have hsumS₃ : ∑ u ∈ S₃, w₃ u = (S₃.card : ℤ) * μ₂ := by
    have heq : ∑ u ∈ S₃, w₃ u = ∑ u ∈ S₃, w₂ u :=
      sum_congr rfl fun u hu => by simp [w₃, imove, disjoint_left.mp hdisS23.symm hu]
    rw [heq, hS₃c, sum_union hdisMAB2, sum_union hdisAB2,
        sum_eq_card_nsmul (b := u_star) (fun u hu => hM2u u (hM₂₂sub' hu)),
        sum_eq_card_nsmul (b := a) (fun u hu => hA2a u (hA₂₂sub' hu)),
        sum_eq_card_nsmul (b := b) (fun u hu => hB2b u (hB₂₂sub' hu)),
        hM₂₂c, hA₂₂c, hB₂₂c, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  let w₄ := imove S₃ w₃ μ₂
  have hstep2 : Step p q (fun i => (w₂ i : ℚ)) (fun i => (w₃ i : ℚ)) :=
    imove_step (Or.inl hS₂c) (by rw [hS₂c]; exact hp.pos) hsumS₂
  have hstep3 : Step p q (fun i => (w₃ i : ℚ)) (fun i => (w₄ i : ℚ)) :=
    imove_step (Or.inl hS₃c) (by rw [hS₃c]; exact hp.pos) hsumS₃
  have hμne : μ₁ ≠ μ₂ := by
    intro heq
    let : Fact r.Prime := ⟨hrp⟩
    have hdiff_z : (p : ℤ) * (μ₁ - μ₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * (u_star - a) + ((j₁ : ℤ) - (j₂ : ℤ)) * (b - a) := by
      have h1 : (p : ℤ) = (k₁ : ℤ) + (i₁ : ℤ) + (j₁ : ℤ) := by omega
      have h2 : (p : ℤ) = (k₂ : ℤ) + (i₂ : ℤ) + (j₂ : ℤ) := by omega
      linear_combination -hμ₁ + hμ₂ - a * h1 + a * h2
    rw [heq, sub_self, mul_zero] at hdiff_z
    have hmod := congrArg (fun z : ℤ => (z : ZMod r)) hdiff_z
    push_cast at hmod
    rw [← habr, sub_self, mul_zero, add_zero] at hmod
    have hu_ne0 : ((u_star : ZMod r) - (a : ZMod r)) ≠ 0 := sub_ne_zero.mpr hnr
    have hk_zero : ((k₁ : ZMod r) - (k₂ : ZMod r)) = 0 :=
      (mul_eq_zero.mp hmod.symm).resolve_right hu_ne0
    apply hnd_k
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hk_zero)
  have hA_surv : 0 < (A_rem2 \ (A₂₁ ∪ A₂₂)).card := by
    rw [card_sdiff_of_subset (union_subset hA₂₁sub hA₂₂sub'), card_union_of_disjoint hdisA12, hA₂₁c, hA₂₂c]; omega
  have hB_surv : 0 < (B_rem2 \ (B₂₁ ∪ B₂₂)).card := by
    rw [card_sdiff_of_subset (union_subset hB₂₁sub hB₂₂sub'), card_union_of_disjoint hdisB12, hB₂₁c, hB₂₂c]; omega
  obtain ⟨ya, hya⟩ := card_pos.mp hA_surv
  obtain ⟨yb, hyb⟩ := card_pos.mp hB_surv
  have hya_out : ya ∉ S₂ ∧ ya ∉ S₃ := by
    obtain ⟨hyaA, hyan⟩ := mem_sdiff.mp hya
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2A2 (hM₂₁sub hM) hyaA
      · rcases mem_union.mp hAB with hA | hB
        · exact hyan (mem_union_left _ hA)
        · exact disjoint_left.mp hdisA2B2 hyaA (hB₂₁sub hB)
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2A2 (hM₂₂sub' hM) hyaA
      · rcases mem_union.mp hAB with hA | hB
        · exact hyan (mem_union_right _ hA)
        · exact disjoint_left.mp hdisA2B2 hyaA (hB₂₂sub' hB)
  have hyb_out : yb ∉ S₂ ∧ yb ∉ S₃ := by
    obtain ⟨hybB, hybn⟩ := mem_sdiff.mp hyb
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2B2 (hM₂₁sub hM) hybB
      · rcases mem_union.mp hAB with hA | hB
        · exact disjoint_left.mp hdisA2B2 (hA₂₁sub hA) hybB
        · exact hybn (mem_union_left _ hB)
    · rcases mem_union.mp hm with hM | hAB
      · exact disjoint_left.mp hdisM2B2 (hM₂₂sub' hM) hybB
      · rcases mem_union.mp hAB with hA | hB
        · exact disjoint_left.mp hdisA2B2 (hA₂₂sub' hA) hybB
        · exact hybn (mem_union_right _ hB)
  refine ⟨w₄, (hpath.tail hstep2).tail hstep3,
    ⟨by rw [imove_sum hsumS₃, imove_sum hsumS₂, hsum2], ?_, μ₁, μ₂, hμne, ?_, ?_⟩,
    lt_of_le_of_lt (le_trans (imove_energy_le hsumS₃) (imove_energy_le hsumS₂)) hen2⟩
  · intro r' hr'
    by_cases habr' : (a : ZMod r') ≠ (b : ZMod r')
    · refine ⟨ya, yb, ?_⟩
      simp [w₄, w₃, imove, hya_out.1, hya_out.2, hyb_out.1, hyb_out.2,
            hA2a ya (mem_sdiff.mp hya).1, hB2b yb (mem_sdiff.mp hyb).1, habr']
    · push Not at habr'
      obtain ⟨u, hune, hw2u, huM2, huA2, huB2⟩ := hF_safe r' hr' habr'
      have huS2 : u ∉ S₂ := fun hm => by
        rcases mem_union.mp hm with hM | hAB
        · exact huM2 (hM₂₁sub hM)
        · rcases mem_union.mp hAB with hA | hB
          · exact huA2 (hA₂₁sub hA)
          · exact huB2 (hB₂₁sub hB)
      have huS3 : u ∉ S₃ := fun hm => by
        rcases mem_union.mp hm with hM | hAB
        · exact huM2 (hM₂₂sub' hM)
        · rcases mem_union.mp hAB with hA | hB
          · exact huA2 (hA₂₂sub' hA)
          · exact huB2 (hB₂₂sub' hB)
      refine ⟨u, ya, ?_⟩
      simp [w₄, w₃, imove, huS2, huS3, hya_out.1, hya_out.2, hw2u, hA2a ya (mem_sdiff.mp hya).1, hune]
  · apply le_trans (by omega : p ≤ S₂.card)
    apply card_le_card; intro u hu
    exact mem_filter.mpr ⟨mem_univ _, by simp [w₄, w₃, imove, disjoint_left.mp hdisS23 hu, hu]⟩
  · exact le_trans (by omega : p ≤ S₃.card) valCount_imove_ge_self

/- Generalized Bootstrap from ANY valid block Y₁ ⊆ X with (μ(Y₁) : ZMod r) ≠ a (r ≥ 5)
   and 4 * (s - |Y₁| + 1) + 5 ≤ p! -/
lemma bootstrap_from_valid {p q n r : ℕ} (hp : p.Prime) (op : Odd p) (hp5 : 5 ≤ p)
    {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hrF : r ∈ FSet p q n) (hr5 : 5 ≤ r) (habr : (a : ZMod r) = (b : ZMod r))
    {Y₁ : Finset (Fin n)} (hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b) (hY₁ : ValidSub p a b v Y₁)
    (hμ₁r : (subMean p a b v Y₁ : ZMod r) ≠ a)
    (hi₁_ge : valCount v a - p + 1 ≤ subI p a b v Y₁)
    (hj₁_ge : valCount v b - p + 1 ≤ subJ p a b v Y₁)
    (hU_safe : ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y₁ ∧ (v u : ZMod r') ≠ a)
    (h4s' : 4 * (p - (valCount v a - p) - (valCount v b - p) - Y₁.card + 1) + 5 ≤ p) :
    Descends p q n v := by
  obtain ⟨hrp, _, hrnep, _⟩ := mem_FSet_props hrF
  set ea := valCount v a - p
  set eb := valCount v b - p
  let i₁ := subI p a b v Y₁
  let j₁ := subJ p a b v Y₁
  let u₀ := subMean p a b v Y₁
  have htot1 : Y₁.card + i₁ + j₁ = p := by unfold i₁ j₁ subJ; have := hY₁.2; omega
  have hY₁_pos : 1 ≤ Y₁.card := card_pos.mpr hY₁.1
  let s' := p - ea - eb - Y₁.card + 1
  have hs'3 : 3 ≤ s' := by dsimp [s']; omega
  have h4s : 4 * s' + 5 ≤ p := h4s'
  obtain ⟨S₁, hS₁c, hsumS₁, hS₁X, hArem1, hBrem1⟩ :=
    mk_block_set (by omega : a ≠ b) hY₁X (show i₁ ≤ valCount v a by omega) (show j₁ ≤ valCount v b by omega)
  have hS₁p : S₁.card = p := by rw [hS₁c]; exact htot1
  have hsumS₁' : ∑ u ∈ S₁, v u = (S₁.card : ℤ) * u₀ := by
    rw [hS₁p, hsumS₁]; exact validSub_sum hp hnd v hY₁
  obtain ⟨x₁, hx₁Y⟩ := hY₁.1
  have hx₁S₁ : x₁ ∈ S₁ := (hS₁X x₁ (hY₁X x₁ hx₁Y).1 (hY₁X x₁ hx₁Y).2).mpr hx₁Y
  have hne₁ : ∃ u ∈ S₁, ∃ w ∈ S₁, v u ≠ v w :=
    pset_nonconst_of_mem_X h2blocks hS₁p hx₁S₁ (hY₁X x₁ hx₁Y).1 (hY₁X x₁ hx₁Y).2
  let w₁ := imove S₁ v u₀
  have hstep1 : Step p q (fun i => (v i : ℚ)) (fun i => (w₁ i : ℚ)) :=
    imove_step (Or.inl hS₁p) (by rw [hS₁p]; exact hp.pos) hsumS₁'
  have hen1 : energy w₁ < energy v := imove_energy_lt_of_ne hsumS₁' hne₁
  let A_rem1 := valSet v a \ S₁
  let B_rem1 := valSet v b \ S₁
  have hma1 : p - s' + 2 ≤ A_rem1.card := by dsimp [A_rem1, s']; omega
  have hmb1 : p - s' + 2 ≤ B_rem1.card := by dsimp [B_rem1, s']; omega
  have hdisA1B1 : Disjoint A_rem1 B_rem1 := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.mp (mem_sdiff.mp h1).1).2.symm.trans (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
  have hdisS1A1 : Disjoint S₁ A_rem1 := disjoint_sdiff_self_right.mono_left (subset_refl _)
  have hdisS1B1 : Disjoint S₁ B_rem1 := disjoint_sdiff_self_right.mono_left (subset_refl _)
  have hX_out : ∀ i : Fin n, v i ≠ a → v i ≠ b → i ∉ Y₁ → i ∉ S₁ ∧ i ∉ A_rem1 ∧ i ∉ B_rem1 := by
    intro i hia hib hiY
    refine ⟨fun hm => hiY ((hS₁X i hia hib).mp hm),
      fun hm => hia (mem_filter.mp (mem_sdiff.mp hm).1).2,
      fun hm => hib (mem_filter.mp (mem_sdiff.mp hm).1).2⟩
  have hphase2 : ∃ (w₂ : Fin n → ℤ) (M₂ A_rem2 B_rem2 : Finset (Fin n)) (u_star : ℤ) (da db : ℕ),
      Relation.ReflTransGen (Step p q) (fun i => (w₁ i : ℚ)) (fun i => (w₂ i : ℚ)) ∧
      ∑ i, w₂ i = 0 ∧ energy w₂ ≤ energy w₁ ∧
      M₂.card = p ∧ (∀ i ∈ M₂, w₂ i = u_star) ∧
      Disjoint M₂ A_rem2 ∧ Disjoint M₂ B_rem2 ∧ Disjoint A_rem2 B_rem2 ∧
      (∀ i ∈ A_rem2, w₂ i = a) ∧ (∀ i ∈ B_rem2, w₂ i = b) ∧
      (∀ i, v i ≠ a → v i ≠ b → i ∉ Y₁ → w₂ i = v i ∧ i ∉ M₂ ∧ i ∉ A_rem2 ∧ i ∉ B_rem2) ∧
      p - da + 1 ≤ A_rem2.card ∧ p - db + 1 ≤ B_rem2.card ∧
      da + db ≤ 2 * s' + 1 ∧ 1 ≤ da ∧ 1 ≤ db ∧ da ≤ s' + 2 ∧ db ≤ s' + 2 ∧
      ¬((p : ℤ) ∣ u_star - a) ∧ ¬((p : ℤ) ∣ u_star - b) ∧ (u_star : ZMod r) ≠ a := by
    by_cases hpa : (p : ℤ) ∣ u₀ - a
    · have hu₀_nea : u₀ ≠ a := fun h => hμ₁r (by dsimp [u₀] at h; rw [h])
      let k := (u₀ - a).natAbs.factorization p
      have hk1 : 1 ≤ k :=
        Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_nea)) (Int.natCast_dvd.mp hpa)
      have hpk : (p : ℤ) ^ k ∣ u₀ - a :=
        Int.natCast_dvd.mpr (by simpa [k] using Nat.ordProj_dvd (u₀ - a).natAbs p)
      have hnpk1 : ¬((p : ℤ) ^ (k + 1) ∣ u₀ - a) := by
        intro hd
        have hd_nat : p ^ (k + 1) ∣ (u₀ - a).natAbs := by
          simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
        have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
          (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_nea))).mpr hd_nat p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hfac
        change k + 1 ≤ k at hfac; omega
      obtain ⟨z₀, hz₀⟩ := card_pos.mp (by omega : 0 < A_rem1.card)
      let A_rem0 := A_rem1.erase z₀
      have hA0c : 2 ≤ A_rem0.card := by rw [card_erase_of_mem hz₀]; omega
      obtain ⟨w', M', A_rem', u', hpath, hsum', hen', hM'c, hM'u, hA'sub, hA'c, hA'a, hdisM'A', hout, hna, hnb, hnr⟩ :=
        ping_pong_loop hp hp5 hrp hr5 hrnep hnd k hk1 w₁ S₁ A_rem0 z₀ u₀ a
          hS₁p (fun hm => disjoint_left.mp hdisS1A1 hm hz₀)
          (hdisS1A1.mono_right (erase_subset _ _)) (notMem_erase z₀ A_rem1) hA0c
          (fun i hi => by simp [w₁, imove, hi])
          (by simp [w₁, imove, (mem_sdiff.mp hz₀).2, (mem_filter.mp (mem_sdiff.mp hz₀).1).2])
          (fun i hi => by
            have hi1 := (mem_erase.mp hi).2
            simp [w₁, imove, (mem_sdiff.mp hi1).2, (mem_filter.mp (mem_sdiff.mp hi1).1).2])
          hpk hnpk1 (by rw [sub_self]; exact dvd_zero _) (Or.inl hμ₁r)
      have hB_out : ∀ i ∈ B_rem1, w' i = b ∧ i ∉ M' := by
        intro i hiB
        have hiS1 : i ∉ S₁ := disjoint_left.mp hdisS1B1.symm hiB
        have hiz0 : i ≠ z₀ := fun h => disjoint_left.mp hdisA1B1 (h ▸ hz₀) hiB
        have hiA0 : i ∉ A_rem0 := fun h => disjoint_left.mp hdisA1B1 (erase_subset _ _ h) hiB
        have ho := hout i hiS1 hiz0 hiA0
        exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1, (mem_filter.mp (mem_sdiff.mp hiB).1).2], ho.2⟩
      refine ⟨w', M', A_rem', B_rem1, u', s' + 2, s' - 1, hpath,
        by rw [hsum', imove_sum hsumS₁', hv.1], hen', hM'c, hM'u,
        hdisM'A', disjoint_right.mpr fun i hi => (hB_out i hi).2,
        hdisA1B1.mono_left (hA'sub.trans (erase_subset _ _)),
        hA'a, fun i hi => (hB_out i hi).1, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega, hna, hnb, hnr⟩
      · intro i hia hib hiY
        obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hia hib hiY
        have hiz0 : i ≠ z₀ := fun h => hiA1 (h ▸ hz₀)
        have hiA0 : i ∉ A_rem0 := fun h => hiA1 (erase_subset _ _ h)
        have ho := hout i hiS1 hiz0 hiA0
        exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1], ho.2, fun h => hiA0 (hA'sub h), hiB1⟩
      · rw [card_erase_of_mem hz₀] at hA'c; omega
      · omega
    · by_cases hpb : (p : ℤ) ∣ u₀ - b
      · have hnd_ba : ¬((p : ℤ) ∣ a - b) := fun h => hnd (by have := dvd_neg.mpr h; simpa using this)
        have hu₀_neb_mod : (u₀ : ZMod r) ≠ b := by rw [← habr]; exact hμ₁r
        have hu₀_neb : u₀ ≠ b := fun h => hu₀_neb_mod (by rw [h])
        let k := (u₀ - b).natAbs.factorization p
        have hk1 : 1 ≤ k :=
          Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_neb)) (Int.natCast_dvd.mp hpb)
        have hpk : (p : ℤ) ^ k ∣ u₀ - b :=
          Int.natCast_dvd.mpr (by simpa [k] using Nat.ordProj_dvd (u₀ - b).natAbs p)
        have hnpk1 : ¬((p : ℤ) ^ (k + 1) ∣ u₀ - b) := by
          intro hd
          have hd_nat : p ^ (k + 1) ∣ (u₀ - b).natAbs := by
            simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
          have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
            (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hu₀_neb))).mpr hd_nat p
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hfac
          change k + 1 ≤ k at hfac; omega
        obtain ⟨z₀, hz₀⟩ := card_pos.mp (by omega : 0 < B_rem1.card)
        let B_rem0 := B_rem1.erase z₀
        have hB0c : 2 ≤ B_rem0.card := by rw [card_erase_of_mem hz₀]; omega
        obtain ⟨w', M', B_rem', u', hpath, hsum', hen', hM'c, hM'u, hB'sub, hB'c, hB'b, hdisM'B', hout, hnb, hna, hnr⟩ :=
          ping_pong_loop hp hp5 hrp hr5 hrnep hnd_ba k hk1 w₁ S₁ B_rem0 z₀ u₀ b
            hS₁p (fun hm => disjoint_left.mp hdisS1B1 hm hz₀)
            (hdisS1B1.mono_right (erase_subset _ _)) (notMem_erase z₀ B_rem1) hB0c
            (fun i hi => by simp [w₁, imove, hi])
            (by simp [w₁, imove, (mem_sdiff.mp hz₀).2, (mem_filter.mp (mem_sdiff.mp hz₀).1).2])
            (fun i hi => by
              have hi1 := (mem_erase.mp hi).2
              simp [w₁, imove, (mem_sdiff.mp hi1).2, (mem_filter.mp (mem_sdiff.mp hi1).1).2])
            hpk hnpk1 (by rw [sub_self]; exact dvd_zero _) (Or.inl hu₀_neb_mod)
        have hA_out : ∀ i ∈ A_rem1, w' i = a ∧ i ∉ M' := by
          intro i hiA
          have hiS1 : i ∉ S₁ := disjoint_left.mp hdisS1A1.symm hiA
          have hiz0 : i ≠ z₀ := fun h => disjoint_left.mp hdisA1B1 hiA (h ▸ hz₀)
          have hiB0 : i ∉ B_rem0 := fun h => disjoint_left.mp hdisA1B1 hiA (erase_subset _ _ h)
          have ho := hout i hiS1 hiz0 hiB0
          exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1, (mem_filter.mp (mem_sdiff.mp hiA).1).2], ho.2⟩
        refine ⟨w', M', A_rem1, B_rem', u', s' - 1, s' + 2, hpath,
          by rw [hsum', imove_sum hsumS₁', hv.1], hen', hM'c, hM'u,
          disjoint_right.mpr fun i hi => (hA_out i hi).2, hdisM'B',
          hdisA1B1.mono_right (hB'sub.trans (erase_subset _ _)),
          fun i hi => (hA_out i hi).1, hB'b, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega,
          hna, hnb, by rw [habr]; exact hnr⟩
        · intro i hia hib hiY
          obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hia hib hiY
          have hiz0 : i ≠ z₀ := fun h => hiB1 (h ▸ hz₀)
          have hiB0 : i ∉ B_rem0 := fun h => hiB1 (erase_subset _ _ h)
          have ho := hout i hiS1 hiz0 hiB0
          exact ⟨by rw [ho.1]; simp [w₁, imove, hiS1], ho.2, hiA1, fun h => hiB0 (hB'sub h)⟩
        · omega
        · rw [card_erase_of_mem hz₀] at hB'c; omega
      · refine ⟨w₁, S₁, A_rem1, B_rem1, u₀, s' - 1, s' - 1, Relation.ReflTransGen.refl,
          by rw [imove_sum hsumS₁', hv.1], le_refl _, hS₁p, fun i hi => by simp [w₁, imove, hi],
          hdisS1A1, hdisS1B1, hdisA1B1,
          fun i hi => by simp [w₁, imove, (mem_sdiff.mp hi).2, (mem_filter.mp (mem_sdiff.mp hi).1).2],
          fun i hi => by simp [w₁, imove, (mem_sdiff.mp hi).2, (mem_filter.mp (mem_sdiff.mp hi).1).2],
          fun i hia hib hiY => by
            obtain ⟨hiS1, hiA1, hiB1⟩ := hX_out i hia hib hiY
            exact ⟨by simp [w₁, imove, hiS1], hiS1, hiA1, hiB1⟩,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpa, hpb, hμ₁r⟩
  obtain ⟨w₂, M₂, A_rem2, B_rem2, u_star, da, db, hpath2, hsum2, hen2, hM2c, hM2u,
    hdisM2A2, hdisM2B2, hdisA2B2, hA2a, hB2b, hX2, hma2, hmb2,
    hdsum, hda1, hdb1, hda_le, hdb_le, hna, hnb, hnr⟩ := hphase2
  let c₀ := mixCoeff p a b u_star
  have hc₀_lt : c₀ < p := mixCoeff_lt hp a b u_star
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0; have hd := mixCoeff_dvd hp hnd u_star; dsimp [c₀] at h0; rw [h0] at hd
    have heq : u_star + ((0 : ℕ) : ℤ) * a + ((p - 1 - 0 : ℕ) : ℤ) * b = (p : ℤ) * b + (u_star - b) := by
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq] at hd; exact hnb (by have := dvd_sub hd (dvd_mul_right (p : ℤ) b); simpa using this)
  have hc₀_nep1 : c₀ ≠ p - 1 := by
    intro hp1; have hd := mixCoeff_dvd hp hnd u_star; dsimp [c₀] at hp1; rw [hp1] at hd
    have heq : u_star + ((p - 1 : ℕ) : ℤ) * a + ((p - 1 - (p - 1) : ℕ) : ℤ) * b = (p : ℤ) * a + (u_star - a) := by
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    rw [heq] at hd; exact hna (by have := dvd_sub hd (dvd_mul_right (p : ℤ) a); simpa using this)
  have hF_safe2 : ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
      ∃ u : Fin n, (v u : ZMod r') ≠ a ∧ w₂ u = v u ∧ u ∉ M₂ ∧ u ∉ A_rem2 ∧ u ∉ B_rem2 := by
    intro r' hr' habr'
    obtain ⟨u, hua, hub, huY, hur'⟩ := hU_safe r' hr' habr'
    obtain ⟨hw2u, huM, huA, huB⟩ := hX2 u hua hub huY
    exact ⟨u, hur', hw2u, huM, huA, huB⟩
  have finish_two_moves := bootstrap_finish_two_moves hp hrp hv (Relation.ReflTransGen.head hstep1 hpath2)
    hsum2 (lt_of_le_of_lt hen2 hen1) habr hnr hM2c hM2u hdisM2A2 hdisM2B2 hdisA2B2 hA2a hB2b hF_safe2
  have hdvd_k : ∀ k, k + (k * c₀) % p ≤ p →
      (p : ℤ) ∣ (k : ℤ) * u_star + (((k * c₀) % p : ℕ) : ℤ) * a + ((p - k - (k * c₀) % p : ℕ) : ℤ) * b := by
    intro k hk_le
    let : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + (-1 - (c₀ : ZMod p)) * (b : ZMod p) = 0 := by
      have hd := mixCoeff_dvd hp hnd u_star
      have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      have hj : ((p - 1 - c₀ : ℕ) : ZMod p) = -1 - (c₀ : ZMod p) := by
        have htot : ((c₀ + (p - 1 - c₀) + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show c₀ + (p - 1 - c₀) + 1 = p by omega]
        rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
      push_cast at hm; change (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + ((p - 1 - c₀ : ℕ) : ZMod p) * (b : ZMod p) = 0 at hm
      rwa [hj] at hm
    have hi_mod : (((k * c₀) % p : ℕ) : ZMod p) = (k : ZMod p) * (c₀ : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
    have hj_mod : ((p - k - (k * c₀) % p : ℕ) : ZMod p) = -(k : ZMod p) - (((k * c₀) % p : ℕ) : ZMod p) := by
      have htot : ((k + (k * c₀) % p + (p - k - (k * c₀) % p) : ℕ) : ZMod p) = (p : ZMod p) := by
        rw [show k + (k * c₀) % p + (p - k - (k * c₀) % p) = p by omega]
      rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
    push_cast; rw [hj_mod, hi_mod]; linear_combination (k : ZMod p) * h1
  by_cases hhalf : 2 * c₀ ≤ p - 1
  · obtain ⟨k₁, k₂, hk1, hk2, hksum, hv1, hv2, hisum, hjsum, hnd_k⟩ :=
      asymmetric_V_Vc hp op hs'3 h4s hdsum hda1 hdb1 hda_le hdb_le (by omega) hhalf hrp hr5
    exact finish_two_moves k₁ ((k₁ * c₀) % p) (p - k₁ - (k₁ * c₀) % p)
      k₂ ((k₂ * c₀) % p) (p - k₂ - (k₂ * c₀) % p)
      (by omega) (by omega) hksum (by omega) (by omega)
      (hdvd_k k₁ (by omega)) (hdvd_k k₂ (by omega)) hnd_k
  · let c₀' := p - 1 - c₀
    obtain ⟨k₁, k₂, hk1, hk2, hksum, hv1, hv2, hjsum, hisum, hnd_k⟩ :=
      asymmetric_V_Vc hp op hs'3 h4s (by omega : db + da ≤ 2 * s' + 1) hdb1 hda1 hdb_le hda_le
        (by omega) (by omega : 2 * c₀' ≤ p - 1) hrp hr5
    have hdvd_swap : ∀ k, k + (k * c₀') % p ≤ p →
        (p : ℤ) ∣ (k : ℤ) * u_star + ((p - k - (k * c₀') % p : ℕ) : ℤ) * a + (((k * c₀') % p : ℕ) : ℤ) * b := by
      intro k hk_le
      let : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : (u_star : ZMod p) + (-1 - (c₀' : ZMod p)) * (a : ZMod p) + (c₀' : ZMod p) * (b : ZMod p) = 0 := by
        have hd := mixCoeff_dvd hp hnd u_star
        have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        have hc_eq : (c₀ : ZMod p) = -1 - (c₀' : ZMod p) := by
          have htot : ((c₀ + c₀' + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
            rw [show c₀ + c₀' + 1 = p by dsimp [c₀']; omega]
          rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
        push_cast at hm
        change (u_star : ZMod p) + (c₀ : ZMod p) * (a : ZMod p) + (c₀' : ZMod p) * (b : ZMod p) = 0 at hm
        rwa [hc_eq] at hm
      have hj_mod : (((k * c₀') % p : ℕ) : ZMod p) = (k : ZMod p) * (c₀' : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      have hi_mod : ((p - k - (k * c₀') % p : ℕ) : ZMod p) = -(k : ZMod p) - (((k * c₀') % p : ℕ) : ZMod p) := by
        have htot : ((k + (k * c₀') % p + (p - k - (k * c₀') % p) : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [show k + (k * c₀') % p + (p - k - (k * c₀') % p) = p by omega]
        rw [ZMod.natCast_self] at htot; push_cast at htot; linear_combination htot
      push_cast; rw [hi_mod, hj_mod]; linear_combination (k : ZMod p) * h1
    exact finish_two_moves k₁ (p - k₁ - (k₁ * c₀') % p) ((k₁ * c₀') % p)
      k₂ (p - k₂ - (k₂ * c₀') % p) ((k₂ * c₀') % p)
      (by omega) (by omega) hksum (by omega) (by omega)
      (hdvd_swap k₁ (by omega)) (hdvd_swap k₂ (by omega)) hnd_k

/- =========================================================================
   Theorem 3.5.A: Universal ZMod r (r ≥ 5) Theorem!
   Handles ALL d ≥ 3, ALL d = 2 with ∃ r ≥ 5, and ALL d = 1 with r ≥ 5!
   ========================================================================= -/
lemma two_blocks_r_ge_5_win_from_Z {p q n r : ℕ} (hp : p.Prime)
    {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hrF : r ∈ FSet p q n) (hr5 : 5 ≤ r) (habr : (a : ZMod r) = (b : ZMod r))
    (Z : Finset (Fin n)) (hZX : ∀ u ∈ Z, v u ≠ a ∧ v u ≠ b)
    (hZsafe : ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Z ∧ (v u : ZMod r') ≠ a)
    (Y₁ : Finset (Fin n)) (hY₁Z : Y₁ ⊆ Z) (hY₁ : ValidSub p a b v Y₁)
    (hY₁r : (subMean p a b v Y₁ : ZMod r) ≠ a)
    (hY₁max : ∀ W : Finset (Fin n), W ⊆ Z → ValidSub p a b v W → (subMean p a b v W : ZMod r) ≠ a → W.card ≤ Y₁.card)
    (hrem2 : 2 ≤ (Z \ Y₁).card) :
    Descends p q n v := by
  classical
  obtain ⟨hrp, _, _, _⟩ := mem_FSet_props hrF
  let : Fact r.Prime := ⟨hrp⟩
  have hpr0 : (p : ZMod r) ≠ 0 := p_ne_zero_zmod_FSet hp hrF
  have h3r0 : (3 : ZMod r) ≠ 0 := by
    intro h0; have hd := (ZMod.natCast_eq_zero_iff 3 r).mp h0
    have := Nat.le_of_dvd (by omega) hd; omega
  set ea := valCount v a - p
  set eb := valCount v b - p
  let Δ : Fin n → ZMod r := fun u => (v u : ZMod r) - (a : ZMod r)
  have hΔ_iff : ∀ Y : Finset (Fin n), ValidSub p a b v Y →
      ((subMean p a b v Y : ZMod r) ≠ a ↔ ∑ u ∈ Y, Δ u ≠ 0) := by
    intro Y hY
    have hm := validSub_mod_r hp hrF hnd habr v hY
    constructor
    · intro hne h0; apply hne
      have hmul0 : (p : ZMod r) * ((subMean p a b v Y : ZMod r) - (a : ZMod r)) = 0 := hm.trans h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hpr0)
    · intro hne h0; apply hne
      rw [← hm, h0, sub_self, mul_zero]
  have hΔ_ne_iff : ∀ W₁ W₂ : Finset (Fin n), ValidSub p a b v W₁ → ValidSub p a b v W₂ →
      ∑ u ∈ W₁, Δ u ≠ ∑ u ∈ W₂, Δ u → subMean p a b v W₁ ≠ subMean p a b v W₂ := by
    intro W₁ W₂ h1 h2 hne heq
    apply hne
    rw [← validSub_mod_r hp hrF hnd habr v h1, ← validSub_mod_r hp hrF hnd habr v h2, heq]
  have hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b := fun u hu => hZX u (hY₁Z hu)
  have hY₁_nea : subMean p a b v Y₁ ≠ a := fun h => hY₁r (by rw [h])
  have hY₁_neb : subMean p a b v Y₁ ≠ b := fun h => hY₁r (by rw [h, ← habr])
  have hsafe1 : ∀ Y : Finset (Fin n), Y ⊆ Z →
      ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
        (subMean p a b v Y : ZMod r') ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y ∧ (v u : ZMod r') ≠ a := by
    intro Y hYZ r' hr' habr'
    right; obtain ⟨u, hua, hub, huZ, hur'⟩ := hZsafe r' hr' habr'
    exact ⟨u, hua, hub, fun hm => huZ (hYZ hm), hur'⟩
  have hsafe2 : ∀ W₁ W₂ : Finset (Fin n), W₁ ⊆ Z → W₂ ⊆ Z →
      ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
        (subMean p a b v W₁ : ZMod r') ≠ a ∨ (subMean p a b v W₂ : ZMod r') ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ W₁ ∧ u ∉ W₂ ∧ (v u : ZMod r') ≠ a := by
    intro W₁ W₂ hW₁Z hW₂Z r' hr' habr'
    right; right; obtain ⟨u, hua, hub, huZ, hur'⟩ := hZsafe r' hr' habr'
    exact ⟨u, hua, hub, fun hm => huZ (hW₁Z hm), fun hm => huZ (hW₂Z hm), hur'⟩
  by_cases h1m : subI p a b v Y₁ ≤ ea ∨ subJ p a b v Y₁ ≤ eb
  · exact validSub_win_1move hp hv h2blocks hab hnd ha hb hY₁X hY₁
      (by rcases h1m with h | h; exact Or.inl ⟨h, hY₁_nea⟩; exact Or.inr ⟨h, hY₁_neb⟩)
      (hsafe1 Y₁ hY₁Z)
  push Not at h1m
  obtain ⟨hi1_gt, hj1_gt⟩ := h1m
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := one_lt_card.mp (by omega : 1 < (Z \ Y₁).card)
  obtain ⟨hy₁Z, hy₁n⟩ := mem_sdiff.mp hy₁
  obtain ⟨hy₂Z, hy₂n⟩ := mem_sdiff.mp hy₂
  have hΔ_Y1 : ∑ u ∈ Y₁, Δ u ≠ 0 := (hΔ_iff Y₁ hY₁).mp hY₁r
  have hΔ_y : ∀ y ∈ Z \ Y₁, Descends p q n v ∨ (Δ y = ∑ u ∈ Y₁, Δ u ∨ Δ y = -(∑ u ∈ Y₁, Δ u)) := by
    intro y hy
    obtain ⟨hyZ, hyn⟩ := mem_sdiff.mp hy
    have hyX : v y ≠ a ∧ v y ≠ b := hZX y hyZ
    have hsy := validSub_single hp a b v y
    have hdis : Disjoint Y₁ {y} := disjoint_singleton_right.mpr hyn
    by_cases hval : ValidSub p a b v (Y₁ ∪ {y})
    · right; right
      have hY1y_eq : (subMean p a b v (Y₁ ∪ {y}) : ZMod r) = a := by
        by_contra hne
        have hle := hY₁max (Y₁ ∪ {y}) (union_subset hY₁Z (singleton_subset_iff.mpr hyZ)) hval hne
        rw [card_union_of_disjoint hdis, card_singleton] at hle; omega
      have hsum0 : ∑ u ∈ Y₁ ∪ {y}, Δ u = 0 := by
        by_contra h0; exact ((hΔ_iff _ hval).mpr h0) hY1y_eq
      rw [sum_union hdis, sum_singleton] at hsum0
      linear_combination hsum0
    · rcases validSub_union_cases hp a b v hdis hY₁ hsy.1 with ⟨hi_lt, hj_lt, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
      · by_cases hμeq : subMean p a b v Y₁ = subMean p a b v {y}
        · right; left
          have h1 := validSub_mod_r hp hrF hnd habr v hY₁
          have h2 := validSub_mod_r hp hrF hnd habr v hsy.1
          rw [hμeq] at h1; rw [sum_singleton] at h2
          exact h2.symm.trans h1
        · left
          exact validSub_win_2move hp hv h2blocks hab hnd hdis hY₁X
            (fun u hu => by rw [mem_singleton.mp hu]; exact hyX) hY₁ hsy.1 hμeq
            (by omega) (by omega) (hsafe2 Y₁ {y} hY₁Z (singleton_subset_iff.mpr hyZ))
      · exact absurd hv' hval
      · exact absurd hv' hval
  rcases hΔ_y y₁ hy₁ with hwin | hΔ1
  · exact hwin
  rcases hΔ_y y₂ hy₂ with hwin | hΔ2
  · exact hwin
  have hdis_pair : Disjoint Y₁ {y₁, y₂} := by
    rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
    · exact hy₁n
    · rw [mem_singleton.mp h]; exact hy₂n
  have hsum_3ne0 : ∑ u ∈ Y₁ ∪ {y₁, y₂}, Δ u ≠ 0 := by
    rw [sum_union hdis_pair, sum_pair hy12]
    rcases hΔ1 with h1 | h1 <;> rcases hΔ2 with h2 | h2 <;> rw [h1, h2]
    · have : (∑ u ∈ Y₁, Δ u) + ((∑ u ∈ Y₁, Δ u) + ∑ u ∈ Y₁, Δ u) = 3 * ∑ u ∈ Y₁, Δ u := by ring
      rw [this]; exact mul_ne_zero h3r0 hΔ_Y1
    · have : (∑ u ∈ Y₁, Δ u) + ((∑ u ∈ Y₁, Δ u) + -(∑ u ∈ Y₁, Δ u)) = ∑ u ∈ Y₁, Δ u := by ring
      rw [this]; exact hΔ_Y1
    · have : (∑ u ∈ Y₁, Δ u) + (-(∑ u ∈ Y₁, Δ u) + ∑ u ∈ Y₁, Δ u) = ∑ u ∈ Y₁, Δ u := by ring
      rw [this]; exact hΔ_Y1
    · have : (∑ u ∈ Y₁, Δ u) + (-(∑ u ∈ Y₁, Δ u) + -(∑ u ∈ Y₁, Δ u)) = -(∑ u ∈ Y₁, Δ u) := by ring
      rw [this]; exact neg_ne_zero.mpr hΔ_Y1
  have h3_inv : ¬ ValidSub p a b v (Y₁ ∪ {y₁, y₂}) := by
    intro hval3
    have hne3 : (subMean p a b v (Y₁ ∪ {y₁, y₂}) : ZMod r) ≠ a := (hΔ_iff _ hval3).mpr hsum_3ne0
    have hsub3 : Y₁ ∪ {y₁, y₂} ⊆ Z :=
      union_subset hY₁Z (insert_subset hy₁Z (singleton_subset_iff.mpr hy₂Z))
    have hle := hY₁max _ hsub3 hval3 hne3
    rw [card_union_of_disjoint hdis_pair, card_pair hy12] at hle; omega
  have hpair_val : ValidSub p a b v {y₁, y₂} := by
    by_contra hpinv
    exact h3_inv (validSub_union_of_not_valid_pair hp a b v hY₁ (by omega) (by omega) hy₁n hy₂n hy12 hpinv).1
  have hΔ_diff : ∑ u ∈ Y₁, Δ u ≠ ∑ u ∈ ({y₁, y₂} : Finset (Fin n)), Δ u := by
    rw [sum_pair hy12]; intro heq
    rcases hΔ1 with h1 | h1 <;> rcases hΔ2 with h2 | h2 <;> rw [h1, h2] at heq
    · exact hΔ_Y1 (by linear_combination -heq)
    · exact hΔ_Y1 (by linear_combination heq)
    · exact hΔ_Y1 (by linear_combination heq)
    · have h3 : (3 : ZMod r) * ∑ u ∈ Y₁, Δ u = 0 := by linear_combination heq
      exact mul_ne_zero h3r0 hΔ_Y1 h3
  have hμ_diff : subMean p a b v Y₁ ≠ subMean p a b v {y₁, y₂} :=
    hΔ_ne_iff Y₁ {y₁, y₂} hY₁ hpair_val hΔ_diff
  rcases validSub_union_cases hp a b v hdis_pair hY₁ hpair_val with ⟨hi_lt, hj_lt, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
  · exact validSub_win_2move hp hv h2blocks hab hnd hdis_pair hY₁X
      (fun u hu => by
        rcases mem_insert.mp hu with rfl | h
        · exact hZX u hy₁Z
        · rw [mem_singleton.mp h]; exact hZX y₂ hy₂Z)
      hY₁ hpair_val hμ_diff (by omega) (by omega)
      (hsafe2 Y₁ {y₁, y₂} hY₁Z (insert_subset hy₁Z (singleton_subset_iff.mpr hy₂Z)))
  · exact absurd hv' h3_inv
  · exact absurd hv' h3_inv

lemma two_blocks_r_ge_5_d2_disjoint {p q n r r₂ : ℕ} (hp : p.Prime)
    {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2))
    (hrF : r ∈ FSet p q n) (hr5 : 5 ≤ r) (habr : (a : ZMod r) = (b : ZMod r))
    (hF_eq : (FSet p q n).filter (fun r' => (a : ZMod r') = (b : ZMod r')) = {r, r₂})
    (u₁ u₂ y : Fin n) (Y₁ : Finset (Fin n))
    (hu₁X : v u₁ ≠ a ∧ v u₁ ≠ b) (hu₂X : v u₂ ≠ a ∧ v u₂ ≠ b) (hyX : v y ≠ a ∧ v y ≠ b)
    (hu₂_ne : (v u₂ : ZMod r₂) ≠ a)
    (hu12 : u₁ ≠ u₂) (hu2Y₁ : u₂ ∉ Y₁) (hu2y : u₂ ≠ y)
    (hu1Y₁ : u₁ ∉ Y₁) (hu1y : u₁ ≠ y) (hyY₁ : y ∉ Y₁)
    (hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b) (hY₁v : ValidSub p a b v Y₁)
    (hY₁r : (subMean p a b v Y₁ : ZMod r) ≠ a)
    (hY₁_eq : Y₁.card = p - (valCount v a - p) - (valCount v b - p) - 2)
    (hi1_eq : subI p a b v Y₁ = (valCount v a - p) + 1)
    (hj1_eq : subJ p a b v Y₁ = (valCount v b - p) + 1)
    (hy_max : ValidSub p a b v (Y₁ ∪ {y}) → (subMean p a b v (Y₁ ∪ {y}) : ZMod r) = a) :
    Descends p q n v := by
  classical
  obtain ⟨hrp, _, _, _⟩ := mem_FSet_props hrF
  let : Fact r.Prime := ⟨hrp⟩
  have hpr0 : (p : ZMod r) ≠ 0 := p_ne_zero_zmod_FSet hp hrF
  have h3r0 : (3 : ZMod r) ≠ 0 := by
    intro h0; have hd := (ZMod.natCast_eq_zero_iff 3 r).mp h0
    have := Nat.le_of_dvd (by omega) hd; omega
  have h2r0 : (2 : ZMod r) ≠ 0 := by
    intro h0; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have := Nat.le_of_dvd (by omega) hd; omega
  set ea := valCount v a - p
  set eb := valCount v b - p
  let s := p - ea - eb
  let Δ : Fin n → ZMod r := fun u => (v u : ZMod r) - (a : ZMod r)
  have hΔ_iff : ∀ Y : Finset (Fin n), ValidSub p a b v Y →
      ((subMean p a b v Y : ZMod r) ≠ a ↔ ∑ u ∈ Y, Δ u ≠ 0) := by
    intro Y hY
    have hm := validSub_mod_r hp hrF hnd habr v hY
    constructor
    · intro hne h0; apply hne
      have hmul0 : (p : ZMod r) * ((subMean p a b v Y : ZMod r) - (a : ZMod r)) = 0 := hm.trans h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hpr0)
    · intro hne h0; apply hne
      rw [← hm, h0, sub_self, mul_zero]
  have hΔ_ne_iff : ∀ W₁ W₂ : Finset (Fin n), ValidSub p a b v W₁ → ValidSub p a b v W₂ →
      ∑ u ∈ W₁, Δ u ≠ ∑ u ∈ W₂, Δ u → subMean p a b v W₁ ≠ subMean p a b v W₂ := by
    intro W₁ W₂ h1 h2 hne heq
    apply hne
    rw [← validSub_mod_r hp hrF hnd habr v h1, ← validSub_mod_r hp hrF hnd habr v h2, heq]
  have hsafe_u2_1 : ∀ W : Finset (Fin n), u₂ ∉ W → (subMean p a b v W : ZMod r) ≠ a →
      ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
        (subMean p a b v W : ZMod r') ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ W ∧ (v u : ZMod r') ≠ a := by
    intro W hu2W hWr r' hr' habr'
    have hr'b : r' ∈ (FSet p q n).filter (fun r' => (a : ZMod r') = (b : ZMod r')) := mem_filter.mpr ⟨hr', habr'⟩
    rw [hF_eq] at hr'b
    rcases mem_insert.mp hr'b with rfl | h
    · exact Or.inl hWr
    · rw [mem_singleton.mp h]; right
      exact ⟨u₂, hu₂X.1, hu₂X.2, hu2W, hu₂_ne⟩
  have hsafe_u2_2 : ∀ W₁ W₂ : Finset (Fin n), u₂ ∉ W₁ → u₂ ∉ W₂ → (subMean p a b v W₁ : ZMod r) ≠ a →
      ∀ r' ∈ FSet p q n, (a : ZMod r') = (b : ZMod r') →
        (subMean p a b v W₁ : ZMod r') ≠ a ∨ (subMean p a b v W₂ : ZMod r') ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ W₁ ∧ u ∉ W₂ ∧ (v u : ZMod r') ≠ a := by
    intro W₁ W₂ hu21 hu22 hW1r r' hr' habr'
    have hr'b : r' ∈ (FSet p q n).filter (fun r' => (a : ZMod r') = (b : ZMod r')) := mem_filter.mpr ⟨hr', habr'⟩
    rw [hF_eq] at hr'b
    rcases mem_insert.mp hr'b with rfl | h
    · exact Or.inl hW1r
    · rw [mem_singleton.mp h]; right; right
      exact ⟨u₂, hu₂X.1, hu₂X.2, hu21, hu22, hu₂_ne⟩
  have hY₁_tot : Y₁.card + subI p a b v Y₁ + subJ p a b v Y₁ = p := by
    unfold subJ; have := hY₁v.2; omega
  have hY₁_pos : 1 ≤ Y₁.card := card_pos.mpr hY₁v.1
  have hs3 : 3 ≤ s := by dsimp [s]; omega
  have hsy := validSub_single hp a b v y
  have hdis_y : Disjoint Y₁ {y} := disjoint_singleton_right.mpr hyY₁
  have hu2_not_y : u₂ ∉ ({y} : Finset (Fin n)) := fun h => hu2y (mem_singleton.mp h)
  have hΔ_Y1 : ∑ u ∈ Y₁, Δ u ≠ 0 := (hΔ_iff Y₁ hY₁v).mp hY₁r
  have win_if_valid_cancel : ∀ w : Fin n, (v w ≠ a ∧ v w ≠ b) → w ∉ Y₁ → w ≠ u₂ →
      ValidSub p a b v (Y₁ ∪ {w}) → (subMean p a b v (Y₁ ∪ {w}) : ZMod r) = a → Descends p q n v := by
    intro w hwX hwY₁ hwu2 hvalW hμWr
    have hdisW : Disjoint Y₁ {w} := disjoint_singleton_right.mpr hwY₁
    have hsw := validSub_single hp a b v w
    have hΔw : Δ w = -(∑ u ∈ Y₁, Δ u) := by
      have h0 : ∑ u ∈ Y₁ ∪ {w}, Δ u = 0 := by
        by_contra hne; exact ((hΔ_iff _ hvalW).mpr hne) hμWr
      rw [sum_union hdisW, sum_singleton] at h0; linear_combination h0
    have hΔw_ne0 : Δ w ≠ 0 := by rw [hΔw]; exact neg_ne_zero.mpr hΔ_Y1
    have hw_μr : (subMean p a b v {w} : ZMod r) ≠ a := (hΔ_iff {w} hsw.1).mpr (by rw [sum_singleton]; exact hΔw_ne0)
    have hw_s := hsingle w hwX.1 hwX.2
    have hcw_pos : 1 ≤ subI p a b v {w} := by
      rw [hsw.2.1]; have := hw_s.1 (fun h => hw_μr (by rw [hsw.2.2.2, h])); omega
    have hjw_pos : 1 ≤ subJ p a b v {w} := by
      rw [hsw.2.2.1]; have := hw_s.2 (fun h => hw_μr (by rw [hsw.2.2.2, h, ← habr])); omega
    have hμne : subMean p a b v Y₁ ≠ subMean p a b v {w} := by
      apply hΔ_ne_iff Y₁ {w} hY₁v hsw.1
      rw [sum_singleton, hΔw]; intro heq
      have h2 : (2 : ZMod r) * ∑ u ∈ Y₁, Δ u = 0 := by linear_combination heq
      exact mul_ne_zero h2r0 hΔ_Y1 h2
    have hcw_lt : subI p a b v {w} < p := subI_lt hp a b v {w}
    have hjw_lt : subJ p a b v {w} ≤ p - 2 := by rw [hsw.2.2.1]; rw [hsw.2.1] at hcw_pos; omega
    have hcw_le : subI p a b v {w} ≤ p - 2 := by rw [hsw.2.1]; rw [hsw.2.2.1] at hjw_pos; omega
    have hi_bound : subI p a b v Y₁ + subI p a b v {w} < valCount v a := by
      rw [hi1_eq]; have := hp.two_le; omega
    have hj_bound : subJ p a b v Y₁ + subJ p a b v {w} < valCount v b := by
      rw [hj1_eq]; have := hp.two_le; omega
    exact validSub_win_2move hp hv h2blocks hab hnd hdisW hY₁X
      (fun u hu => by rw [mem_singleton.mp hu]; exact hwX)
      hY₁v hsw.1 hμne hi_bound hj_bound
      (hsafe_u2_2 Y₁ {w} hu2Y₁ (fun h => hwu2 (mem_singleton.mp h).symm) hY₁r)
  by_cases hy_val : ValidSub p a b v (Y₁ ∪ {y})
  · exact win_if_valid_cancel y hyX hyY₁ hu2y.symm hy_val (hy_max hy_val)
  · rcases validSub_union_cases hp a b v hdis_y hY₁v hsy.1 with ⟨hi_y, hj_y, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
    · by_cases hμy : subMean p a b v Y₁ ≠ subMean p a b v {y}
      · exact validSub_win_2move hp hv h2blocks hab hnd hdis_y hY₁X
          (fun u hu => by rw [mem_singleton.mp hu]; exact hyX) hY₁v hsy.1 hμy (by omega) (by omega)
          (hsafe_u2_2 Y₁ {y} hu2Y₁ hu2_not_y hY₁r)
      push Not at hμy
      have hΔy : Δ y = ∑ u ∈ Y₁, Δ u := by
        have h1 := validSub_mod_r hp hrF hnd habr v hY₁v
        have h2 := validSub_mod_r hp hrF hnd habr v hsy.1
        rw [hμy] at h1; rw [sum_singleton] at h2; exact h2.symm.trans h1
      have hdis_u1 : Disjoint Y₁ {u₁} := disjoint_singleton_right.mpr hu1Y₁
      have hsu1 := validSub_single hp a b v u₁
      by_cases hu1_val : ValidSub p a b v (Y₁ ∪ {u₁})
      · by_cases hμu1r : (subMean p a b v (Y₁ ∪ {u₁}) : ZMod r) ≠ a
        · have htotW : (Y₁ ∪ {u₁}).card + subI p a b v (Y₁ ∪ {u₁}) + subJ p a b v (Y₁ ∪ {u₁}) = p := by
            unfold subJ; have := hu1_val.2; omega
          have hcardW : (Y₁ ∪ {u₁}).card = s - 1 := by
            rw [card_union_of_disjoint hdis_u1, card_singleton]; dsimp [s]; omega
          have hwinW : subI p a b v (Y₁ ∪ {u₁}) ≤ ea ∨ subJ p a b v (Y₁ ∪ {u₁}) ≤ eb := by
            dsimp [s] at hcardW; omega
          exact validSub_win_1move hp hv h2blocks hab hnd ha hb
            (fun u hu => by
              rcases mem_union.mp hu with h | h
              · exact hY₁X u h
              · rw [mem_singleton.mp h]; exact hu₁X)
            hu1_val
            (by rcases hwinW with h | h; exact Or.inl ⟨h, fun he => hμu1r (by rw [he])⟩
                exact Or.inr ⟨h, fun he => hμu1r (by rw [he, ← habr])⟩)
            (hsafe_u2_1 (Y₁ ∪ {u₁}) (fun hm => by
              rcases mem_union.mp hm with h | h
              · exact hu2Y₁ h
              · exact hu12 (mem_singleton.mp h).symm) hμu1r)
        · push Not at hμu1r
          exact win_if_valid_cancel u₁ hu₁X hu1Y₁ hu12 hu1_val hμu1r
      · rcases validSub_union_cases hp a b v hdis_u1 hY₁v hsu1.1 with ⟨hi_u1, hj_u1, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
        · by_cases hμu1 : subMean p a b v Y₁ ≠ subMean p a b v {u₁}
          · exact validSub_win_2move hp hv h2blocks hab hnd hdis_u1 hY₁X
              (fun u hu => by rw [mem_singleton.mp hu]; exact hu₁X)
              hY₁v hsu1.1 hμu1 (by omega) (by omega)
              (hsafe_u2_2 Y₁ {u₁} hu2Y₁ (fun h => hu12 (mem_singleton.mp h).symm) hY₁r)
          push Not at hμu1
          have hΔu1 : Δ u₁ = ∑ u ∈ Y₁, Δ u := by
            have h1 := validSub_mod_r hp hrF hnd habr v hY₁v
            have h2 := validSub_mod_r hp hrF hnd habr v hsu1.1
            rw [hμu1] at h1; rw [sum_singleton] at h2; exact h2.symm.trans h1
          have hdis_yu1 : Disjoint Y₁ {y, u₁} := by
            rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
            · exact hyY₁
            · rw [mem_singleton.mp h]; exact hu1Y₁
          have hu2_not_yu1 : u₂ ∉ ({y, u₁} : Finset (Fin n)) := fun hm => by
            rcases mem_insert.mp hm with h | h
            · exact hu2y h
            · exact hu12 (mem_singleton.mp h).symm
          have hpairX : ∀ u ∈ ({y, u₁} : Finset (Fin n)), v u ≠ a ∧ v u ≠ b := fun u hu => by
            rcases mem_insert.mp hu with rfl | h
            · exact hyX
            · rw [mem_singleton.mp h]; exact hu₁X
          have win_3 : ValidSub p a b v (Y₁ ∪ {y, u₁}) → Descends p q n v := by
            intro hv3
            have hsum3 : ∑ u ∈ Y₁ ∪ {y, u₁}, Δ u = 3 * ∑ u ∈ Y₁, Δ u := by
              rw [sum_union hdis_yu1, sum_pair hu1y.symm, hΔy, hΔu1]; ring
            have hμ3r : (subMean p a b v (Y₁ ∪ {y, u₁}) : ZMod r) ≠ a :=
              (hΔ_iff _ hv3).mpr (by rw [hsum3]; exact mul_ne_zero h3r0 hΔ_Y1)
            have hcard3 : (Y₁ ∪ {y, u₁}).card = s := by
              rw [card_union_of_disjoint hdis_yu1, card_pair hu1y.symm]; dsimp [s]; omega
            have htot3 : (Y₁ ∪ {y, u₁}).card + subI p a b v (Y₁ ∪ {y, u₁}) + subJ p a b v (Y₁ ∪ {y, u₁}) = p := by
              unfold subJ; have := hv3.2; omega
            have hwin3 : subI p a b v (Y₁ ∪ {y, u₁}) ≤ ea ∨ subJ p a b v (Y₁ ∪ {y, u₁}) ≤ eb := by
              dsimp [s] at hcard3; omega
            exact validSub_win_1move hp hv h2blocks hab hnd ha hb
              (fun u hu => by rcases mem_union.mp hu with h | h; exact hY₁X u h; exact hpairX u h)
              hv3
              (by rcases hwin3 with h | h; exact Or.inl ⟨h, fun he => hμ3r (by rw [he])⟩
                  exact Or.inr ⟨h, fun he => hμ3r (by rw [he, ← habr])⟩)
              (hsafe_u2_1 (Y₁ ∪ {y, u₁}) (fun hm => by
                rcases mem_union.mp hm with h | h; exact hu2Y₁ h; exact hu2_not_yu1 h) hμ3r)
          by_cases hval3 : ValidSub p a b v (Y₁ ∪ {y, u₁})
          · exact win_3 hval3
          · have hpair_val : ValidSub p a b v {y, u₁} := by
              by_contra hpinv
              exact hval3 (validSub_union_of_not_valid_pair hp a b v hY₁v (by omega) (by omega) hyY₁ hu1Y₁ hu1y.symm hpinv).1
            have hμ_diff : subMean p a b v Y₁ ≠ subMean p a b v {y, u₁} := by
              apply hΔ_ne_iff Y₁ {y, u₁} hY₁v hpair_val
              rw [sum_pair hu1y.symm, hΔy, hΔu1]; intro heq
              exact hΔ_Y1 (by linear_combination -heq)
            rcases validSub_union_cases hp a b v hdis_yu1 hY₁v hpair_val with ⟨hi3, hj3, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
            · exact validSub_win_2move hp hv h2blocks hab hnd hdis_yu1 hY₁X hpairX hY₁v hpair_val
                hμ_diff (by omega) (by omega) (hsafe_u2_2 Y₁ {y, u₁} hu2Y₁ hu2_not_yu1 hY₁r)
            · exact absurd hv' hval3
            · exact absurd hv' hval3
        · exact absurd hv' hu1_val
        · exact absurd hv' hu1_val
    · exact absurd hv' hy_val
    · exact absurd hv' hy_val

lemma two_blocks_r_ge_5 {p q n r : ℕ} (hp : p.Prime) (op : Odd p) (hp5 : 5 ≤ p)
    (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2))
    (hrF : r ∈ FSet p q n) (hr5 : 5 ≤ r) (habr : (a : ZMod r) = (b : ZMod r)) :
    Descends p q n v := by
  classical
  set ea := valCount v a - p
  set eb := valCount v b - p
  set X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ b
  set F_bad := (FSet p q n).filter fun r' => (a : ZMod r') = (b : ZMod r')
  set d := F_bad.card
  have hr_in_Fbad : r ∈ F_bad := mem_filter.mpr ⟨hrF, habr⟩
  have hpart : valCount v a + valCount v b + X.card = n := by
    have hdis_ab : Disjoint (valSet v a) (valSet v b) := by
      rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
    have hdis_ABX : Disjoint (valSet v a ∪ valSet v b) X := by
      rw [disjoint_left]; intro u h1 h2
      rcases mem_union.mp h1 with hA | hB
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
    have hunion : valSet v a ∪ valSet v b ∪ X = Finset.univ := by
      ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h1 : v u = a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v u = b
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, card_univ, Fintype.card_fin] at hc
    exact hc
  have hFr_ge2 : ∀ r' ∈ F_bad, 2 ≤ (Finset.univ.filter fun u : Fin n => (v u : ZMod r') ≠ a).card := by
    intro r' hr'
    have hr'F := (mem_filter.mp hr').1
    exact card_not_congr_ge_two hv.1 (mem_FSet_props hr'F).2.1 (hv.2.1 r' hr'F) a
  obtain ⟨x₁, hx₁Fr⟩ := card_pos.mp (by have := hFr_ge2 r hr_in_Fbad; omega :
    0 < (Finset.univ.filter fun u : Fin n => (v u : ZMod r) ≠ a).card)
  have hx₁_ne : (v x₁ : ZMod r) ≠ a := (mem_filter.mp hx₁Fr).2
  have hx₁a : v x₁ ≠ a := fun h => hx₁_ne (by rw [h])
  have hx₁b : v x₁ ≠ b := fun h => hx₁_ne (by rw [h, ← habr])
  have hx₁X : x₁ ∈ X := mem_filter.mpr ⟨mem_univ _, hx₁a, hx₁b⟩
  have hx₁_μr : (mixMean p a b (v x₁) : ZMod r) ≠ a :=
    mixMean_ne_mod_of_Fbad hp hrF hnd habr hx₁_ne
  have hx₁_s := hsingle x₁ hx₁a hx₁b
  have hea_eb : ea + eb ≤ p - 3 := by
    have h1 := hx₁_s.1 (fun h => hx₁_μr (by rw [h]))
    have h2 := hx₁_s.2 (fun h => hx₁_μr (by rw [h, ← habr]))
    omega
  let s := p - ea - eb
  have hs3 : 3 ≤ s := by dsimp [s]; omega
  have win_from_Z : ∀ (Z : Finset (Fin n)), Z ⊆ X →
      (∀ r' ∈ F_bad, ∃ u ∈ X \ Z, (v u : ZMod r') ≠ a) →
      (∀ Y₁ : Finset (Fin n), Y₁ ⊆ Z → ValidSub p a b v Y₁ → (subMean p a b v Y₁ : ZMod r) ≠ a →
        (∀ W : Finset (Fin n), W ⊆ Z → ValidSub p a b v W → (subMean p a b v W : ZMod r) ≠ a → W.card ≤ Y₁.card) →
        2 ≤ (Z \ Y₁).card → Descends p q n v) := by
    intro Z hZX hZsafe Y₁ hY₁Z hY₁ hY₁r hY₁max hrem2
    exact two_blocks_r_ge_5_win_from_Z hp hv h2blocks hab hnd ha hb hrF hr5 habr Z
      (fun u hu => (mem_filter.mp (hZX hu)).2)
      (fun r' hr' habr' => by
        obtain ⟨u, huXZ, hur'⟩ := hZsafe r' (mem_filter.mpr ⟨hr', habr'⟩)
        obtain ⟨huX, huZ⟩ := mem_sdiff.mp huXZ
        exact ⟨u, (mem_filter.mp huX).2.1, (mem_filter.mp huX).2.2, huZ, hur'⟩)
      Y₁ hY₁Z hY₁ hY₁r hY₁max hrem2
  have exists_max_Y1 : ∀ (Z : Finset (Fin n)), x₁ ∈ Z →
      ∃ Y₁ : Finset (Fin n), Y₁ ⊆ Z ∧ ValidSub p a b v Y₁ ∧ (subMean p a b v Y₁ : ZMod r) ≠ a ∧
        ∀ W : Finset (Fin n), W ⊆ Z → ValidSub p a b v W → (subMean p a b v W : ZMod r) ≠ a → W.card ≤ Y₁.card := by
    intro Z hx₁Z
    let C := Z.powerset.filter fun W => ValidSub p a b v W ∧ (subMean p a b v W : ZMod r) ≠ a
    have hCne : C.Nonempty := by
      refine ⟨{x₁}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx₁Z), ?_, ?_⟩⟩
      · exact (validSub_single hp a b v x₁).1
      · rw [(validSub_single hp a b v x₁).2.2.2]; exact hx₁_μr
    obtain ⟨Y₁, hY₁C, hY₁max⟩ := exists_max_image C Finset.card hCne
    obtain ⟨hY₁p, hY₁v, hY₁r⟩ := mem_filter.mp hY₁C
    exact ⟨Y₁, mem_powerset.mp hY₁p, hY₁v, hY₁r, fun W hWZ hWv hWr =>
      hY₁max W (mem_filter.mpr ⟨mem_powerset.mpr hWZ, hWv, hWr⟩)⟩
  -- Now split on d = 1, d = 2, d ≥ 3!
  by_cases hd1 : d = 1
  · have hF_eq : F_bad = {r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr_in_Fbad) (by rw [card_singleton]; omega)).symm
    obtain ⟨u₁, hu₁Fr, hu₁x₁⟩ := Finset.exists_mem_ne
      (show 1 < (Finset.univ.filter fun u : Fin n => (v u : ZMod r) ≠ a).card by have := hFr_ge2 r hr_in_Fbad; omega) x₁
    have hu₁ne : (v u₁ : ZMod r) ≠ a := (mem_filter.mp hu₁Fr).2
    have hu₁X : u₁ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₁ne (by rw [h]), fun h => hu₁ne (by rw [h, ← habr])⟩
    let Z := X.erase u₁
    have hx₁Z : x₁ ∈ Z := mem_erase.mpr ⟨hu₁x₁.symm, hx₁X⟩
    have hZcard : s ≤ Z.card := by rw [card_erase_of_mem hu₁X]; dsimp [s]; omega
    have hZsafe : ∀ r' ∈ F_bad, ∃ u ∈ X \ Z, (v u : ZMod r') ≠ a := by
      intro r' hr'; rw [hF_eq, mem_singleton] at hr'; subst hr'
      exact ⟨u₁, mem_sdiff.mpr ⟨hu₁X, notMem_erase _ _⟩, hu₁ne⟩
    obtain ⟨Y₁, hY₁Z, hY₁v, hY₁r, hY₁max⟩ := exists_max_Y1 Z hx₁Z
    have hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b := fun u hu => (mem_filter.mp (erase_subset _ _ (hY₁Z hu))).2
    by_cases h1m : subI p a b v Y₁ ≤ ea ∨ subJ p a b v Y₁ ≤ eb
    · exact validSub_win_1move hp hv h2blocks hab hnd ha hb hY₁X hY₁v
        (by rcases h1m with h | h; exact Or.inl ⟨h, fun he => hY₁r (by rw [he])⟩
            exact Or.inr ⟨h, fun he => hY₁r (by rw [he, ← habr])⟩)
        (fun r' hr' habr' => by
          right; obtain ⟨u, huXZ, hur'⟩ := hZsafe r' (mem_filter.mpr ⟨hr', habr'⟩)
          obtain ⟨huX, huZ⟩ := mem_sdiff.mp huXZ
          exact ⟨u, (mem_filter.mp huX).2.1, (mem_filter.mp huX).2.2, fun hm => huZ (hY₁Z hm), hur'⟩)
    push Not at h1m
    have hY₁_le : Y₁.card ≤ s - 2 := by
      have := hY₁v.2; unfold subJ at h1m; dsimp [s]; omega
    exact win_from_Z Z (erase_subset _ _) hZsafe Y₁ hY₁Z hY₁v hY₁r hY₁max
      (by rw [card_sdiff_of_subset hY₁Z]; omega)
  by_cases hd2 : d = 2
  · have hcard_er : (F_bad.erase r).card = 1 := by rw [card_erase_of_mem hr_in_Fbad]; omega
    obtain ⟨r₂, hr2_eq⟩ := card_eq_one.mp hcard_er
    have hr2_in : r₂ ∈ F_bad := (mem_erase.mp (by rw [hr2_eq]; exact mem_singleton_self _)).2
    have hF_eq : F_bad = {r, r₂} := by rw [← insert_erase hr_in_Fbad, hr2_eq]
    have habr₂ : (a : ZMod r₂) = (b : ZMod r₂) := (mem_filter.mp hr2_in).2
    let Fr := Finset.univ.filter fun u : Fin n => (v u : ZMod r) ≠ a
    let Fr₂ := Finset.univ.filter fun u : Fin n => (v u : ZMod r₂) ≠ a
    have hFr_card : 2 ≤ Fr.card := hFr_ge2 r hr_in_Fbad
    have hFr2_card : 2 ≤ Fr₂.card := hFr_ge2 r₂ hr2_in
    by_cases hinter : (Fr ∩ Fr₂).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hinter
      obtain ⟨hu₀r, hu₀r2⟩ := mem_inter.mp hu₀
      have hu₀_ner : (v u₀ : ZMod r) ≠ a := (mem_filter.mp hu₀r).2
      have hu₀_ner2 : (v u₀ : ZMod r₂) ≠ a := (mem_filter.mp hu₀r2).2
      have hu₀X : u₀ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₀_ner (by rw [h]), fun h => hu₀_ner (by rw [h, ← habr])⟩
      obtain ⟨x₁', hx₁'Fr, hx₁'u0⟩ := Finset.exists_mem_ne (show 1 < Fr.card by omega) u₀
      have hx₁'_ne : (v x₁' : ZMod r) ≠ a := (mem_filter.mp hx₁'Fr).2
      have hx₁'X : x₁' ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hx₁'_ne (by rw [h]), fun h => hx₁'_ne (by rw [h, ← habr])⟩
      let Z := X.erase u₀
      have hZcard : s ≤ Z.card := by rw [card_erase_of_mem hu₀X]; dsimp [s]; omega
      have hZsafe : ∀ r' ∈ F_bad, ∃ u ∈ X \ Z, (v u : ZMod r') ≠ a := by
        intro r' hr'; rw [hF_eq] at hr'
        rcases mem_insert.mp hr' with rfl | h
        · exact ⟨u₀, mem_sdiff.mpr ⟨hu₀X, notMem_erase _ _⟩, hu₀_ner⟩
        · rw [mem_singleton.mp h]; exact ⟨u₀, mem_sdiff.mpr ⟨hu₀X, notMem_erase _ _⟩, hu₀_ner2⟩
      let C := Z.powerset.filter fun W => ValidSub p a b v W ∧ (subMean p a b v W : ZMod r) ≠ a
      have hCne : C.Nonempty := by
        refine ⟨{x₁'}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx₁'u0, hx₁'X⟩)), ?_, ?_⟩⟩
        · exact (validSub_single hp a b v x₁').1
        · rw [(validSub_single hp a b v x₁').2.2.2]; exact mixMean_ne_mod_of_Fbad hp hrF hnd habr hx₁'_ne
      obtain ⟨Y₁, hY₁C, hY₁max⟩ := exists_max_image C Finset.card hCne
      obtain ⟨hY₁p, hY₁v, hY₁r⟩ := mem_filter.mp hY₁C
      have hY₁Z : Y₁ ⊆ Z := mem_powerset.mp hY₁p
      have hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b := fun u hu => (mem_filter.mp (erase_subset _ _ (hY₁Z hu))).2
      by_cases h1m : subI p a b v Y₁ ≤ ea ∨ subJ p a b v Y₁ ≤ eb
      · exact validSub_win_1move hp hv h2blocks hab hnd ha hb hY₁X hY₁v
          (by rcases h1m with h | h; exact Or.inl ⟨h, fun he => hY₁r (by rw [he])⟩
              exact Or.inr ⟨h, fun he => hY₁r (by rw [he, ← habr])⟩)
          (fun r' hr' habr' => by
            right; obtain ⟨u, huXZ, hur'⟩ := hZsafe r' (mem_filter.mpr ⟨hr', habr'⟩)
            obtain ⟨huX, huZ⟩ := mem_sdiff.mp huXZ
            exact ⟨u, (mem_filter.mp huX).2.1, (mem_filter.mp huX).2.2, fun hm => huZ (hY₁Z hm), hur'⟩)
      push Not at h1m
      have hY₁_le : Y₁.card ≤ s - 2 := by
        have := hY₁v.2; unfold subJ at h1m; dsimp [s]; omega
      exact win_from_Z Z (erase_subset _ _) hZsafe Y₁ hY₁Z hY₁v hY₁r
        (fun W hWZ hWv hWr => hY₁max W (mem_filter.mpr ⟨mem_powerset.mpr hWZ, hWv, hWr⟩))
        (by rw [card_sdiff_of_subset hY₁Z]; omega)
    · have hdis_Fr : Disjoint Fr Fr₂ := Finset.not_nonempty_iff_eq_empty.mp hinter |> Finset.disjoint_iff_inter_eq_empty.mpr
      obtain ⟨u₁, hu₁Fr, hu₁x₁⟩ := Finset.exists_mem_ne (show 1 < Fr.card by omega) x₁
      obtain ⟨u₂, hu₂Fr₂⟩ := card_pos.mp (show 0 < Fr₂.card by omega)
      have hu₁_ne : (v u₁ : ZMod r) ≠ a := (mem_filter.mp hu₁Fr).2
      have hu₂_ne : (v u₂ : ZMod r₂) ≠ a := (mem_filter.mp hu₂Fr₂).2
      have hu₁X : u₁ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₁_ne (by rw [h]), fun h => hu₁_ne (by rw [h, ← habr])⟩
      have hu₂X : u₂ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₂_ne (by rw [h]), fun h => hu₂_ne (by rw [h, ← habr₂])⟩
      have hu12 : u₁ ≠ u₂ := fun h => disjoint_left.mp hdis_Fr hu₁Fr (h ▸ hu₂Fr₂)
      have hx₁u₂ : x₁ ≠ u₂ := fun h => disjoint_left.mp hdis_Fr hx₁Fr (h ▸ hu₂Fr₂)
      let Z := (X.erase u₁).erase u₂
      have hZX : Z ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
      have hx₁Z : x₁ ∈ Z := mem_erase.mpr ⟨hx₁u₂, mem_erase.mpr ⟨hu₁x₁.symm, hx₁X⟩⟩
      have hZcard : s - 1 ≤ Z.card := by
        have hu2_in : u₂ ∈ X.erase u₁ := mem_erase.mpr ⟨hu12.symm, hu₂X⟩
        rw [card_erase_of_mem hu2_in, card_erase_of_mem hu₁X]; dsimp [s]; omega
      have hZsafe : ∀ r' ∈ F_bad, ∃ u ∈ X \ Z, (v u : ZMod r') ≠ a := by
        intro r' hr'; rw [hF_eq] at hr'
        rcases mem_insert.mp hr' with rfl | h
        · exact ⟨u₁, mem_sdiff.mpr ⟨hu₁X, fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl⟩, hu₁_ne⟩
        · rw [mem_singleton.mp h]
          exact ⟨u₂, mem_sdiff.mpr ⟨hu₂X, notMem_erase _ _⟩, hu₂_ne⟩
      obtain ⟨Y₁, hY₁Z, hY₁v, hY₁r, hY₁max⟩ := exists_max_Y1 Z hx₁Z
      have hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b := fun u hu => (mem_filter.mp (hZX (hY₁Z hu))).2
      by_cases h1m : subI p a b v Y₁ ≤ ea ∨ subJ p a b v Y₁ ≤ eb
      · exact validSub_win_1move hp hv h2blocks hab hnd ha hb hY₁X hY₁v
          (by rcases h1m with h | h; exact Or.inl ⟨h, fun he => hY₁r (by rw [he])⟩
              exact Or.inr ⟨h, fun he => hY₁r (by rw [he, ← habr])⟩)
          (fun r' hr' habr' => by
            have hr'b : r' ∈ F_bad := mem_filter.mpr ⟨hr', habr'⟩
            rw [hF_eq] at hr'b
            rcases mem_insert.mp hr'b with rfl | h
            · exact Or.inl hY₁r
            · rw [mem_singleton.mp h]; right
              exact ⟨u₂, (mem_filter.mp hu₂X).2.1, (mem_filter.mp hu₂X).2.2,
                fun hm => (notMem_erase u₂ _) (hY₁Z hm), hu₂_ne⟩)
      push Not at h1m
      obtain ⟨hi1_gt, hj1_gt⟩ := h1m
      have hY₁_tot : Y₁.card + subI p a b v Y₁ + subJ p a b v Y₁ = p := by
        unfold subJ; have := hY₁v.2; omega
      have hY₁_le : Y₁.card ≤ s - 2 := by dsimp [s]; omega
      by_cases hrem2 : 2 ≤ (Z \ Y₁).card
      · exact win_from_Z Z hZX hZsafe Y₁ hY₁Z hY₁v hY₁r hY₁max hrem2
      · rw [card_sdiff_of_subset hY₁Z] at hrem2
        have hY₁_eq : Y₁.card = s - 2 := by omega
        have hrem1 : (Z \ Y₁).card = 1 := by rw [card_sdiff_of_subset hY₁Z]; omega
        have hi1_eq : subI p a b v Y₁ = ea + 1 := by dsimp [s] at hY₁_eq; omega
        have hj1_eq : subJ p a b v Y₁ = eb + 1 := by dsimp [s] at hY₁_eq; omega
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp hrem1
        have hy_mem : y ∈ Z \ Y₁ := by rw [hy_eq]; exact mem_singleton_self y
        obtain ⟨hyZ, hyY₁⟩ := mem_sdiff.mp hy_mem
        have hdis_y : Disjoint Y₁ {y} := disjoint_singleton_right.mpr hyY₁
        exact two_blocks_r_ge_5_d2_disjoint hp hv h2blocks hab hnd ha hb hsingle hrF hr5 habr
          hF_eq u₁ u₂ y Y₁ (mem_filter.mp hu₁X).2 (mem_filter.mp hu₂X).2 (mem_filter.mp (hZX hyZ)).2
          hu₂_ne hu12 (fun hm => (notMem_erase u₂ _) (hY₁Z hm))
          (fun h => (notMem_erase u₂ _) (h ▸ hyZ))
          (fun hm => (mem_erase.mp (mem_erase.mp (hY₁Z hm)).2).1 rfl)
          (fun h => (mem_erase.mp (mem_erase.mp hyZ).2).1 h.symm)
          hyY₁ hY₁X hY₁v hY₁r hY₁_eq hi1_eq hj1_eq
          (fun hy_val => by
            by_contra hne
            have hle := hY₁max (Y₁ ∪ {y}) (union_subset hY₁Z (singleton_subset_iff.mpr hyZ)) hy_val hne
            rw [card_union_of_disjoint hdis_y, card_singleton] at hle; omega)
  · -- d ≥ 3!
    have hd3 : 3 ≤ d := by
      have hd1_pos : 1 ≤ d := card_pos.mpr ⟨r, hr_in_Fbad⟩
      omega
    -- For each r' ∈ F_bad, pick u_{r'} ∈ F_{r'} \ {x₁}!
    have hex_u : ∀ r' ∈ F_bad, ∃ u : Fin n, u ∈ X ∧ u ≠ x₁ ∧ (v u : ZMod r') ≠ a := by
      intro r' hr'
      obtain ⟨u, huFr', hux1⟩ := Finset.exists_mem_ne
        (show 1 < (Finset.univ.filter fun u : Fin n => (v u : ZMod r') ≠ a).card by have := hFr_ge2 r' hr'; omega) x₁
      have hune : (v u : ZMod r') ≠ a := (mem_filter.mp huFr').2
      have habr' : (a : ZMod r') = (b : ZMod r') := (mem_filter.mp hr').2
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, fun h => hune (by rw [h]), fun h => hune (by rw [h, ← habr'])⟩, hux1, hune⟩
    let pickU : ℕ → Fin n := fun r' => if h : r' ∈ F_bad then (hex_u r' h).choose else x₁
    let U_res := F_bad.image pickU
    have hU_sub : U_res ⊆ X := by
      intro u hu; obtain ⟨r', hr', rfl⟩ := mem_image.mp hu
      simp only [pickU, dif_pos hr']; exact (hex_u r' hr').choose_spec.1
    have hU_card : U_res.card ≤ d := card_image_le
    have hx₁_notU : x₁ ∉ U_res := by
      intro hm; obtain ⟨r', hr', heq⟩ := mem_image.mp hm
      simp only [pickU, dif_pos hr'] at heq
      exact (hex_u r' hr').choose_spec.2.1 heq
    let Z := X \ U_res
    have hx₁Z : x₁ ∈ Z := mem_sdiff.mpr ⟨hx₁X, hx₁_notU⟩
    have hZcard : X.card = Z.card + U_res.card := by
      have h1 : Z.card = X.card - U_res.card := card_sdiff_of_subset hU_sub
      have h2 := card_le_card hU_sub; omega
    have hZsafe : ∀ r' ∈ F_bad, ∃ u ∈ X \ Z, (v u : ZMod r') ≠ a := by
      intro r' hr'
      refine ⟨pickU r', mem_sdiff.mpr ⟨hU_sub (mem_image_of_mem _ hr'), fun hm => (mem_sdiff.mp hm).2 (mem_image_of_mem _ hr')⟩, ?_⟩
      simp only [pickU, dif_pos hr']; exact (hex_u r' hr').choose_spec.2.2
    obtain ⟨Y₁, hY₁Z, hY₁v, hY₁r, hY₁max⟩ := exists_max_Y1 Z hx₁Z
    have hY₁X : ∀ u ∈ Y₁, v u ≠ a ∧ v u ≠ b := fun u hu => (mem_filter.mp (sdiff_subset (hY₁Z hu))).2
    by_cases h1m : subI p a b v Y₁ ≤ ea ∨ subJ p a b v Y₁ ≤ eb
    · exact validSub_win_1move hp hv h2blocks hab hnd ha hb hY₁X hY₁v
        (by rcases h1m with h | h; exact Or.inl ⟨h, fun he => hY₁r (by rw [he])⟩
            exact Or.inr ⟨h, fun he => hY₁r (by rw [he, ← habr])⟩)
        (fun r' hr' habr' => by
          right; obtain ⟨u, huXZ, hur'⟩ := hZsafe r' (mem_filter.mpr ⟨hr', habr'⟩)
          obtain ⟨huX, huZ⟩ := mem_sdiff.mp huXZ
          exact ⟨u, (mem_filter.mp huX).2.1, (mem_filter.mp huX).2.2, fun hm => huZ (hY₁Z hm), hur'⟩)
    push Not at h1m
    obtain ⟨hi1_gt, hj1_gt⟩ := h1m
    by_cases hrem2 : 2 ≤ (Z \ Y₁).card
    · exact win_from_Z Z sdiff_subset hZsafe Y₁ hY₁Z hY₁v hY₁r hY₁max hrem2
    · -- |Z \ Y₁| ≤ 1! Prove 4 * (s - Y₁.card + 1) + 5 ≤ p and call bootstrap_from_valid!
      have hrem1 : Z.card ≤ Y₁.card + 1 := by rw [card_sdiff_of_subset hY₁Z] at hrem2; omega
      have hY₁_tot : Y₁.card + subI p a b v Y₁ + subJ p a b v Y₁ = p := by
        unfold subJ; have := hY₁v.2; omega
      have hY₁_le : Y₁.card ≤ s - 2 := by dsimp [s]; omega
      have hn_le : n ≤ 3 * p + d - 1 := by dsimp [s] at hY₁_le; omega
      have hs_diff : s - Y₁.card ≤ d := by dsimp [s]; omega
      have hprod_dvd : (∏ r' ∈ F_bad, r') ∣ n := prod_primes_dvd_of_forall fun r' hr' =>
        ⟨(mem_FSet_props (mem_filter.mp hr').1).1, (mem_FSet_props (mem_filter.mp hr').1).2.1⟩
      have hprod_le : ∏ r' ∈ F_bad, r' ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
      have h4s' : 4 * (p - ea - eb - Y₁.card + 1) + 5 ≤ p := by
        by_cases hd4 : 4 ≤ d
        · have h30 := prime_prod_ge_30_mul_card (fun r' hr' => (mem_FSet_props (mem_filter.mp hr').1).1) hd4
          have : 30 * d ≤ n := le_trans h30 hprod_le
          dsimp [s] at hs_diff; omega
        · have hd_eq3 : d = 3 := by omega
          have hno3 : 3 ∉ F_bad := by
            intro h3
            have h3n : 3 ∣ n := (mem_FSet_props (mem_filter.mp h3).1).2.1
            omega
          have h70 := prime_prod_ge_70_of_no3 (fun r' hr' => (mem_FSet_props (mem_filter.mp hr').1).1) hd3 hno3
          have : 70 ≤ n := le_trans h70 hprod_le
          dsimp [s] at hs_diff; omega
      exact bootstrap_from_valid hp op hp5 hv h2blocks hab hnd ha hb hrF hr5 habr hY₁X hY₁v hY₁r
        (by omega) (by omega)
        (fun r' hr' habr' => by
          obtain ⟨u, huXZ, hur'⟩ := hZsafe r' (mem_filter.mpr ⟨hr', habr'⟩)
          obtain ⟨huX, huZ⟩ := mem_sdiff.mp huXZ
          exact ⟨u, (mem_filter.mp huX).2.1, (mem_filter.mp huX).2.2, fun hm => huZ (hY₁Z hm), hur'⟩)
        h4s'

/- =========================================================================
   Theorem 3.5.0: All x ∈ X have mixMean ∈ {a, b} (generalizes Branch I to X_γ ≠ ∅ too!).
   ========================================================================= -/
lemma two_blocks_all_ab_D1_pos {p q n : ℕ} (hp : p.Prime) (op : Odd p)
    (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ a + 1 → valCount v z < p)
    (ha1 : 1 ≤ a) (ha : p ≤ valCount v a) (hb : p ≤ valCount v (a + 1))
    (hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ ((a + 1 : ℤ) : ZMod r))
    (hbr : ∀ u : Fin n, v u ≠ a → v u ≠ a + 1 →
      mixMean p a (a + 1) (v u) = a ∨ mixMean p a (a + 1) (v u) = a + 1)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ a + 1 →
      (mixMean p a (a + 1) (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a (a + 1) (v u)) ∧
      (mixMean p a (a + 1) (v u) ≠ a + 1 → mixCoeff p a (a + 1) (v u) + (valCount v (a + 1) - p) ≤ p - 2)) :
    Descends p q n v := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hnd : ¬((p : ℤ) ∣ (a + 1) - a) := by
    rw [show (a + 1) - a = 1 by ring]; intro h; have := Int.le_of_dvd (by omega) h; omega
  set ea := valCount v a - p
  set eb := valCount v (a + 1) - p
  let X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ a + 1
  let Xa := X.filter fun u => mixMean p a (a + 1) (v u) = a
  let Xb := X.filter fun u => mixMean p a (a + 1) (v u) = a + 1
  let c : Fin n → ℕ := fun u => mixCoeff p a (a + 1) (v u)
  let j : Fin n → ℕ := fun u => p - 1 - c u
  have hdis_ab : Disjoint (valSet v a) (valSet v (a + 1)) := by
    rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
  have hdis_XaXb : Disjoint Xa Xb := by
    rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
  have hXaXb_eq : Xa ∪ Xb = X := by
    ext u; simp only [Xa, Xb, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hbr u (mem_filter.mp h).2.1 (mem_filter.mp h).2.2 with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hdis_ABX : Disjoint (valSet v a ∪ valSet v (a + 1)) X := by
    rw [disjoint_left]; intro u h1 h2
    rcases mem_union.mp h1 with hA | hB
    · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
    · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
  have hunion : valSet v a ∪ valSet v (a + 1) ∪ X = Finset.univ := by
    ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : v u = a
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : v u = a + 1
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hpart : valCount v a + valCount v (a + 1) + X.card = n := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, card_univ, Fintype.card_fin] at hc; exact hc
  have hXa_val : ∀ u ∈ Xa, v u = a - (j u : ℤ) := by
    intro u hu
    have hspec := mixMean_spec hp hnd (v u)
    have hclt := mixCoeff_lt hp a (a + 1) (v u)
    rw [(mem_filter.mp hu).2] at hspec
    have hsum : (c u : ℤ) + (j u : ℤ) = (p : ℤ) - 1 := by dsimp [c, j]; omega
    change (p : ℤ) * a = v u + (c u : ℤ) * a + (j u : ℤ) * (a + 1) at hspec
    linear_combination -hspec - a * hsum
  have hXb_val : ∀ u ∈ Xb, v u = a + 1 + (c u : ℤ) := by
    intro u hu
    have hspec := mixMean_spec hp hnd (v u)
    have hclt := mixCoeff_lt hp a (a + 1) (v u)
    rw [(mem_filter.mp hu).2] at hspec
    have hsum : (c u : ℤ) + (j u : ℤ) = (p : ℤ) - 1 := by dsimp [c, j]; omega
    change (p : ℤ) * (a + 1) = v u + (c u : ℤ) * a + (j u : ℤ) * (a + 1) at hspec
    linear_combination -hspec - (a + 1) * hsum
  have hsum_Xa_ge : (4 * p + 1 + eb : ℤ) + ∑ u ∈ Xb, ((c u : ℤ) + 1) ≤ ∑ u ∈ Xa, (j u : ℤ) := by
    have h0 := hv.1
    have hSa : ∑ u ∈ valSet v a, v u = (valCount v a : ℤ) * a := by
      calc ∑ u ∈ valSet v a, v u = ∑ _u ∈ valSet v a, a := sum_congr rfl fun u hu => (mem_filter.mp hu).2
        _ = (valCount v a : ℤ) * a := by rw [sum_const, nsmul_eq_mul]; rfl
    have hSb : ∑ u ∈ valSet v (a + 1), v u = (valCount v (a + 1) : ℤ) * (a + 1) := by
      calc ∑ u ∈ valSet v (a + 1), v u = ∑ _u ∈ valSet v (a + 1), (a + 1) := sum_congr rfl fun u hu => (mem_filter.mp hu).2
        _ = (valCount v (a + 1) : ℤ) * (a + 1) := by rw [sum_const, nsmul_eq_mul]; rfl
    rw [← hunion, sum_union hdis_ABX, sum_union hdis_ab, ← hXaXb_eq, sum_union hdis_XaXb,
        hSa, hSb, sum_congr rfl hXa_val, sum_congr rfl hXb_val,
        sum_sub_distrib, sum_const, sum_add_distrib, sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at h0
    have hna : ((n : ℤ) * a) = ((valCount v a : ℤ) + (valCount v (a + 1) : ℤ) + (Xa.card : ℤ) + (Xb.card : ℤ)) * a := by
      have hc : Xa.card + Xb.card = X.card := by rw [← card_union_of_disjoint hdis_XaXb, hXaXb_eq]
      have : (n : ℤ) = (valCount v a : ℤ) + (valCount v (a + 1) : ℤ) + (Xa.card : ℤ) + (Xb.card : ℤ) := by omega
      rw [this]
    have hna_ge : (3 * p + 1 : ℤ) ≤ (n : ℤ) * a := by
      have h1 : (3 * p + 1 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith
    have hsum_xb : ∑ u ∈ Xb, ((c u : ℤ) + 1) = (Xb.card : ℤ) + ∑ u ∈ Xb, (c u : ℤ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
    have hvb : (valCount v (a + 1) : ℤ) = (p : ℤ) + (eb : ℤ) := by omega
    linarith
  have hsafe1 : ∀ Y : Finset (Fin n), ∀ r ∈ FSet p q n, (a : ZMod r) = ((a + 1 : ℤ) : ZMod r) →
      (subMean p a (a + 1) v Y : ZMod r) ≠ a ∨
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ a + 1 ∧ u ∉ Y ∧ (v u : ZMod r) ≠ a := fun _ r hr h => absurd h (hF_ne r hr)
  have hsafe2 : ∀ Y₁ Y₂ : Finset (Fin n), ∀ r ∈ FSet p q n, (a : ZMod r) = ((a + 1 : ℤ) : ZMod r) →
      (subMean p a (a + 1) v Y₁ : ZMod r) ≠ a ∨ (subMean p a (a + 1) v Y₂ : ZMod r) ≠ a ∨
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ a + 1 ∧ u ∉ Y₁ ∧ u ∉ Y₂ ∧ (v u : ZMod r) ≠ a := fun _ _ r hr h => absurd h (hF_ne r hr)
  -- Step 1: Build a valid Y₀ ⊆ Xa with subMean Y₀ < a!
  have hex_Y0 : ∃ Y₀ : Finset (Fin n), Y₀ ⊆ Xa ∧ ValidSub p a (a + 1) v Y₀ ∧ subMean p a (a + 1) v Y₀ < a := by
    by_cases hpair : ∃ x ∈ Xa, ∃ y ∈ Xa, x ≠ y ∧ c x + c y ≤ p - 2
    · obtain ⟨x, hx, y, hy, hxy, hcle⟩ := hpair
      have hsc : subSumC p a (a + 1) v {x, y} = c x + c y := by unfold subSumC; rw [sum_pair hxy]
      have hi : subI p a (a + 1) v {x, y} = c x + c y := by unfold subI; rw [hsc, Nat.mod_eq_of_lt (by omega)]
      have hq : subQ p a (a + 1) v {x, y} = 0 := by unfold subQ; rw [hsc, Nat.div_eq_of_lt (by omega)]
      refine ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy),
        ⟨⟨x, mem_insert_self _ _⟩, by rw [card_pair hxy, hi]; omega⟩, ?_⟩
      unfold subMean; rw [sum_pair hxy, (mem_filter.mp hx).2, (mem_filter.mp hy).2, hq, card_pair hxy]; norm_num
    · push Not at hpair
      -- Every pair x ≠ y ∈ Xa has c x + c y ≥ p - 1, i.e., j x + j y ≤ p - 1!
      have hj_pair : ∀ x ∈ Xa, ∀ y ∈ Xa, x ≠ y → j x + j y ≤ p - 1 := by
        intro x hx y hy hxy
        have h1 := hpair x hx y hy hxy
        have hcx := mixCoeff_lt hp a (a + 1) (v x)
        have hcy := mixCoeff_lt hp a (a + 1) (v y)
        dsimp [c, j] at h1 ⊢; omega
      have hbig_atmost1 : (Xa.filter fun u => p / 2 < j u).card ≤ 1 := by
        by_contra h2
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (Xa.filter fun u => p / 2 < j u).card)
        have := hj_pair x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
        have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
        obtain ⟨t, ht⟩ := op; omega
      let Xa' := Xa.filter fun u => j u ≤ p / 2
      have hXa'_sum : p ≤ ∑ u ∈ Xa', j u := by
        have hbig := Xa.filter fun u => p / 2 < j u
        have hdis' : Disjoint Xa' (Xa.filter fun u => p / 2 < j u) := by
          rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hun' : Xa' ∪ (Xa.filter fun u => p / 2 < j u) = Xa := by
          ext u; simp only [Xa', mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hl : j u ≤ p / 2; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, by omega⟩
        have hsum_all : 4 * p + 1 ≤ ∑ u ∈ Xa, j u := by
          have hnn : (0 : ℤ) ≤ ∑ u ∈ Xb, ((c u : ℤ) + 1) := sum_nonneg fun u _ => by positivity
          have : (4 * p + 1 : ℤ) ≤ ∑ u ∈ Xa, (j u : ℤ) := by linarith
          exact_mod_cast this
        have hbig_sum : ∑ u ∈ Xa.filter (fun u => p / 2 < j u), j u ≤ p - 1 := by
          calc ∑ u ∈ Xa.filter (fun u => p / 2 < j u), j u
              ≤ ∑ _u ∈ Xa.filter (fun u => p / 2 < j u), (p - 1) := sum_le_sum fun u _ => by dsimp [j]; omega
            _ = (Xa.filter fun u => p / 2 < j u).card * (p - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ 1 * (p - 1) := Nat.mul_le_mul_right _ hbig_atmost1
            _ = p - 1 := one_mul _
        have hsplit := sum_union hdis' (f := j); rw [hun'] at hsplit; omega
      -- Take MINIMAL T ⊆ Xa' with p ≤ ∑ u ∈ T, j u!
      let C := Xa'.powerset.filter fun T => p ≤ ∑ u ∈ T, j u
      have hCne : C.Nonempty := ⟨Xa', mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), hXa'_sum⟩⟩
      obtain ⟨T, hTC, hTmin⟩ := exists_min_image C Finset.card hCne
      obtain ⟨hTp, hTsum⟩ := mem_filter.mp hTC
      have hTsub : T ⊆ Xa' := mem_powerset.mp hTp
      have hTne : T.Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hTsum; omega
      have hT_jpos : ∀ u ∈ T, 1 ≤ j u := fun u hu => by
        have huXa : u ∈ Xa := (mem_filter.mp (hTsub hu)).1
        have hs := (hsingle u (mem_filter.mp (mem_filter.mp huXa).1).2.1 (mem_filter.mp (mem_filter.mp huXa).1).2.2).2
          (by rw [(mem_filter.mp huXa).2]; omega)
        dsimp [j, c]; omega
      have hT_jle : ∀ u ∈ T, j u ≤ p / 2 := fun u hu => (mem_filter.mp (hTsub hu)).2
      obtain ⟨umin, huminT, humin_le⟩ := exists_min_image T j hTne
      have her_lt : ∑ u ∈ T.erase umin, j u ≤ p - 1 := by
        by_contra hge
        have hmem : T.erase umin ∈ C := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hTsub), by omega⟩
        have hle := hTmin (T.erase umin) hmem
        rw [card_erase_of_mem huminT] at hle; have := card_pos.mpr hTne; omega
      have hT_sum_eq : ∑ u ∈ T, j u = ∑ u ∈ T.erase umin, j u + j umin := by
        rw [add_comm]; exact (add_sum_erase T j huminT).symm
      have hprod_min : (T.card - 1) * j umin ≤ p - 1 := by
        calc (T.card - 1) * j umin
            = (T.erase umin).card * j umin := by rw [card_erase_of_mem huminT]
          _ = ∑ _u ∈ T.erase umin, j umin := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ T.erase umin, j u := sum_le_sum fun u hu => humin_le u (mem_erase.mp hu).2
          _ ≤ p - 1 := her_lt
      have hT_card_ge2 : 2 ≤ T.card := by
        by_contra hlt; have h1 : T.card = 1 := by have := card_pos.mpr hTne; omega
        obtain ⟨u, rfl⟩ := card_eq_one.mp h1; rw [sum_singleton] at hTsum
        have := hT_jle u (mem_singleton_self u); omega
      have hT_bound : T.card + ∑ u ∈ T, j u ≤ 2 * p := by
        have hjm1 : 1 ≤ j umin := hT_jpos umin huminT
        have hjm_le : j umin ≤ p / 2 := hT_jle umin huminT
        by_cases h1 : j umin = 1
        · rw [h1, mul_one] at hprod_min; omega
        · have hj2 : 2 ≤ j umin := by omega
          have h2mul : (T.card - 1) * 2 ≤ p - 1 := le_trans (Nat.mul_le_mul_left _ hj2) hprod_min
          obtain ⟨t, ht⟩ := op; omega
      have hsc_T : subSumC p a (a + 1) v T = p * (T.card - 2) + (2 * p - T.card - ∑ u ∈ T, j u) := by
        have h1 : subSumC p a (a + 1) v T + ∑ u ∈ T, j u = T.card * (p - 1) := by
          unfold subSumC; rw [← sum_add_distrib]
          calc ∑ u ∈ T, (mixCoeff p a (a + 1) (v u) + j u)
              = ∑ _u ∈ T, (p - 1) := sum_congr rfl fun u _ => by
                have := mixCoeff_lt hp a (a + 1) (v u); dsimp [j, c]; omega
            _ = T.card * (p - 1) := by rw [sum_const, smul_eq_mul]
        have hmul : T.card * (p - 1) + T.card = T.card * p := by
          rw [← Nat.mul_add_one, show p - 1 + 1 = p by omega]
        have hmul2 : p * (T.card - 2) + 2 * p = T.card * p := by
          rw [mul_comm, ← Nat.add_mul, show T.card - 2 + 2 = T.card by omega]
        omega
      have hrem_lt : 2 * p - T.card - ∑ u ∈ T, j u < p := by omega
      have hiT : subI p a (a + 1) v T = 2 * p - T.card - ∑ u ∈ T, j u := by
        unfold subI; rw [hsc_T, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hqT : subQ p a (a + 1) v T = T.card - 2 := by
        unfold subQ; rw [hsc_T, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrem_lt, add_zero]
      refine ⟨T, hTsub.trans (filter_subset _ _), ⟨hTne, by rw [hiT]; omega⟩, ?_⟩
      unfold subMean
      rw [sum_eq_card_nsmul (b := a) (fun u hu => (mem_filter.mp ((filter_subset _ _) (hTsub hu))).2),
          nsmul_eq_mul, hqT, Nat.cast_sub hT_card_ge2]
      push_cast; linarith
  obtain ⟨Y₀, hY₀Xa, hY₀v, hY₀lt⟩ := hex_Y0
  -- Step 2: Take B' = max-card valid subset of Xa containing Y₀!
  let C1 := Xa.powerset.filter fun Y => Y₀ ⊆ Y ∧ ValidSub p a (a + 1) v Y
  have hC1ne : C1.Nonempty := ⟨Y₀, mem_filter.mpr ⟨mem_powerset.mpr hY₀Xa, subset_refl _, hY₀v⟩⟩
  obtain ⟨B', hB'C1, hB'max⟩ := exists_max_image C1 Finset.card hC1ne
  obtain ⟨hB'p, hY₀B', hB'v⟩ := mem_filter.mp hB'C1
  have hB'Xa : B' ⊆ Xa := mem_powerset.mp hB'p
  have hB'X : ∀ u ∈ B', v u ≠ a ∧ v u ≠ a + 1 := fun u hu => (mem_filter.mp (mem_filter.mp (hB'Xa hu)).1).2
  -- Show subMean B' < a (every u ∈ B' \ Y₀ has μ = a, so merging into Y₀ never increases μ!)
  have hB'_lt : subMean p a (a + 1) v B' < a := by
    have hsum_eq := validSub_sum hp hnd v hB'v
    have hvB' : ∑ u ∈ B', v u = (B'.card : ℤ) * a - ∑ u ∈ B', (j u : ℤ) := by
      rw [sum_congr rfl (fun u hu => hXa_val u (hB'Xa hu)), sum_sub_distrib, sum_const, nsmul_eq_mul]
    have htotB' : (B'.card : ℤ) + (subI p a (a + 1) v B' : ℤ) + (subJ p a (a + 1) v B' : ℤ) = (p : ℤ) := by
      unfold subJ; have := hB'v.2; omega
    have hdiff_B' : (p : ℤ) * (a - subMean p a (a + 1) v B') = (∑ u ∈ B', (j u : ℤ)) - (subJ p a (a + 1) v B' : ℤ) := by
      linear_combination hsum_eq - hvB' - a * htotB'
    have hsum_eq0 := validSub_sum hp hnd v hY₀v
    have hvY0 : ∑ u ∈ Y₀, v u = (Y₀.card : ℤ) * a - ∑ u ∈ Y₀, (j u : ℤ) := by
      rw [sum_congr rfl (fun u hu => hXa_val u (hY₀Xa hu)), sum_sub_distrib, sum_const, nsmul_eq_mul]
    have htot0 : (Y₀.card : ℤ) + (subI p a (a + 1) v Y₀ : ℤ) + (subJ p a (a + 1) v Y₀ : ℤ) = (p : ℤ) := by
      unfold subJ; have := hY₀v.2; omega
    have hdiff_0 : (p : ℤ) * (a - subMean p a (a + 1) v Y₀) = (∑ u ∈ Y₀, (j u : ℤ)) - (subJ p a (a + 1) v Y₀ : ℤ) := by
      linear_combination hsum_eq0 - hvY0 - a * htot0
    have h0_ge : (p : ℤ) ≤ ∑ u ∈ Y₀, (j u : ℤ) := by
      have : (p : ℤ) ≤ (p : ℤ) * (a - subMean p a (a + 1) v Y₀) := by nlinarith
      linarith
    have hmono : ∑ u ∈ Y₀, (j u : ℤ) ≤ ∑ u ∈ B', (j u : ℤ) :=
      sum_le_sum_of_subset_of_nonneg hY₀B' fun _ _ _ => by positivity
    have hjB'_lt : (subJ p a (a + 1) v B' : ℤ) < (p : ℤ) := by
      unfold subJ; have := card_pos.mpr hB'v.1; have := hB'v.2; omega
    nlinarith
  by_cases h1mB' : subI p a (a + 1) v B' ≤ ea ∨ subJ p a (a + 1) v B' ≤ eb
  · exact validSub_win_1move hp hv h2blocks (by omega) hnd ha hb hB'X hB'v
      (by rcases h1mB' with h | h; exact Or.inl ⟨h, by omega⟩; exact Or.inr ⟨h, by omega⟩) (hsafe1 B')
  push Not at h1mB'
  by_cases hXa_rem : (Xa \ B').Nonempty
  · obtain ⟨x, hx⟩ := hXa_rem
    obtain ⟨hxXa, hxB'⟩ := mem_sdiff.mp hx
    have hxX : v x ≠ a ∧ v x ≠ a + 1 := (mem_filter.mp (mem_filter.mp hxXa).1).2
    have hdis : Disjoint B' {x} := disjoint_singleton_right.mpr hxB'
    have hsx := validSub_single hp a (a + 1) v x
    have hinv : ¬ ValidSub p a (a + 1) v (B' ∪ {x}) := by
      intro hv'
      have hle := hB'max (B' ∪ {x}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hB'Xa (singleton_subset_iff.mpr hxXa)),
        hY₀B'.trans subset_union_left, hv'⟩)
      rw [card_union_of_disjoint hdis, card_singleton] at hle; omega
    rcases validSub_union_cases hp a (a + 1) v hdis hB'v hsx.1 with ⟨hi_lt, hj_lt, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
    · exact validSub_win_2move hp hv h2blocks (by omega) hnd hdis hB'X
        (fun u hu => by rw [mem_singleton.mp hu]; exact hxX) hB'v hsx.1
        (by rw [hsx.2.2.2, (mem_filter.mp hxXa).2]; omega) (by omega) (by omega) (hsafe2 B' {x})
    · exact absurd hv' hinv
    · exact absurd hv' hinv
  · -- B' = Xa! Now take B'' = max-card valid subset of X containing Xa!
    have hB'eq : B' = Xa := eq_of_subset_of_card_le hB'Xa (by
      have h0 := not_nonempty_iff_eq_empty.mp hXa_rem
      have h1 := card_sdiff_of_subset hB'Xa; rw [h0, card_empty] at h1; omega)
    let C2 := X.powerset.filter fun Y => Xa ⊆ Y ∧ ValidSub p a (a + 1) v Y
    have hC2ne : C2.Nonempty := ⟨Xa, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), subset_refl _, hB'eq ▸ hB'v⟩⟩
    obtain ⟨B'', hB''C2, hB''max⟩ := exists_max_image C2 Finset.card hC2ne
    obtain ⟨hB''p, hXaB'', hB''v⟩ := mem_filter.mp hB''C2
    have hB''Xsub : B'' ⊆ X := mem_powerset.mp hB''p
    have hB''X : ∀ u ∈ B'', v u ≠ a ∧ v u ≠ a + 1 := fun u hu => (mem_filter.mp (hB''Xsub hu)).2
    -- Prove subMean B'' < a algebraically!
    have hB''_lt : subMean p a (a + 1) v B'' < a := by
      have hsum_eq := validSub_sum hp hnd v hB''v
      have hdis_split : Disjoint Xa (B'' \ Xa) := disjoint_sdiff_self_right
      have hun_split : Xa ∪ (B'' \ Xa) = B'' := union_sdiff_of_subset hXaB''
      have hrem_Xb : B'' \ Xa ⊆ Xb := by
        intro u hu; obtain ⟨huB, huXa⟩ := mem_sdiff.mp hu
        have huX := hB''Xsub huB
        rw [← hXaXb_eq] at huX
        exact (mem_union.mp huX).resolve_left huXa
      have hv_split : ∑ u ∈ B'', v u = (B''.card : ℤ) * a - (∑ u ∈ Xa, (j u : ℤ)) +
          ∑ u ∈ B'' \ Xa, ((c u : ℤ) + 1) := by
        have hL : ∑ u ∈ B'', v u = (∑ u ∈ Xa, v u) + ∑ u ∈ B'' \ Xa, v u := by
          rw [← sum_union hdis_split, hun_split]
        rw [hL, sum_congr rfl (fun u hu => hXa_val u hu),
            sum_congr rfl (fun u hu => hXb_val u (hrem_Xb hu)),
            sum_sub_distrib, sum_const, nsmul_eq_mul,
            show ∑ u ∈ B'' \ Xa, (a + 1 + (c u : ℤ)) = ((B'' \ Xa).card : ℤ) * a + ∑ u ∈ B'' \ Xa, ((c u : ℤ) + 1) by
              rw [show (fun u => a + 1 + (c u : ℤ)) = (fun u => a + ((c u : ℤ) + 1)) by ext u; ring,
                  sum_add_distrib, sum_const, nsmul_eq_mul]]
        have hc : (Xa.card : ℤ) + ((B'' \ Xa).card : ℤ) = (B''.card : ℤ) := by
          exact_mod_cast (by rw [← card_union_of_disjoint hdis_split, hun_split] : Xa.card + (B'' \ Xa).card = B''.card)
        linear_combination a * hc
      have htotB'' : (B''.card : ℤ) + (subI p a (a + 1) v B'' : ℤ) + (subJ p a (a + 1) v B'' : ℤ) = (p : ℤ) := by
        unfold subJ; have := hB''v.2; omega
      have hle_xb : ∑ u ∈ B'' \ Xa, ((c u : ℤ) + 1) ≤ ∑ u ∈ Xb, ((c u : ℤ) + 1) :=
        sum_le_sum_of_subset_of_nonneg hrem_Xb fun _ _ _ => by positivity
      have hjB''_lt : (subJ p a (a + 1) v B'' : ℤ) < (p : ℤ) := by
        unfold subJ; have := card_pos.mpr hB''v.1; have := hB''v.2; omega
      have hdiff : (p : ℤ) * (a - subMean p a (a + 1) v B'') =
          (∑ u ∈ Xa, (j u : ℤ)) - (∑ u ∈ B'' \ Xa, ((c u : ℤ) + 1)) - (subJ p a (a + 1) v B'' : ℤ) := by
        linear_combination hsum_eq - hv_split - a * htotB''
      have hpos : (0 : ℤ) < (p : ℤ) * (a - subMean p a (a + 1) v B'') := by linarith
      nlinarith
    by_cases h1mB'' : subI p a (a + 1) v B'' ≤ ea ∨ subJ p a (a + 1) v B'' ≤ eb
    · exact validSub_win_1move hp hv h2blocks (by omega) hnd ha hb hB''X hB''v
        (by rcases h1mB'' with h | h; exact Or.inl ⟨h, by omega⟩; exact Or.inr ⟨h, by omega⟩) (hsafe1 B'')
    push Not at h1mB''
    have hB''_lt_X : B''.card < X.card := by
      have htot := hB''v.2; unfold subJ at h1mB''; omega
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_sdiff_of_subset hB''Xsub]; omega : 0 < (X \ B'').card)
    obtain ⟨hyX, hyB''⟩ := mem_sdiff.mp hy
    have hyXb : y ∈ Xb := by
      rw [← hXaXb_eq] at hyX; exact (mem_union.mp hyX).resolve_left fun h => hyB'' (hXaB'' h)
    have hdis : Disjoint B'' {y} := disjoint_singleton_right.mpr hyB''
    have hsy := validSub_single hp a (a + 1) v y
    have hinv : ¬ ValidSub p a (a + 1) v (B'' ∪ {y}) := by
      intro hv'
      have hle := hB''max (B'' ∪ {y}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hB''Xsub (singleton_subset_iff.mpr hyX)),
        hXaB''.trans subset_union_left, hv'⟩)
      rw [card_union_of_disjoint hdis, card_singleton] at hle; omega
    rcases validSub_union_cases hp a (a + 1) v hdis hB''v hsy.1 with ⟨hi_lt, hj_lt, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
    · exact validSub_win_2move hp hv h2blocks (by omega) hnd hdis hB''X
        (fun u hu => by rw [mem_singleton.mp hu]; exact (mem_filter.mp hyX).2) hB''v hsy.1
        (by rw [hsy.2.2.2, (mem_filter.mp hyXb).2]; omega) (by omega) (by omega) (hsafe2 B'' {y})
    · exact absurd hv' hinv
    · exact absurd hv' hinv

lemma two_blocks_all_ab {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = 1)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hbr : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      mixMean p a b (v u) = a ∨ mixMean p a b (v u) = b)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2)) :
    Descends p q n v := by
  by_cases hXemp : ∀ u : Fin n, v u = a ∨ v u = b
  · exact two_blocks_X_empty hp hq op hpq hn hv hgcd hab ha0 hb0 hnd ha hb hXemp
  push Not at hXemp
  obtain ⟨x₀, hx₀a, hx₀b⟩ := hXemp
  have hdvd_all : ∀ u : Fin n, (b - a) ∣ (v u - a) := by
    intro u
    by_cases hua : v u = a
    · rw [hua, sub_self]; exact dvd_zero _
    by_cases hub : v u = b
    · rw [hub]
    rcases hbr u hua hub with hma | hmb
    · have hspec := mixMean_spec hp hnd (v u); have hclt := mixCoeff_lt hp a b (v u)
      rw [hma] at hspec
      have hsum : (mixCoeff p a b (v u) : ℤ) + ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      exact ⟨-(((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ)), by linear_combination -hspec - a * hsum⟩
    · have hspec := mixMean_spec hp hnd (v u); have hclt := mixCoeff_lt hp a b (v u)
      rw [hmb] at hspec
      have hsum : (mixCoeff p a b (v u) : ℤ) + ((p - 1 - mixCoeff p a b (v u) : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      exact ⟨(mixCoeff p a b (v u) : ℤ) + 1, by linear_combination -hspec - b * hsum⟩
  have hdvd_na : (b - a) ∣ (n : ℤ) * a := by
    have h1 : (n : ℤ) * a = -(∑ u : Fin n, (v u - a)) := by
      rw [sum_sub_distrib, hv.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1]; exact dvd_neg.mpr (Finset.dvd_sum fun u _ => hdvd_all u)
  have hcop : Nat.Coprime (b - a).natAbs a.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (b - a).natAbs a.natAbs ∣ Finset.univ.gcd (fun i => (v i).natAbs) := by
      apply Finset.dvd_gcd; intro u _
      have hd1 : (Nat.gcd (b - a).natAbs a.natAbs : ℤ) ∣ v u - a :=
        dvd_trans (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) (hdvd_all u)
      have hd2 : (Nat.gcd (b - a).natAbs a.natAbs : ℤ) ∣ a :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Int.natCast_dvd.mp (by have := dvd_add hd1 hd2; simpa using this)
    rw [hgcd] at hd; exact Nat.dvd_one.mp hd
  have hdn : (b - a).natAbs ∣ n :=
    hcop.dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_na)
  have hall_q : ∀ r : ℕ, r.Prime → r ∣ (b - a).natAbs → r = q := by
    intro r hrp hrd; by_contra hrneq
    have hrnep : r ≠ p := fun h => hnd (Int.natCast_dvd.mpr (h ▸ hrd))
    have hrF : r ∈ FSet p q n :=
      mem_erase.mpr ⟨hrneq, mem_erase.mpr ⟨hrnep, Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd hdn, by omega⟩⟩⟩
    obtain ⟨u₁, u₂, hu12⟩ := hv.2.1 r hrF
    have hall : ∀ u, (v u : ZMod r) = a := fun u => by
      apply sub_eq_zero.mp; rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (Int.natCast_dvd.mpr hrd) (hdvd_all u))
    exact hu12 ((hall u₁).trans (hall u₂).symm)
  have hF_ne : ∀ r ∈ FSet p q n, (a : ZMod r) ≠ (b : ZMod r) := by
    intro r hr heq
    obtain ⟨hrp, _, _, hrneq⟩ := mem_FSet_props hr
    have hd : (r : ℤ) ∣ b - a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr heq.symm)
    exact hrneq (hall_q r hrp (Int.natCast_dvd.mp hd))
  by_cases hq_ba : q ∣ (b - a).natAbs
  · exact two_blocks_q_congruent hp hq op hpq hn hv hab ha hb
      (fun u => dvd_trans (Int.natCast_dvd.mpr hq_ba) (hdvd_all u))
      (dvd_trans hq_ba hdn) hF_ne hx₀a hx₀b
  · have hba1 : b = a + 1 := by
      have hnat1 : (b - a).natAbs = 1 := by
        by_contra hne1; obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
        exact hq_ba (hall_q r hrp hrd ▸ hrd)
      omega
    subst hba1
    by_cases ha1 : 1 ≤ a
    · exact two_blocks_all_ab_D1_pos hp op hn hv h2blocks ha1 ha hb hF_ne hbr hsingle
    · apply descends_neg
      have hneg_eq : -(a + 1) + 1 = -a := by ring
      have hnd' : ¬((p : ℤ) ∣ (a + 1) - a) := by
        have := hp.two_le; rw [show (a + 1) - a = 1 by ring]; intro h; have := Int.le_of_dvd (by omega) h; omega
      have hneg1 : 1 ≤ -(a + 1) := by omega
      refine two_blocks_all_ab_D1_pos hp op hn (inv_neg hv) ?_ hneg1
        (by rw [valCount_neg]; exact hb) (by rw [hneg_eq, valCount_neg]; exact ha) ?_ ?_ ?_
      · intro z hz1 hz2
        have h := h2blocks (-z) (by omega) (by omega); rwa [← valCount_neg, neg_neg] at h
      · intro r hr heq; apply hF_ne r hr; rw [hneg_eq] at heq; push_cast at heq ⊢; exact (neg_inj.mp heq).symm
      · intro u hu1 hu2; rw [hneg_eq] at hu2 ⊢
        rcases hbr u (by omega) (by omega) with hma | hmb
        · right; rw [mixMean_neg hp hnd' (v u), hma]
        · left; rw [mixMean_neg hp hnd' (v u), hmb]
      · intro u hu1 hu2; rw [hneg_eq] at hu2 ⊢
        have hs := hsingle u (by omega) (by omega)
        have hclt := mixCoeff_lt hp a (a + 1) (v u)
        have hp2 := hp.two_le
        rw [mixCoeff_neg hp hnd' (v u), mixMean_neg hp hnd' (v u), valCount_neg, valCount_neg]
        constructor
        · intro hne; have := hs.2 (by omega); omega
        · intro hne; have := hs.1 (by omega); omega

/- =========================================================================
   Theorem 3.5.B: Maximal-Block Combinatorial Engine (cSum .. maximal_block_comb)
   ========================================================================= -/
def cSum {α : Type*} (c : α → ℕ) (Y : Finset α) : ℕ := ∑ u ∈ Y, c u
def cI {α : Type*} (p : ℕ) (c : α → ℕ) (Y : Finset α) : ℕ := cSum c Y % p
def cQ {α : Type*} (p : ℕ) (c : α → ℕ) (Y : Finset α) : ℕ := cSum c Y / p
def cJ {α : Type*} (p : ℕ) (c : α → ℕ) (Y : Finset α) : ℕ := p - Y.card - cI p c Y
def cMean {α : Type*} (p : ℕ) (a b : ℤ) (c : α → ℕ) (μ : α → ℤ) (Y : Finset α) : ℤ :=
  (∑ u ∈ Y, μ u) - (cQ p c Y : ℤ) * a - ((Y.card : ℤ) - 1 - (cQ p c Y : ℤ)) * b
def cValid {α : Type*} (p : ℕ) (c : α → ℕ) (Y : Finset α) : Prop :=
  Y.Nonempty ∧ Y.card + cI p c Y ≤ p

lemma cSum_eq {α : Type*} (p : ℕ) (c : α → ℕ) (Y : Finset α) :
    cSum c Y = p * cQ p c Y + cI p c Y := (Nat.div_add_mod _ _).symm

lemma cSingle {α : Type*} [DecidableEq α] {p : ℕ} (_hp : 0 < p) (a b : ℤ)
    {c : α → ℕ} (hc : ∀ u, c u < p) (μ : α → ℤ) (x : α) :
    cValid p c {x} ∧ cI p c {x} = c x ∧ cJ p c {x} = p - 1 - c x ∧ cMean p a b c μ {x} = μ x := by
  have hclt := hc x
  have hsc : cSum c {x} = c x := by simp [cSum]
  have hi : cI p c {x} = c x := by change cSum c {x} % p = _; rw [hsc, Nat.mod_eq_of_lt hclt]
  have hq : cQ p c {x} = 0 := by change cSum c {x} / p = _; rw [hsc, Nat.div_eq_of_lt hclt]
  refine ⟨⟨singleton_nonempty x, by rw [card_singleton, hi]; omega⟩, hi, ?_, ?_⟩
  · unfold cJ; rw [card_singleton, hi]
  · unfold cMean; rw [sum_singleton, hq, card_singleton]; ring

lemma cUnion_cases {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p) (a b : ℤ)
    (c : α → ℕ) (μ : α → ℤ) {Y₁ Y₂ : Finset α}
    (hdis : Disjoint Y₁ Y₂) (h1 : cValid p c Y₁) (h2 : cValid p c Y₂) :
    (cI p c Y₁ + cI p c Y₂ < p ∧ cJ p c Y₁ + cJ p c Y₂ < p ∧ ¬ cValid p c (Y₁ ∪ Y₂)) ∨
    (cI p c Y₁ + cI p c Y₂ < p ∧ p ≤ cJ p c Y₁ + cJ p c Y₂ ∧ cValid p c (Y₁ ∪ Y₂) ∧
      cI p c (Y₁ ∪ Y₂) = cI p c Y₁ + cI p c Y₂ ∧
      cJ p c (Y₁ ∪ Y₂) = cJ p c Y₁ + cJ p c Y₂ - p ∧
      cMean p a b c μ (Y₁ ∪ Y₂) = cMean p a b c μ Y₁ + cMean p a b c μ Y₂ - b) ∨
    (p ≤ cI p c Y₁ + cI p c Y₂ ∧ cValid p c (Y₁ ∪ Y₂) ∧
      cI p c (Y₁ ∪ Y₂) = cI p c Y₁ + cI p c Y₂ - p ∧
      cJ p c (Y₁ ∪ Y₂) = cJ p c Y₁ + cJ p c Y₂ ∧
      cMean p a b c μ (Y₁ ∪ Y₂) = cMean p a b c μ Y₁ + cMean p a b c μ Y₂ - a) := by
  have hi1 : cI p c Y₁ < p := Nat.mod_lt _ hp
  have hi2 : cI p c Y₂ < p := Nat.mod_lt _ hp
  have hsc : cSum c (Y₁ ∪ Y₂) = cSum c Y₁ + cSum c Y₂ := sum_union hdis
  have hcard : (Y₁ ∪ Y₂).card = Y₁.card + Y₂.card := card_union_of_disjoint hdis
  have hsum : cSum c (Y₁ ∪ Y₂) = p * (cQ p c Y₁ + cQ p c Y₂) + (cI p c Y₁ + cI p c Y₂) := by
    rw [hsc, cSum_eq p c Y₁, cSum_eq p c Y₂]; ring
  have hJ1 : Y₁.card + cI p c Y₁ + cJ p c Y₁ = p := by unfold cJ; have := h1.2; omega
  have hJ2 : Y₂.card + cI p c Y₂ + cJ p c Y₂ = p := by unfold cJ; have := h2.2; omega
  by_cases hI : cI p c Y₁ + cI p c Y₂ < p
  · have hi_u : cI p c (Y₁ ∪ Y₂) = cI p c Y₁ + cI p c Y₂ := by
      change cSum c (Y₁ ∪ Y₂) % p = _; rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hI]
    have hq_u : cQ p c (Y₁ ∪ Y₂) = cQ p c Y₁ + cQ p c Y₂ := by
      change cSum c (Y₁ ∪ Y₂) / p = _; rw [hsum, Nat.mul_add_div hp, Nat.div_eq_of_lt hI, add_zero]
    by_cases hJ : cJ p c Y₁ + cJ p c Y₂ < p
    · left; refine ⟨hI, hJ, fun hv => ?_⟩; have := hv.2; rw [hcard, hi_u] at this; omega
    · right; left
      refine ⟨hI, by omega, ⟨h1.1.mono subset_union_left, by rw [hcard, hi_u]; omega⟩,
        hi_u, by unfold cJ; rw [hcard, hi_u]; omega, ?_⟩
      unfold cMean; rw [sum_union hdis, hq_u, hcard]; push_cast; ring
  · right; right
    have hrem : cI p c Y₁ + cI p c Y₂ - p < p := by omega
    have hsum2 : cSum c (Y₁ ∪ Y₂) = p * (cQ p c Y₁ + cQ p c Y₂ + 1) + (cI p c Y₁ + cI p c Y₂ - p) := by
      rw [hsum, Nat.mul_succ]; omega
    have hi_u : cI p c (Y₁ ∪ Y₂) = cI p c Y₁ + cI p c Y₂ - p := by
      change cSum c (Y₁ ∪ Y₂) % p = _; rw [hsum2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hq_u : cQ p c (Y₁ ∪ Y₂) = cQ p c Y₁ + cQ p c Y₂ + 1 := by
      change cSum c (Y₁ ∪ Y₂) / p = _; rw [hsum2, Nat.mul_add_div hp, Nat.div_eq_of_lt hrem, add_zero]
    refine ⟨by omega, ⟨h1.1.mono subset_union_left, by rw [hcard, hi_u]; omega⟩,
      hi_u, by unfold cJ; rw [hcard, hi_u]; omega, ?_⟩
    unfold cMean; rw [sum_union hdis, hq_u, hcard]; push_cast; ring

lemma cUnion_of_inv_pair {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p) (a b : ℤ)
    {c : α → ℕ} (hc : ∀ u, c u < p) (μ : α → ℤ) {B : Finset α} {y₁ y₂ : α}
    (hB : cValid p c B) (hiB : 1 ≤ cI p c B) (hjB : 1 ≤ cJ p c B)
    (hy1 : y₁ ∉ B) (hy2 : y₂ ∉ B) (h12 : y₁ ≠ y₂) (hinv : ¬ cValid p c {y₁, y₂}) :
    cValid p c (B ∪ {y₁, y₂}) ∧ cI p c (B ∪ {y₁, y₂}) = cI p c B - 1 ∧
      cJ p c (B ∪ {y₁, y₂}) = cJ p c B - 1 := by
  have hs1 := cSingle hp a b hc μ y₁
  have hs2 := cSingle hp a b hc μ y₂
  have hdis12 : Disjoint ({y₁} : Finset α) {y₂} := disjoint_singleton.mpr h12
  have hun : ({y₁} : Finset α) ∪ {y₂} = {y₁, y₂} := by ext u; simp only [mem_union, mem_insert, mem_singleton]
  have hcases := cUnion_cases hp a b c μ hdis12 hs1.1 hs2.1
  rw [hun] at hcases
  rcases hcases with ⟨hi12, hj12, _⟩ | ⟨_, _, hv, _⟩ | ⟨_, hv, _⟩
  · have hc1 := hc y₁; have hc2 := hc y₂
    rw [hs1.2.1, hs2.2.1] at hi12; rw [hs1.2.2.1, hs2.2.2.1] at hj12
    have hsum_c : c y₁ + c y₂ = p - 1 := by omega
    have hdisB : Disjoint B {y₁, y₂} := by
      rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
      · exact hy1
      · rw [mem_singleton.mp h]; exact hy2
    have hsc : cSum c (B ∪ {y₁, y₂}) = p * (cQ p c B + 1) + (cI p c B - 1) := by
      rw [show cSum c (B ∪ {y₁, y₂}) = cSum c B + cSum c {y₁, y₂} from sum_union hdisB, cSum_eq p c B]
      have hsc12 : cSum c {y₁, y₂} = c y₁ + c y₂ := by unfold cSum; rw [sum_pair h12]
      rw [hsc12, hsum_c, Nat.mul_succ]; omega
    have hiBlt : cI p c B < p := Nat.mod_lt _ hp
    have hi_u : cI p c (B ∪ {y₁, y₂}) = cI p c B - 1 := by
      change cSum c (B ∪ {y₁, y₂}) % p = _; rw [hsc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcard_u : (B ∪ {y₁, y₂}).card = B.card + 2 := by rw [card_union_of_disjoint hdisB, card_pair h12]
    have hJB : B.card + cI p c B + cJ p c B = p := by unfold cJ; have := hB.2; omega
    refine ⟨⟨hB.1.mono subset_union_left, by rw [hcard_u, hi_u]; omega⟩, hi_u, ?_⟩
    unfold cJ; rw [hcard_u, hi_u]; omega
  · exact absurd hv hinv
  · exact absurd hv hinv

lemma cDual {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p) (a b : ℤ)
    {c : α → ℕ} (hc : ∀ u, c u < p) (μ : α → ℤ) (Y : Finset α) (hY : cValid p c Y) :
    let c' : α → ℕ := fun u => p - 1 - c u
    let μ' : α → ℤ := fun u => -μ u
    cValid p c' Y ∧ cI p c' Y = cJ p c Y ∧ cJ p c' Y = cI p c Y ∧
      cMean p (-b) (-a) c' μ' Y = -(cMean p a b c μ Y) := by
  intro c' μ'
  have hYne : 1 ≤ Y.card := card_pos.mpr hY.1
  have hi_lt : cI p c Y < p := Nat.mod_lt _ hp
  have htot : Y.card + cI p c Y + cJ p c Y = p := by unfold cJ; have := hY.2; omega
  have hle_sum : cSum c Y ≤ Y.card * (p - 1) := by
    unfold cSum
    calc ∑ u ∈ Y, c u ≤ ∑ _u ∈ Y, (p - 1) := sum_le_sum fun u _ => by have := hc u; omega
      _ = Y.card * (p - 1) := by rw [sum_const, smul_eq_mul]
  have hsum_add : cSum c Y + cSum c' Y = Y.card * (p - 1) := by
    unfold cSum; rw [← sum_add_distrib]
    calc ∑ u ∈ Y, (c u + c' u) = ∑ _u ∈ Y, (p - 1) := sum_congr rfl fun u _ => by dsimp [c']; have := hc u; omega
      _ = Y.card * (p - 1) := by rw [sum_const, smul_eq_mul]
  have hq_le : cQ p c Y ≤ Y.card - 1 := by
    have h1 := cSum_eq p c Y
    have h2 : p * cQ p c Y ≤ Y.card * (p - 1) := by omega
    have h3 : Y.card * (p - 1) + Y.card = Y.card * p := by rw [← Nat.mul_add_one, show p - 1 + 1 = p by omega]
    by_contra hgt
    have hge : Y.card ≤ cQ p c Y := by omega
    have := Nat.mul_le_mul_left p hge
    rw [mul_comm p Y.card] at this; omega
  have hsc' : cSum c' Y = p * (Y.card - 1 - cQ p c Y) + cJ p c Y := by
    have h1 := cSum_eq p c Y
    have h2 : Y.card * (p - 1) + Y.card = Y.card * p := by rw [← Nat.mul_add_one, show p - 1 + 1 = p by omega]
    have h3 : p * (Y.card - 1 - cQ p c Y) + p * cQ p c Y + p = Y.card * p := by
      rw [← mul_add, ← Nat.mul_add_one, show Y.card - 1 - cQ p c Y + cQ p c Y + 1 = Y.card by omega, mul_comm]
    omega
  have hj_lt : cJ p c Y < p := by omega
  have hi' : cI p c' Y = cJ p c Y := by
    change cSum c' Y % p = _; rw [hsc', Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
  have hq' : cQ p c' Y = Y.card - 1 - cQ p c Y := by
    change cSum c' Y / p = _; rw [hsc', Nat.mul_add_div hp, Nat.div_eq_of_lt hj_lt, add_zero]
  refine ⟨⟨hY.1, by rw [hi']; omega⟩, hi', by unfold cJ; rw [hi']; omega, ?_⟩
  unfold cMean
  rw [hq', show ∑ u ∈ Y, μ' u = -(∑ u ∈ Y, μ u) by simp [μ', sum_neg_distrib]]
  have hcast : ((Y.card - 1 - cQ p c Y : ℕ) : ℤ) = (Y.card : ℤ) - 1 - (cQ p c Y : ℤ) := by omega
  rw [hcast]; ring

/- Helper 1: J and μ identities for valid W ⊇ U where every u ∈ W \ U has μ u = a! -/
lemma cRel_supset {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p) (a b : ℤ)
    {c : α → ℕ} (hc : ∀ u, c u < p) {μ : α → ℤ} {U W : Finset α}
    (hUW : U ⊆ W) (hUv : cValid p c U) (hWv : cValid p c W)
    (hμ_diff : ∀ u ∈ W \ U, μ u = a) :
    cQ p c W ≤ cQ p c U + (W \ U).card ∧
    cJ p c W + ((W \ U).card + cQ p c U - cQ p c W) * p =
      cJ p c U + ∑ u ∈ W \ U, (p - 1 - c u) ∧
    cMean p a b c μ W = cMean p a b c μ U -
      (((W \ U).card + cQ p c U - cQ p c W : ℕ) : ℤ) * (b - a) := by
  have hdisW : Disjoint U (W \ U) := disjoint_sdiff_self_right
  have hunW : U ∪ (W \ U) = W := union_sdiff_of_subset hUW
  have hsc_W : cSum c W = cSum c U + cSum c (W \ U) := by unfold cSum; rw [← sum_union hdisW, hunW]
  have hsum_cj : cSum c (W \ U) + ∑ u ∈ W \ U, (p - 1 - c u) = (W \ U).card * (p - 1) := by
    unfold cSum; rw [← sum_add_distrib]
    calc ∑ u ∈ W \ U, (c u + (p - 1 - c u)) = ∑ _u ∈ W \ U, (p - 1) :=
          sum_congr rfl fun u _ => by have := hc u; omega
      _ = (W \ U).card * (p - 1) := by rw [sum_const, smul_eq_mul]
  have hcardW : W.card = U.card + (W \ U).card := by rw [← card_union_of_disjoint hdisW, hunW]
  have htotW : W.card + cI p c W + cJ p c W = p := by unfold cJ; have := hWv.2; omega
  have htotU : U.card + cI p c U + cJ p c U = p := by unfold cJ; have := hUv.2; omega
  have hiW_lt : cI p c W < p := Nat.mod_lt _ hp
  have hiU_lt : cI p c U < p := Nat.mod_lt _ hp
  have hmul_S : (W \ U).card * (p - 1) + (W \ U).card = (W \ U).card * p := by
    rw [← Nat.mul_add_one, show p - 1 + 1 = p by omega]
  have hq_le : cQ p c W ≤ cQ p c U + (W \ U).card := by
    have h1 := cSum_eq p c W; have h2 := cSum_eq p c U
    by_contra hgt
    have hge : cQ p c U + (W \ U).card + 1 ≤ cQ p c W := by omega
    have hmul := Nat.mul_le_mul_left p hge
    rw [Nat.mul_add, Nat.mul_add, mul_one, mul_comm p (W \ U).card] at hmul; omega
  have hJ_eq : cJ p c W + ((W \ U).card + cQ p c U - cQ p c W) * p =
      cJ p c U + ∑ u ∈ W \ U, (p - 1 - c u) := by
    have h1 := cSum_eq p c W; have h2 := cSum_eq p c U
    have hm1 : ((W \ U).card + cQ p c U - cQ p c W) * p + cQ p c W * p =
        (W \ U).card * p + cQ p c U * p := by
      rw [← add_mul, ← add_mul, show (W \ U).card + cQ p c U - cQ p c W + cQ p c W = (W \ U).card + cQ p c U by omega]
    rw [mul_comm p (cQ p c W)] at h1; rw [mul_comm p (cQ p c U)] at h2; omega
  refine ⟨hq_le, hJ_eq, ?_⟩
  have hsum_μ : ∑ u ∈ W, μ u = (∑ u ∈ U, μ u) + ∑ u ∈ W \ U, μ u := by rw [← sum_union hdisW, hunW]
  unfold cMean
  rw [hsum_μ, sum_eq_card_nsmul (b := a) hμ_diff, nsmul_eq_mul, hcardW]
  have hcast : (((W \ U).card + cQ p c U - cQ p c W : ℕ) : ℤ) =
      ((W \ U).card : ℤ) + (cQ p c U : ℤ) - (cQ p c W : ℤ) := by omega
  rw [hcast]; push_cast; ring

/- Helper 2: Minimal-T contradiction for BETA and ALPHA Case 2! -/
lemma cMinimal_T_contra {α : Type*} [DecidableEq α] {p ea eb : ℕ} (hp : 0 < p)
    {c : α → ℕ} (hc : ∀ u, c u < p) {Z B : Finset α} {xstar : α}
    (hBZ' : B ⊆ Z.erase xstar) (hB : cValid p c B)
    (hBmax : ∀ W : Finset α, W ⊆ Z.erase xstar → cValid p c W → W.card ≤ B.card)
    (hR_j : ∀ y ∈ Z.erase xstar \ B, cJ p c B + (p - 1 - c y) < p)
    (hR_pair_j : ∀ u ∈ Z.erase xstar \ B, ∀ w ∈ Z.erase xstar \ B, u ≠ w → (p - 1 - c u) + (p - 1 - c w) ≤ p - 1)
    {W : Finset α} {y : α} (hB₁W : B ∪ {xstar} ⊆ W) (hWZ : W ⊆ Z) (hWv : cValid p c W)
    (hyZW : y ∈ Z \ W) (hiW : ea + 1 ≤ cI p c W) (hjWy : p + eb ≤ cJ p c W + (p - 1 - c y))
    (hsum_ge : p ≤ cJ p c B + ∑ u ∈ (W \ (B ∪ {xstar})) ∪ {y}, (p - 1 - c u)) : False := by
  classical
  let R := Z.erase xstar \ B
  let B₁ := B ∪ {xstar}
  obtain ⟨hyZ, hyW⟩ := mem_sdiff.mp hyZW
  have hxB : xstar ∉ B := fun h => notMem_erase xstar Z (hBZ' h)
  have hdis_Bx : Disjoint B {xstar} := disjoint_singleton_right.mpr hxB
  have htotB : B.card + cI p c B + cJ p c B = p := by unfold cJ; have := hB.2; omega
  let S' := (W \ B₁) ∪ {y}
  have hS'R : S' ⊆ R := by
    intro u hu
    rcases mem_union.mp hu with hu1 | hu2
    · obtain ⟨huW, huB₁⟩ := mem_sdiff.mp hu1
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => huB₁ (mem_union_right _ (mem_singleton.mpr h)), hWZ huW⟩,
        fun h => huB₁ (mem_union_left _ h)⟩
    · rw [mem_singleton.mp hu2]
      have hyB₁ : y ∉ B₁ := fun h => hyW (hB₁W h)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hyB₁ (mem_union_right _ (mem_singleton.mpr h)), hyZ⟩,
        fun h => hyB₁ (mem_union_left _ h)⟩
  have hy_not_WB1 : y ∉ W \ B₁ := fun h => hyW (mem_sdiff.mp h).1
  have hS'card : S'.card = W.card - B.card := by
    have hdis1 : Disjoint (W \ B₁) {y} := disjoint_singleton_right.mpr hy_not_WB1
    have hB1c : B₁.card = B.card + 1 := by rw [card_union_of_disjoint hdis_Bx, card_singleton]
    have hB1le : B₁.card ≤ W.card := card_le_card hB₁W
    rw [card_union_of_disjoint hdis1, card_singleton, card_sdiff_of_subset hB₁W, hB1c]; omega
  let Tset := S'.powerset.filter fun T => p ≤ cJ p c B + ∑ u ∈ T, (p - 1 - c u)
  have hTne : Tset.Nonempty := ⟨S', mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), hsum_ge⟩⟩
  obtain ⟨T, hTT, hTmin⟩ := exists_min_image Tset Finset.card hTne
  obtain ⟨hTp, hTge⟩ := mem_filter.mp hTT
  have hTS' : T ⊆ S' := mem_powerset.mp hTp
  have hTR : T ⊆ R := hTS'.trans hS'R
  have hTcard2 : 2 ≤ T.card := by
    by_contra hlt
    by_cases h0 : T.card = 0
    · rw [card_eq_zero.mp h0, sum_empty, add_zero] at hTge
      have : cJ p c B < p := by have := card_pos.mpr hB.1; omega
      omega
    · have h1 : T.card = 1 := by omega
      obtain ⟨w, rfl⟩ := card_eq_one.mp h1; rw [sum_singleton] at hTge
      have := hR_j w (hTR (mem_singleton_self w)); omega
  obtain ⟨u, huT, huy⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) y
  have her_lt : cJ p c B + ∑ w ∈ T.erase u, (p - 1 - c w) ≤ p - 1 := by
    by_contra hge
    have hmem : T.erase u ∈ Tset := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hTS'), by omega⟩
    have hle := hTmin (T.erase u) hmem; rw [card_erase_of_mem huT] at hle; omega
  have hsum_T : ∑ w ∈ T, (p - 1 - c w) = ∑ w ∈ T.erase u, (p - 1 - c w) + (p - 1 - c u) := by
    rw [add_comm]; exact (add_sum_erase T (fun w => p - 1 - c w) huT).symm
  let J := cJ p c B + ∑ w ∈ T, (p - 1 - c w) - p
  have hJ_le : J ≤ (p - 1 - c u) - 1 := by dsimp [J]; omega
  have hdisBT : Disjoint B T := by rw [disjoint_right]; intro w hw; exact (mem_sdiff.mp (hTR hw)).2
  have hBT_inv : ¬ cValid p c (B ∪ T) := by
    intro hv; have hle := hBmax (B ∪ T) (union_subset hBZ' (hTR.trans sdiff_subset)) hv
    rw [card_union_of_disjoint hdisBT] at hle; omega
  have hBT_ge : p + 1 ≤ J + B.card + T.card := by
    by_contra hle
    have hsum_BT : cSum c (B ∪ T) = p * (cQ p c B + T.card - 1) + (p - (J + B.card + T.card)) := by
      have hsc1 : cSum c (B ∪ T) = cSum c B + cSum c T := sum_union hdisBT
      have hsc2 : cSum c T + ∑ w ∈ T, (p - 1 - c w) = T.card * (p - 1) := by
        unfold cSum; rw [← sum_add_distrib]
        calc ∑ w ∈ T, (c w + (p - 1 - c w)) = ∑ _w ∈ T, (p - 1) :=
              sum_congr rfl fun w _ => by have := hc w; omega
          _ = T.card * (p - 1) := by rw [sum_const, smul_eq_mul]
      have hB1 := cSum_eq p c B
      have hmulT : T.card * (p - 1) + T.card = T.card * p := by
        rw [← Nat.mul_add_one, show p - 1 + 1 = p by omega]
      have hmulB : p * (cQ p c B + T.card - 1) + p = p * cQ p c B + T.card * p := by
        rw [← Nat.mul_add_one, show cQ p c B + T.card - 1 + 1 = cQ p c B + T.card by omega, Nat.mul_add, mul_comm p T.card]
      dsimp [J] at hle ⊢; omega
    have hrem_lt : p - (J + B.card + T.card) < p := by omega
    have hiBT : cI p c (B ∪ T) = p - (J + B.card + T.card) := by
      change cSum c (B ∪ T) % p = _; rw [hsum_BT, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hcardBT : (B ∪ T).card = B.card + T.card := card_union_of_disjoint hdisBT
    exact hBT_inv ⟨hB.1.mono subset_union_left, by rw [hcardBT, hiBT]; omega⟩
  have hTle : T.card ≤ W.card - B.card := hS'card ▸ card_le_card hTS'
  have hBleW : B.card ≤ W.card := card_le_card (subset_union_left.trans hB₁W)
  have htotW : W.card + cI p c W + cJ p c W = p := by unfold cJ; have := hWv.2; omega
  have hpair := hR_pair_j u (hTR huT) y (hS'R (mem_union_right _ (mem_singleton_self y))) huy
  omega

/- Helper: no valid superset Y of B₁ inside Z can have μ(Y) < b ∧ μ(Y) ≠ a! -/
lemma cNo_lt_b {α : Type*} [DecidableEq α] {p ea eb : ℕ} (hp0 : 0 < p)
    {a b : ℤ} (hab : a < b) {c : α → ℕ} (hc : ∀ u, c u < p) {μ : α → ℤ}
    {Z B₁ : Finset α} (hZcard : Z.card = p - ea - eb)
    (hR_mu : ∀ u ∈ Z \ B₁, μ u = a)
    (H1 : ∀ Y : Finset α, Y ⊆ Z → cValid p c Y →
      (cMean p a b c μ Y ≠ a → ea + 1 ≤ cI p c Y) ∧
      (cMean p a b c μ Y ≠ b → eb + 1 ≤ cJ p c Y))
    (H2 : ∀ Y₁ Y₂ : Finset α, Y₁ ⊆ Z → Y₂ ⊆ Z → Disjoint Y₁ Y₂ →
      cValid p c Y₁ → cValid p c Y₂ → cMean p a b c μ Y₁ ≠ cMean p a b c μ Y₂ →
      p + ea ≤ cI p c Y₁ + cI p c Y₂ ∨ p + eb ≤ cJ p c Y₁ + cJ p c Y₂)
    {Y : Finset α} (hB₁Y : B₁ ⊆ Y) (hYZ : Y ⊆ Z) (hYv : cValid p c Y)
    (hYlt : cMean p a b c μ Y < b) (hYnea : cMean p a b c μ Y ≠ a) :
    False := by
  classical
  let Cset := Z.powerset.filter fun W => Y ⊆ W ∧ cValid p c W
  have hCne : Cset.Nonempty := ⟨Y, mem_filter.mpr ⟨mem_powerset.mpr hYZ, subset_refl _, hYv⟩⟩
  obtain ⟨C, hCC, hCmax⟩ := exists_max_image Cset Finset.card hCne
  obtain ⟨hCp, hYC, hCv⟩ := mem_filter.mp hCC
  have hCZ : C ⊆ Z := mem_powerset.mp hCp
  obtain ⟨_, _, hμC_eq⟩ := cRel_supset hp0 a b hc hYC hYv hCv fun u hu =>
    hR_mu u (mem_sdiff.mpr ⟨hCZ (mem_sdiff.mp hu).1, fun h => (mem_sdiff.mp hu).2 (hB₁Y h)⟩)
  set m : ℕ := (C \ Y).card + cQ p c Y - cQ p c C
  have hC_neb : cMean p a b c μ C ≠ b := by
    have hnn : (0 : ℤ) ≤ (m : ℤ) * (b - a) := mul_nonneg (Nat.cast_nonneg _) (by omega)
    linarith
  have hC_nea : cMean p a b c μ C ≠ a := by
    intro heq
    rcases lt_or_gt_of_ne hYnea with hlt | hgt
    · have hnn : (0 : ℤ) ≤ (m : ℤ) * (b - a) := mul_nonneg (Nat.cast_nonneg _) (by omega)
      linarith
    · have hm0 : m ≠ 0 := by intro h0; rw [h0, Nat.cast_zero, zero_mul, sub_zero] at hμC_eq; linarith
      have hmul : b - a ≤ (m : ℤ) * (b - a) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (m : ℤ) by omega) (by omega : (0 : ℤ) ≤ b - a)
        simpa using this
      linarith
  have hC_i : ea + 1 ≤ cI p c C := (H1 C hCZ hCv).1 hC_nea
  have hC_j : eb + 1 ≤ cJ p c C := (H1 C hCZ hCv).2 hC_neb
  have htotC : C.card + cI p c C + cJ p c C = p := by unfold cJ; have := hCv.2; omega
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_sdiff_of_subset hCZ]; omega : 0 < (Z \ C).card)
  obtain ⟨hyZ, hyC⟩ := mem_sdiff.mp hy
  have hy_mu : μ y = a := hR_mu y (mem_sdiff.mpr ⟨hyZ, fun h => hyC (hYC (hB₁Y h))⟩)
  have hdisCy : Disjoint C {y} := disjoint_singleton_right.mpr hyC
  have hsy := cSingle hp0 a b hc μ y
  have hinvCy : ¬ cValid p c (C ∪ {y}) := by
    intro hv; have hle := hCmax (C ∪ {y}) (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hCZ (singleton_subset_iff.mpr hyZ)), hYC.trans subset_union_left, hv⟩)
    rw [card_union_of_disjoint hdisCy, card_singleton] at hle; omega
  rcases cUnion_cases hp0 a b c μ hdisCy hCv hsy.1 with ⟨hi, hj, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
  · have h2 := H2 C {y} hCZ (singleton_subset_iff.mpr hyZ) hdisCy hCv hsy.1
      (by rw [hsy.2.2.2, hy_mu]; exact hC_nea)
    omega
  · exact absurd hv' hinvCy
  · exact absurd hv' hinvCy

/- Helper: ALPHA subcase (C = Z is valid with μ(Z) ≥ b)! -/
lemma maximal_block_muB_a_alpha {α : Type*} [DecidableEq α] {p ea eb : ℕ} (hp0 : 0 < p)
    {a b : ℤ} (hab : a < b) {c : α → ℕ} (hc : ∀ u, c u < p) {μ : α → ℤ}
    {Z B : Finset α} {xstar : α} (hZcard : Z.card = p - ea - eb) (hxZ : xstar ∈ Z)
    (hBZ' : B ⊆ Z.erase xstar) (hB : cValid p c B)
    (hBmax : ∀ W : Finset α, W ⊆ Z.erase xstar → cValid p c W → W.card ≤ B.card)
    (hR_prop : ∀ y ∈ Z.erase xstar \ B, cI p c B + c y < p ∧ cJ p c B + (p - 1 - c y) < p ∧ μ y = a)
    (hR_pair_j : ∀ u ∈ Z.erase xstar \ B, ∀ w ∈ Z.erase xstar \ B, u ≠ w →
      (p - 1 - c u) + (p - 1 - c w) ≤ p - 1)
    (hB₁v : cValid p c (B ∪ {xstar}))
    (hB₁_disj : (cI p c B + c xstar < p ∧ p ≤ cJ p c B + (p - 1 - c xstar) ∧
        cI p c (B ∪ {xstar}) = cI p c B + c xstar ∧ cJ p c (B ∪ {xstar}) = cJ p c B + (p - 1 - c xstar) - p ∧
        eb ≤ cJ p c (B ∪ {xstar}) ∧ cMean p a b c μ (B ∪ {xstar}) = a + μ xstar - b) ∨
      (p ≤ cI p c B + c xstar ∧
        cI p c (B ∪ {xstar}) = cI p c B + c xstar - p ∧ cJ p c (B ∪ {xstar}) = cJ p c B + (p - 1 - c xstar) ∧
        eb + 1 ≤ cJ p c (B ∪ {xstar}) ∧ cMean p a b c μ (B ∪ {xstar}) = μ xstar))
    (hcx_ge : ea + 1 ≤ c xstar) (hjx_ge : eb + 1 ≤ p - 1 - c xstar)
    (hZv : cValid p c Z) (hZgeb : b ≤ cMean p a b c μ Z)
    (H1 : ∀ Y : Finset α, Y ⊆ Z → cValid p c Y →
      (cMean p a b c μ Y ≠ a → ea + 1 ≤ cI p c Y) ∧
      (cMean p a b c μ Y ≠ b → eb + 1 ≤ cJ p c Y))
    (H2 : ∀ Y₁ Y₂ : Finset α, Y₁ ⊆ Z → Y₂ ⊆ Z → Disjoint Y₁ Y₂ →
      cValid p c Y₁ → cValid p c Y₂ → cMean p a b c μ Y₁ ≠ cMean p a b c μ Y₂ →
      p + ea ≤ cI p c Y₁ + cI p c Y₂ ∨ p + eb ≤ cJ p c Y₁ + cJ p c Y₂) :
    False := by
  classical
  set R := Z.erase xstar \ B
  set B₁ := B ∪ {xstar}
  have hBZ : B ⊆ Z := hBZ'.trans (erase_subset _ _)
  have hB₁Z : B₁ ⊆ Z := union_subset hBZ (singleton_subset_iff.mpr hxZ)
  have hZB1_eq : Z \ B₁ = R := by
    ext u; simp only [R, B₁, mem_sdiff, mem_erase, mem_union, mem_singleton]; tauto
  have hR_mu : ∀ u ∈ Z \ B₁, μ u = a := fun u hu => (hR_prop u (by rwa [← hZB1_eq])).2.2
  have htotZ : Z.card + cI p c Z + cJ p c Z = p := by unfold cJ; have := hZv.2; omega
  have hiZ_ge : ea + 1 ≤ cI p c Z := (H1 Z (subset_refl _) hZv).1 (by omega)
  have hjZ_lt : cJ p c Z ≤ eb - 1 := by omega
  have hμZ_eq : cMean p a b c μ Z = b := by
    by_contra hne; have := (H1 Z (subset_refl _) hZv).2 hne; omega
  obtain ⟨hqZ, hJZ_eq, hμZ_rel⟩ := cRel_supset hp0 a b hc hB₁Z hB₁v hZv hR_mu
  rw [hZB1_eq] at hqZ hJZ_eq hμZ_rel
  set mZ : ℕ := R.card + cQ p c B₁ - cQ p c Z
  have hB₁_jb : eb ≤ cJ p c B₁ := by rcases hB₁_disj with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega
  have hmZ_pos : 1 ≤ mZ := by
    by_contra h0; have hm0 : mZ = 0 := by omega
    rw [hm0, zero_mul, add_zero] at hJZ_eq; omega
  have hB₁_gtb : b < cMean p a b c μ B₁ := by
    have hpos : (0 : ℤ) < (mZ : ℤ) * (b - a) := mul_pos (by omega) (by omega)
    linarith
  have hi1_ge : ea + 1 ≤ cI p c B₁ := (H1 B₁ hB₁Z hB₁v).1 (by omega)
  have hj1_ge : eb + 1 ≤ cJ p c B₁ := (H1 B₁ hB₁Z hB₁v).2 (by omega)
  have htotB1 : B₁.card + cI p c B₁ + cJ p c B₁ = p := by unfold cJ; have := hB₁v.2; omega
  have hRne : R.Nonempty := by
    rw [← hZB1_eq]; exact card_pos.mp (by rw [card_sdiff_of_subset hB₁Z]; omega)
  by_cases hsumR : cJ p c B + ∑ u ∈ R, (p - 1 - c u) ≤ p - 1
  · rcases hB₁_disj with ⟨_, _, _, hj1_eq, _, _⟩ | ⟨_, hi1_eq, hj1_eq, _, _⟩
    · have h1 : p ≤ mZ * p := Nat.le_mul_of_pos_left p (by omega)
      have : p - 1 - c xstar ≤ p - 1 := by omega
      omega
    · have hmZ1 : mZ = 1 := by
        by_contra hne; have h2p : 2 * p ≤ mZ * p := Nat.mul_le_mul_right p (by omega)
        have : p - 1 - c xstar ≤ p - 1 := by omega
        omega
      rw [hmZ1, one_mul] at hJZ_eq
      obtain ⟨w, hwR⟩ := hRne
      have hle_sum : p - 1 - c w ≤ ∑ u ∈ R, (p - 1 - c u) :=
        single_le_sum (f := fun u => p - 1 - c u) (fun _ _ => Nat.zero_le _) hwR
      have hwB := (hR_prop w hwR).1
      have hsw := cSingle hp0 a b hc μ w
      have hw_not_B1 : w ∉ B₁ := (mem_sdiff.mp (hZB1_eq.symm ▸ hwR)).2
      have h2 := H2 B₁ {w} hB₁Z (singleton_subset_iff.mpr (mem_sdiff.mp (hZB1_eq.symm ▸ hwR)).1)
        (disjoint_singleton_right.mpr hw_not_B1) hB₁v hsw.1
        (by rw [hsw.2.2.2, (hR_prop w hwR).2.2]; omega)
      rw [hsw.2.1, hsw.2.2.1] at h2
      have hcx := hc xstar
      omega
  · push Not at hsumR
    let Dset := Z.powerset.filter fun Y => B₁ ⊆ Y ∧ cValid p c Y ∧ b < cMean p a b c μ Y
    have hDne : Dset.Nonempty := ⟨B₁, mem_filter.mpr ⟨mem_powerset.mpr hB₁Z, subset_refl _, hB₁v, hB₁_gtb⟩⟩
    obtain ⟨D, hDD, hDmax⟩ := exists_max_image Dset Finset.card hDne
    obtain ⟨hDp, hB₁D, hDv, hDgtb⟩ := mem_filter.mp hDD
    have hDZ : D ⊆ Z := mem_powerset.mp hDp
    have hiD : ea + 1 ≤ cI p c D := (H1 D hDZ hDv).1 (by omega)
    have hjD : eb + 1 ≤ cJ p c D := (H1 D hDZ hDv).2 (by omega)
    have htotD : D.card + cI p c D + cJ p c D = p := by unfold cJ; have := hDv.2; omega
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_sdiff_of_subset hDZ]; omega : 0 < (Z \ D).card)
    obtain ⟨hyZ, hyD⟩ := mem_sdiff.mp hy
    have hyR : y ∈ R := hZB1_eq ▸ mem_sdiff.mpr ⟨hyZ, fun h => hyD (hB₁D h)⟩
    have hdisDy : Disjoint D {y} := disjoint_singleton_right.mpr hyD
    have hsy := cSingle hp0 a b hc μ y
    have hDy_cases := cUnion_cases hp0 a b c μ hdisDy hDv hsy.1
    rw [hsy.2.1, hsy.2.2.1, hsy.2.2.2, (hR_prop y hyR).2.2] at hDy_cases
    rcases hDy_cases with ⟨hi, hj, _⟩ | ⟨hi, hj, hvDy, _, hjDy, hμDy⟩ | ⟨_, hvDy, _, _, hμDy⟩
    · have h2 := H2 D {y} hDZ (singleton_subset_iff.mpr hyZ) hdisDy hDv hsy.1
        (by rw [hsy.2.2.2, (hR_prop y hyR).2.2]; omega)
      rw [hsy.2.1, hsy.2.2.1] at h2; omega
    · have hDy_le : cMean p a b c μ (D ∪ {y}) ≤ b := by
        by_contra hgt
        have hle := hDmax (D ∪ {y}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hDZ (singleton_subset_iff.mpr hyZ)),
          hB₁D.trans subset_union_left, hvDy, by omega⟩)
        rw [card_union_of_disjoint hdisDy, card_singleton] at hle; omega
      have hDy_eqb : cMean p a b c μ (D ∪ {y}) = b := by
        by_contra hne
        exact cNo_lt_b hp0 hab hc hZcard hR_mu H1 H2
          (hB₁D.trans subset_union_left) (union_subset hDZ (singleton_subset_iff.mpr hyZ))
          hvDy (by omega) (by linarith)
      have hD_eq : cMean p a b c μ D = 2 * b - a := by omega
      have hjDy_ge : p + eb ≤ cJ p c D + (p - 1 - c y) := by
        have h2 := H2 D {y} hDZ (singleton_subset_iff.mpr hyZ) hdisDy hDv hsy.1
          (by rw [hsy.2.2.2, (hR_prop y hyR).2.2]; omega)
        rw [hsy.2.1, hsy.2.2.1] at h2; omega
      by_cases hsumD : p ≤ cJ p c B + ∑ u ∈ (D \ B₁) ∪ {y}, (p - 1 - c u)
      · exact cMinimal_T_contra hp0 hc hBZ' hB hBmax (fun u hu => (hR_prop u hu).2.1) hR_pair_j
          hB₁D hDZ hDv hy hiD hjDy_ge hsumD
      · push Not at hsumD
        obtain ⟨hqD, hJD_eq, hμD_rel⟩ := cRel_supset hp0 a b hc hB₁D hB₁v hDv
          fun u hu => hR_mu u (mem_sdiff.mpr ⟨hDZ (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩)
        set mD : ℕ := (D \ B₁).card + cQ p c B₁ - cQ p c D
        have hsum_un : ∑ u ∈ (D \ B₁) ∪ {y}, (p - 1 - c u) =
            (∑ u ∈ D \ B₁, (p - 1 - c u)) + (p - 1 - c y) := by
          rw [sum_union (disjoint_singleton_right.mpr fun h => hyD (mem_sdiff.mp h).1), sum_singleton]
        rw [hsum_un] at hsumD
        rcases hB₁_disj with ⟨_, _, _, hj1_eq, _, _⟩ | ⟨_, _, hj1_eq, _, _⟩
        · have : p - 1 - c xstar ≤ p - 1 := by omega
          omega
        · have hmD0 : mD = 0 := by
            by_contra hne
            have h1p : p ≤ mD * p := Nat.le_mul_of_pos_left p (by omega)
            have : p - 1 - c xstar ≤ p - 1 := by omega
            omega
          have hB1_eq : cMean p a b c μ B₁ = 2 * b - a := by
            rw [hmD0, Nat.cast_zero, zero_mul, sub_zero] at hμD_rel
            exact hμD_rel.symm.trans hD_eq
          have hmZ1 : mZ = 1 := by
            rw [hμZ_eq, hB1_eq] at hμZ_rel
            have h1 : ((mZ : ℤ) - 1) * (b - a) = 0 := by linear_combination hμZ_rel
            have h2 := (mul_eq_zero.mp h1).resolve_right (by omega : b - a ≠ 0)
            omega
          rw [hmZ1, one_mul, hj1_eq] at hJZ_eq
          omega
    · have hle := hDmax (D ∪ {y}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hDZ (singleton_subset_iff.mpr hyZ)),
        hB₁D.trans subset_union_left, hvDy, by omega⟩)
      rw [card_union_of_disjoint hdisDy, card_singleton] at hle; omega

/- Core one-sided contradiction: μ(B) = a! -/
lemma maximal_block_muB_a {α : Type*} [DecidableEq α] {p ea eb : ℕ} (hp : 5 ≤ p)
    (_hea_eb : ea + eb ≤ p - 3) {a b : ℤ} (hab : a < b)
    {c : α → ℕ} (hc : ∀ u, c u < p) {μ : α → ℤ} {Z : Finset α}
    (hZcard : Z.card = p - ea - eb)
    {xstar : α} (hxZ : xstar ∈ Z) (hx_nea : μ xstar ≠ a) (hx_neb : μ xstar ≠ b)
    {B : Finset α} (hBZ' : B ⊆ Z.erase xstar) (hB : cValid p c B)
    (hBmax : ∀ W : Finset α, W ⊆ Z.erase xstar → cValid p c W → W.card ≤ B.card)
    (hB_mu : cMean p a b c μ B = a)
    (H1 : ∀ Y : Finset α, Y ⊆ Z → cValid p c Y →
      (cMean p a b c μ Y ≠ a → ea + 1 ≤ cI p c Y) ∧
      (cMean p a b c μ Y ≠ b → eb + 1 ≤ cJ p c Y))
    (H2 : ∀ Y₁ Y₂ : Finset α, Y₁ ⊆ Z → Y₂ ⊆ Z → Disjoint Y₁ Y₂ →
      cValid p c Y₁ → cValid p c Y₂ → cMean p a b c μ Y₁ ≠ cMean p a b c μ Y₂ →
      p + ea ≤ cI p c Y₁ + cI p c Y₂ ∨ p + eb ≤ cJ p c Y₁ + cJ p c Y₂) :
    False := by
  classical
  have hp0 : 0 < p := by omega
  let Z' := Z.erase xstar
  let R := Z' \ B
  have hBZ : B ⊆ Z := hBZ'.trans (erase_subset _ _)
  have hxB : xstar ∉ B := fun h => (notMem_erase xstar Z) (hBZ' h)
  have hdis_Bx : Disjoint B {xstar} := disjoint_singleton_right.mpr hxB
  have hRZ : R ⊆ Z := sdiff_subset.trans (erase_subset _ _)
  have hJB_ge : eb + 1 ≤ cJ p c B := (H1 B hBZ hB).2 (by rw [hB_mu]; omega)
  have hR_prop : ∀ y ∈ R, cI p c B + c y < p ∧ cJ p c B + (p - 1 - c y) < p ∧ μ y = a := by
    intro y hy; obtain ⟨hyZ', hyB⟩ := mem_sdiff.mp hy
    have hdis : Disjoint B {y} := disjoint_singleton_right.mpr hyB
    have hsy := cSingle hp0 a b hc μ y
    have hinv : ¬ cValid p c (B ∪ {y}) := by
      intro hv; have hle := hBmax (B ∪ {y}) (union_subset hBZ' (singleton_subset_iff.mpr hyZ')) hv
      rw [card_union_of_disjoint hdis, card_singleton] at hle; omega
    rcases cUnion_cases hp0 a b c μ hdis hB hsy.1 with ⟨hi, hj, _⟩ | ⟨_, _, hv, _⟩ | ⟨_, hv, _⟩
    · rw [hsy.2.1] at hi; rw [hsy.2.2.1] at hj
      refine ⟨hi, hj, ?_⟩
      by_contra hne
      have h2 := H2 B {y} hBZ (singleton_subset_iff.mpr (erase_subset _ _ hyZ')) hdis hB hsy.1
        (by rw [hB_mu, hsy.2.2.2]; exact Ne.symm hne)
      rw [hsy.2.1, hsy.2.2.1] at h2; omega
    · exact absurd hv hinv
    · exact absurd hv hinv
  have hR_pair_j : ∀ u ∈ R, ∀ w ∈ R, u ≠ w → (p - 1 - c u) + (p - 1 - c w) ≤ p - 1 := by
    intro u hu w hw huw; by_contra hge
    have hcu := hc u; have hcw := hc w
    have hsu := cSingle hp0 a b hc μ u; have hsw := cSingle hp0 a b hc μ w
    have hdis_uw : Disjoint ({u} : Finset α) {w} := disjoint_singleton.mpr huw
    have hun : ({u} : Finset α) ∪ {w} = {u, w} := by ext z; simp only [mem_union, mem_insert, mem_singleton]
    have hc_lt : c u + c w < p := by omega
    have hcases := cUnion_cases hp0 a b c μ hdis_uw hsu.1 hsw.1
    rw [hun, hsu.2.1, hsw.2.1, hsu.2.2.1, hsw.2.2.1, hsu.2.2.2, hsw.2.2.2,
        (hR_prop u hu).2.2, (hR_prop w hw).2.2] at hcases
    rcases hcases with ⟨_, hj, _⟩ | ⟨_, _, hv_uw, _, _, hμ_uw⟩ | ⟨hi, _⟩
    · omega
    · have hdisB : Disjoint B {u, w} := by
        rw [disjoint_right]; intro z hz; rcases mem_insert.mp hz with rfl | h
        · exact (mem_sdiff.mp hu).2
        · rw [mem_singleton.mp h]; exact (mem_sdiff.mp hw).2
      have hinvB : ¬ cValid p c (B ∪ {u, w}) := by
        intro hv; have hle := hBmax (B ∪ {u, w})
          (union_subset hBZ' (insert_subset (mem_sdiff.mp hu).1 (singleton_subset_iff.mpr (mem_sdiff.mp hw).1))) hv
        rw [card_union_of_disjoint hdisB, card_pair huw] at hle; omega
      rcases cUnion_cases hp0 a b c μ hdisB hB hv_uw with ⟨hiB, hjB, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
      · have h2 := H2 B {u, w} hBZ (insert_subset (hRZ hu) (singleton_subset_iff.mpr (hRZ hw)))
          hdisB hB hv_uw (by rw [hB_mu, hμ_uw]; omega)
        omega
      · exact absurd hv' hinvB
      · exact absurd hv' hinvB
    · omega
  let B₁ := B ∪ {xstar}
  have hB₁Z : B₁ ⊆ Z := union_subset hBZ (singleton_subset_iff.mpr hxZ)
  have hsx := cSingle hp0 a b hc μ xstar
  have hcx_ge : ea + 1 ≤ c xstar := by
    have := (H1 {xstar} (singleton_subset_iff.mpr hxZ) hsx.1).1 (by rw [hsx.2.2.2]; exact hx_nea)
    rwa [hsx.2.1] at this
  have hjx_ge : eb + 1 ≤ p - 1 - c xstar := by
    have := (H1 {xstar} (singleton_subset_iff.mpr hxZ) hsx.1).2 (by rw [hsx.2.2.2]; exact hx_neb)
    rwa [hsx.2.2.1] at this
  have hB₁_cases :
      (cValid p c B₁ ∧
        ((cI p c B + c xstar < p ∧ p ≤ cJ p c B + (p - 1 - c xstar) ∧
          cI p c B₁ = cI p c B + c xstar ∧ cJ p c B₁ = cJ p c B + (p - 1 - c xstar) - p ∧
          eb ≤ cJ p c B₁ ∧ cMean p a b c μ B₁ = a + μ xstar - b) ∨
         (p ≤ cI p c B + c xstar ∧
          cI p c B₁ = cI p c B + c xstar - p ∧ cJ p c B₁ = cJ p c B + (p - 1 - c xstar) ∧
          eb + 1 ≤ cJ p c B₁ ∧ cMean p a b c μ B₁ = μ xstar))) := by
    have hcases := cUnion_cases hp0 a b c μ hdis_Bx hB hsx.1
    rw [hsx.2.1, hsx.2.2.1, hsx.2.2.2, hB_mu] at hcases
    rcases hcases with ⟨hi, hj, _⟩ | ⟨hi, hj, hv, hi1, hj1, hμ1⟩ | ⟨hi, hv, hi1, hj1, hμ1⟩
    · have h2 := H2 B {xstar} hBZ (singleton_subset_iff.mpr hxZ) hdis_Bx hB hsx.1
        (by rw [hB_mu, hsx.2.2.2]; exact Ne.symm hx_nea)
      rw [hsx.2.1, hsx.2.2.1] at h2; omega
    · refine ⟨hv, Or.inl ⟨hi, hj, hi1, hj1, ?_, hμ1⟩⟩
      have h2 := H2 B {xstar} hBZ (singleton_subset_iff.mpr hxZ) hdis_Bx hB hsx.1
        (by rw [hB_mu, hsx.2.2.2]; exact Ne.symm hx_nea)
      rw [hsx.2.1, hsx.2.2.1] at h2; dsimp [B₁]; rw [hj1]; omega
    · refine ⟨hv, Or.inr ⟨hi, hi1, hj1, by dsimp [B₁]; rw [hj1]; omega, by linarith⟩⟩
  obtain ⟨hB₁v, hB₁_disj⟩ := hB₁_cases
  have hB₁_nea : cMean p a b c μ B₁ ≠ a := by
    rcases hB₁_disj with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> omega
  have hZB1_eq : Z \ B₁ = R := by
    ext u; simp only [R, Z', B₁, mem_sdiff, mem_erase, mem_union, mem_singleton]; tauto
  have hR_mu : ∀ u ∈ Z \ B₁, μ u = a := fun u hu => (hR_prop u (hZB1_eq ▸ hu)).2.2
  have hB₁_geb : b ≤ cMean p a b c μ B₁ := by
    by_contra hlt; exact cNo_lt_b hp0 hab hc hZcard hR_mu H1 H2 (subset_refl _) hB₁Z hB₁v (by omega) hB₁_nea
  let Cset := Z.powerset.filter fun Y => B₁ ⊆ Y ∧ cValid p c Y ∧ b ≤ cMean p a b c μ Y
  have hCne : Cset.Nonempty := ⟨B₁, mem_filter.mpr ⟨mem_powerset.mpr hB₁Z, subset_refl _, hB₁v, hB₁_geb⟩⟩
  obtain ⟨C, hCC, hCmax⟩ := exists_max_image Cset Finset.card hCne
  obtain ⟨hCp, hB₁C, hCv, hCgeb⟩ := mem_filter.mp hCC
  have hCZ : C ⊆ Z := mem_powerset.mp hCp
  by_cases hCeq : C = Z
  · rw [hCeq] at hCv hCgeb
    exact maximal_block_muB_a_alpha hp0 hab hc hZcard hxZ hBZ' hB hBmax hR_prop hR_pair_j
      hB₁v hB₁_disj hcx_ge hjx_ge hCv hCgeb H1 H2
  · have hCne_sdiff : (Z \ C).Nonempty := by
      by_contra hemp; apply hCeq
      exact eq_of_subset_of_card_le hCZ (by
        have h0 := card_sdiff_of_subset hCZ; rw [not_nonempty_iff_eq_empty.mp hemp, card_empty] at h0; omega)
    obtain ⟨y, hy⟩ := hCne_sdiff
    obtain ⟨hyZ, hyC⟩ := mem_sdiff.mp hy
    have hyR : y ∈ R := hZB1_eq ▸ mem_sdiff.mpr ⟨hyZ, fun h => hyC (hB₁C h)⟩
    have hdisCy : Disjoint C {y} := disjoint_singleton_right.mpr hyC
    have hsy := cSingle hp0 a b hc μ y
    have hCy_cases := cUnion_cases hp0 a b c μ hdisCy hCv hsy.1
    rw [hsy.2.1, hsy.2.2.1, hsy.2.2.2, (hR_prop y hyR).2.2] at hCy_cases
    rcases hCy_cases with ⟨hi, hj, _⟩ | ⟨hi, hj, hvCy, _, hjCy, hμCy⟩ | ⟨_, hvCy, _, _, hμCy⟩
    · have h2 := H2 C {y} hCZ (singleton_subset_iff.mpr hyZ) hdisCy hCv hsy.1
        (by rw [hsy.2.2.2, (hR_prop y hyR).2.2]; omega)
      rw [hsy.2.1, hsy.2.2.1] at h2; omega
    · have hCy_lt : cMean p a b c μ (C ∪ {y}) < b := by
        by_contra hge
        have hle := hCmax (C ∪ {y}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hCZ (singleton_subset_iff.mpr hyZ)),
          hB₁C.trans subset_union_left, hvCy, by omega⟩)
        rw [card_union_of_disjoint hdisCy, card_singleton] at hle; omega
      have hCy_eqa : cMean p a b c μ (C ∪ {y}) = a := by
        by_contra hne
        exact cNo_lt_b hp0 hab hc hZcard hR_mu H1 H2
          (hB₁C.trans subset_union_left) (union_subset hCZ (singleton_subset_iff.mpr hyZ))
          hvCy hCy_lt hne
      have hC_eqb : cMean p a b c μ C = b := by linarith
      have hiC : ea + 1 ≤ cI p c C := (H1 C hCZ hCv).1 (by omega)
      have hjCy_ge : eb + 1 ≤ cJ p c (C ∪ {y}) :=
        (H1 (C ∪ {y}) (union_subset hCZ (singleton_subset_iff.mpr hyZ)) hvCy).2 (by rw [hCy_eqa]; omega)
      have hjCy_sum : p + eb ≤ cJ p c C + (p - 1 - c y) := by omega
      by_cases hsumC : p ≤ cJ p c B + ∑ u ∈ (C \ B₁) ∪ {y}, (p - 1 - c u)
      · exact cMinimal_T_contra hp0 hc hBZ' hB hBmax (fun u hu => (hR_prop u hu).2.1) hR_pair_j
          hB₁C hCZ hCv hy hiC hjCy_sum hsumC
      · push Not at hsumC
        obtain ⟨hqC, hJC_eq, hμC_rel⟩ := cRel_supset hp0 a b hc hB₁C hB₁v hCv
          fun u hu => hR_mu u (mem_sdiff.mpr ⟨hCZ (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩)
        set mC : ℕ := (C \ B₁).card + cQ p c B₁ - cQ p c C
        have hsum_un : ∑ u ∈ (C \ B₁) ∪ {y}, (p - 1 - c u) =
            (∑ u ∈ C \ B₁, (p - 1 - c u)) + (p - 1 - c y) := by
          rw [sum_union (disjoint_singleton_right.mpr fun h => hyC (mem_sdiff.mp h).1), sum_singleton]
        rw [hsum_un] at hsumC
        rcases hB₁_disj with ⟨_, _, _, hj1_eq, _, _⟩ | ⟨_, _, hj1_eq, _, hμ1_eq⟩
        · have : p - 1 - c xstar ≤ p - 1 := by omega
          omega
        · have hB1_gtb : b < cMean p a b c μ B₁ := by
            have : b < μ xstar := by
              by_contra hle; exact cNo_lt_b hp0 hab hc hZcard hR_mu H1 H2 (subset_refl _) hB₁Z hB₁v (by omega) hB₁_nea
            linarith
          have hmC1 : 1 ≤ mC := by
            by_contra h0; have hm0 : mC = 0 := by omega
            rw [hm0, Nat.cast_zero, zero_mul, sub_zero] at hμC_rel; linarith
          have h1p : p ≤ mC * p := Nat.le_mul_of_pos_left p (by omega)
          have : p - 1 - c xstar ≤ p - 1 := by omega
          omega
    · have hle := hCmax (C ∪ {y}) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hCZ (singleton_subset_iff.mpr hyZ)),
        hB₁C.trans subset_union_left, hvCy, by linarith⟩)
      rw [card_union_of_disjoint hdisCy, card_singleton] at hle; omega

/- Full pure combinatorial theorem: |Z| ≥ s, ∃ x* ∈ Z with μ(x*) ∉ {a, b}, H1 & H2 ⇒ False! -/
lemma maximal_block_comb {α : Type*} [DecidableEq α] {p ea eb : ℕ} (hp : 5 ≤ p)
    (hea_eb : ea + eb ≤ p - 3) {a b : ℤ} (hab : a < b)
    {c : α → ℕ} (hc : ∀ u, c u < p) {μ : α → ℤ} {Z₀ : Finset α}
    (hZ₀card : p - ea - eb ≤ Z₀.card)
    {xstar : α} (hxZ₀ : xstar ∈ Z₀) (hx_nea : μ xstar ≠ a) (hx_neb : μ xstar ≠ b)
    (H1 : ∀ Y : Finset α, Y ⊆ Z₀ → cValid p c Y →
      (cMean p a b c μ Y ≠ a → ea + 1 ≤ cI p c Y) ∧
      (cMean p a b c μ Y ≠ b → eb + 1 ≤ cJ p c Y))
    (H2 : ∀ Y₁ Y₂ : Finset α, Y₁ ⊆ Z₀ → Y₂ ⊆ Z₀ → Disjoint Y₁ Y₂ →
      cValid p c Y₁ → cValid p c Y₂ → cMean p a b c μ Y₁ ≠ cMean p a b c μ Y₂ →
      p + ea ≤ cI p c Y₁ + cI p c Y₂ ∨ p + eb ≤ cJ p c Y₁ + cJ p c Y₂) :
    False := by
  classical
  have hp0 : 0 < p := by omega
  let s := p - ea - eb
  have hs3 : 3 ≤ s := by dsimp [s]; omega
  obtain ⟨Z', hZ'sub, hZ'card⟩ := exists_subset_card_eq
    (show s - 1 ≤ (Z₀.erase xstar).card by rw [card_erase_of_mem hxZ₀]; dsimp [s]; omega)
  let Z := insert xstar Z'
  have hxZ' : xstar ∉ Z' := fun h => notMem_erase xstar Z₀ (hZ'sub h)
  have hZZ₀ : Z ⊆ Z₀ := insert_subset hxZ₀ (hZ'sub.trans (erase_subset _ _))
  have hZcard : Z.card = s := by rw [card_insert_of_notMem hxZ', hZ'card]; omega
  have hxZ : xstar ∈ Z := mem_insert_self _ _
  have hZer : Z.erase xstar = Z' := erase_insert hxZ'
  have H1' : ∀ Y : Finset α, Y ⊆ Z → cValid p c Y →
      (cMean p a b c μ Y ≠ a → ea + 1 ≤ cI p c Y) ∧ (cMean p a b c μ Y ≠ b → eb + 1 ≤ cJ p c Y) :=
    fun Y hY => H1 Y (hY.trans hZZ₀)
  have H2' : ∀ Y₁ Y₂ : Finset α, Y₁ ⊆ Z → Y₂ ⊆ Z → Disjoint Y₁ Y₂ →
      cValid p c Y₁ → cValid p c Y₂ → cMean p a b c μ Y₁ ≠ cMean p a b c μ Y₂ →
      p + ea ≤ cI p c Y₁ + cI p c Y₂ ∨ p + eb ≤ cJ p c Y₁ + cJ p c Y₂ :=
    fun Y₁ Y₂ h1 h2 => H2 Y₁ Y₂ (h1.trans hZZ₀) (h2.trans hZZ₀)
  let Bset := Z'.powerset.filter fun W => cValid p c W
  have hBne : Bset.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (by rw [hZ'card]; omega : 0 < Z'.card)
    exact ⟨{w₀}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hw₀), (cSingle hp0 a b hc μ w₀).1⟩⟩
  obtain ⟨B, hBB, hBmax⟩ := exists_max_image Bset Finset.card hBne
  obtain ⟨hBp, hBv⟩ := mem_filter.mp hBB
  have hBZ' : B ⊆ Z' := mem_powerset.mp hBp
  have hBZ : B ⊆ Z := hBZ'.trans (subset_insert _ _)
  have hBmax' : ∀ W : Finset α, W ⊆ Z.erase xstar → cValid p c W → W.card ≤ B.card := fun W hW hWv =>
    hBmax W (mem_filter.mpr ⟨mem_powerset.mpr (hZer ▸ hW), hWv⟩)
  by_cases hBa : cMean p a b c μ B = a
  · exact maximal_block_muB_a hp hea_eb hab hc hZcard hxZ hx_nea hx_neb (hZer.symm ▸ hBZ') hBv hBmax' hBa H1' H2'
  by_cases hBb : cMean p a b c μ B = b
  · let c' : α → ℕ := fun u => p - 1 - c u
    let μ' : α → ℤ := fun u => -μ u
    have hc' : ∀ u, c' u < p := fun u => by dsimp [c']; omega
    have hdual_iff : ∀ W : Finset α, cValid p c' W ↔ cValid p c W := fun W => by
      constructor
      · intro hv'
        have hd := cDual hp0 (-b) (-a) hc' μ' W hv'
        have heq : (fun u => p - 1 - c' u) = c := by ext u; dsimp [c']; have := hc u; omega
        rw [heq] at hd; exact hd.1
      · intro hv; exact (cDual hp0 a b hc μ W hv).1
    have hBv' : cValid p c' B := (cDual hp0 a b hc μ B hBv).1
    have hB_mu' : cMean p (-b) (-a) c' μ' B = -b := by
      rw [(cDual hp0 a b hc μ B hBv).2.2.2, hBb]
    refine maximal_block_muB_a hp (by omega : eb + ea ≤ p - 3) (by omega : -b < -a) hc'
      (by omega : Z.card = p - eb - ea) hxZ (by dsimp [μ']; omega) (by dsimp [μ']; omega)
      (hZer.symm ▸ hBZ') hBv' (fun W hW hWv' => hBmax' W hW ((hdual_iff W).mp hWv')) hB_mu' ?_ ?_
    · intro Y hYZ hYv'
      have hYv := (hdual_iff Y).mp hYv'
      obtain ⟨_, hi', hj', hμ'⟩ := cDual hp0 a b hc μ Y hYv
      have h1 := H1' Y hYZ hYv
      rw [hi', hj', hμ']; exact ⟨fun h => h1.2 (by omega), fun h => h1.1 (by omega)⟩
    · intro Y₁ Y₂ h1 h2 hdis hv1' hv2' hμne'
      have hv1 := (hdual_iff Y₁).mp hv1'; have hv2 := (hdual_iff Y₂).mp hv2'
      obtain ⟨_, hi1', hj1', hμ1'⟩ := cDual hp0 a b hc μ Y₁ hv1
      obtain ⟨_, hi2', hj2', hμ2'⟩ := cDual hp0 a b hc μ Y₂ hv2
      rw [hi1', hi2', hj1', hj2']; rw [hμ1', hμ2'] at hμne'
      exact (H2' Y₁ Y₂ h1 h2 hdis hv1 hv2 (by omega)).symm
  · have hiB : ea + 1 ≤ cI p c B := (H1' B hBZ hBv).1 hBa
    have hjB : eb + 1 ≤ cJ p c B := (H1' B hBZ hBv).2 hBb
    have htotB : B.card + cI p c B + cJ p c B = p := by unfold cJ; have := hBv.2; omega
    have hB_le : B.card ≤ s - 2 := by dsimp [s]; omega
    have hrem_pos : 1 ≤ (Z' \ B).card := by rw [card_sdiff_of_subset hBZ', hZ'card]; omega
    have hR_mu : ∀ y ∈ Z' \ B, μ y = cMean p a b c μ B := by
      intro y hy; obtain ⟨hyZ', hyB⟩ := mem_sdiff.mp hy
      have hdis : Disjoint B {y} := disjoint_singleton_right.mpr hyB
      have hsy := cSingle hp0 a b hc μ y
      have hinv : ¬ cValid p c (B ∪ {y}) := by
        intro hv; have hle := hBmax' (B ∪ {y}) (hZer.symm ▸ union_subset hBZ' (singleton_subset_iff.mpr hyZ')) hv
        rw [card_union_of_disjoint hdis, card_singleton] at hle; omega
      rcases cUnion_cases hp0 a b c μ hdis hBv hsy.1 with ⟨hi, hj, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
      · by_contra hne
        have h2 := H2' B {y} hBZ (singleton_subset_iff.mpr (subset_insert _ _ hyZ')) hdis hBv hsy.1
          (by rw [hsy.2.2.2]; exact Ne.symm hne)
        omega
      · exact absurd hv' hinv
      · exact absurd hv' hinv
    by_cases hrem2 : 2 ≤ (Z' \ B).card
    · obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := one_lt_card.mp (by omega : 1 < (Z' \ B).card)
      obtain ⟨hy₁Z', hy₁B⟩ := mem_sdiff.mp hy₁
      obtain ⟨hy₂Z', hy₂B⟩ := mem_sdiff.mp hy₂
      have hdisB : Disjoint B {y₁, y₂} := by
        rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
        · exact hy₁B
        · rw [mem_singleton.mp h]; exact hy₂B
      have hinv3 : ¬ cValid p c (B ∪ {y₁, y₂}) := by
        intro hv; have hle := hBmax' (B ∪ {y₁, y₂})
          (hZer.symm ▸ union_subset hBZ' (insert_subset hy₁Z' (singleton_subset_iff.mpr hy₂Z'))) hv
        rw [card_union_of_disjoint hdisB, card_pair h12] at hle; omega
      have hpair_val : cValid p c {y₁, y₂} := by
        by_contra hpinv
        exact hinv3 (cUnion_of_inv_pair hp0 a b hc μ hBv (by omega) (by omega) hy₁B hy₂B h12 hpinv).1
      have hμ_diff : cMean p a b c μ B ≠ cMean p a b c μ {y₁, y₂} := by
        have hs1 := cSingle hp0 a b hc μ y₁; have hs2 := cSingle hp0 a b hc μ y₂
        have hun : ({y₁} : Finset α) ∪ {y₂} = {y₁, y₂} := by ext u; simp only [mem_union, mem_insert, mem_singleton]
        have hcases := cUnion_cases hp0 a b c μ (disjoint_singleton.mpr h12) hs1.1 hs2.1
        rw [hun, hs1.2.2.2, hs2.2.2.2, hR_mu y₁ hy₁, hR_mu y₂ hy₂] at hcases
        rcases hcases with ⟨_, _, hinv⟩ | ⟨_, _, _, _, _, hμ'⟩ | ⟨_, _, _, _, hμ'⟩
        · exact absurd hpair_val hinv
        · rw [hμ']; omega
        · rw [hμ']; omega
      rcases cUnion_cases hp0 a b c μ hdisB hBv hpair_val with ⟨hi, hj, _⟩ | ⟨_, _, hv', _⟩ | ⟨_, hv', _⟩
      · have h2 := H2' B {y₁, y₂} hBZ
          (insert_subset (subset_insert _ _ hy₁Z') (singleton_subset_iff.mpr (subset_insert _ _ hy₂Z')))
          hdisB hBv hpair_val hμ_diff
        omega
      · exact absurd hv' hinv3
      · exact absurd hv' hinv3
    · have hrem1 : (Z' \ B).card = 1 := by omega
      have hB_eq : B.card = s - 2 := by rw [card_sdiff_of_subset hBZ', hZ'card] at hrem1; omega
      have hiB_eq : cI p c B = ea + 1 := by dsimp [s] at hB_eq; omega
      have hjB_eq : cJ p c B = eb + 1 := by dsimp [s] at hB_eq; omega
      obtain ⟨y, hy_eq⟩ := card_eq_one.mp hrem1
      have hy_mem : y ∈ Z' \ B := by rw [hy_eq]; exact mem_singleton_self y
      obtain ⟨hyZ', hyB⟩ := mem_sdiff.mp hy_mem
      have hxB : xstar ∉ B := fun h => hxZ' (hBZ' h)
      have hxy : xstar ≠ y := fun h => hxZ' (h ▸ hyZ')
      have hdisBxy : Disjoint B {xstar, y} := by
        rw [disjoint_right]; intro u hu; rcases mem_insert.mp hu with rfl | h
        · exact hxB
        · rw [mem_singleton.mp h]; exact hyB
      have hZ_eq_union : B ∪ {xstar, y} = Z := by
        have h1 : B ∪ {y} = Z' := by rw [← hy_eq, union_sdiff_of_subset hBZ']
        ext u; simp only [Z, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (huB | rfl | rfl)
          · exact Or.inr (hBZ' huB)
          · exact Or.inl rfl
          · exact Or.inr hyZ'
        · rintro (rfl | huZ')
          · exact Or.inr (Or.inl rfl)
          · rw [← h1] at huZ'; rcases mem_union.mp huZ' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (mem_singleton.mp h))
      by_cases hxy_val : cValid p c {xstar, y}
      · have hμ_xy_ne : cMean p a b c μ B ≠ cMean p a b c μ {xstar, y} := by
          have hs1 := cSingle hp0 a b hc μ xstar; have hs2 := cSingle hp0 a b hc μ y
          have hun : ({xstar} : Finset α) ∪ {y} = {xstar, y} := by ext u; simp only [mem_union, mem_insert, mem_singleton]
          have hcases := cUnion_cases hp0 a b c μ (disjoint_singleton.mpr hxy) hs1.1 hs2.1
          rw [hun, hs1.2.2.2, hs2.2.2.2, hR_mu y hy_mem] at hcases
          rcases hcases with ⟨_, _, hinv⟩ | ⟨_, _, _, _, _, hμ'⟩ | ⟨_, _, _, _, hμ'⟩
          · exact absurd hxy_val hinv
          · rw [hμ']; omega
          · rw [hμ']; omega
        have hcases := cUnion_cases hp0 a b c μ hdisBxy hBv hxy_val
        rw [hZ_eq_union] at hcases
        rcases hcases with ⟨hi, hj, _⟩ | ⟨hi, hj, hvZ, hiZ, hjZ, _⟩ | ⟨hi, hvZ, hiZ, hjZ, _⟩
        · have h2 := H2' B {xstar, y} hBZ (insert_subset hxZ (singleton_subset_iff.mpr (subset_insert _ _ hyZ')))
            hdisBxy hBv hxy_val hμ_xy_ne
          omega
        · have htotZ : Z.card + cI p c Z + cJ p c Z = p := by unfold cJ; have := hvZ.2; omega
          have h2 := H2' B {xstar, y} hBZ (insert_subset hxZ (singleton_subset_iff.mpr (subset_insert _ _ hyZ')))
            hdisBxy hBv hxy_val hμ_xy_ne
          dsimp [s] at hZcard; omega
        · have htotZ : Z.card + cI p c Z + cJ p c Z = p := by unfold cJ; have := hvZ.2; omega
          have h2 := H2' B {xstar, y} hBZ (insert_subset hxZ (singleton_subset_iff.mpr (subset_insert _ _ hyZ')))
            hdisBxy hBv hxy_val hμ_xy_ne
          dsimp [s] at hZcard; omega
      · obtain ⟨hvZ, hiZ, hjZ⟩ := cUnion_of_inv_pair hp0 a b hc μ hBv (by omega) (by omega) hxB hyB hxy hxy_val
        rw [hZ_eq_union] at hvZ hiZ hjZ
        have h1Z := H1' Z (subset_refl _) hvZ
        by_cases hZa : cMean p a b c μ Z = a
        · have := h1Z.2 (by rw [hZa]; omega); omega
        · have := h1Z.1 hZa; omega


/- Bridge from maximal_block_comb to Descends! -/
lemma maximal_block_ge_s {p q n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2))
    (Z₀ : Finset (Fin n)) (hZ₀X : ∀ u ∈ Z₀, v u ≠ a ∧ v u ≠ b)
    (hZ₀card : p - (valCount v a - p) - (valCount v b - p) ≤ Z₀.card)
    (hZ₀safe : ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) →
      ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Z₀ ∧ (v u : ZMod r) ≠ a)
    {xstar : Fin n} (hxZ₀ : xstar ∈ Z₀)
    (hx_nea : mixMean p a b (v xstar) ≠ a) (hx_neb : mixMean p a b (v xstar) ≠ b) :
    Descends p q n v := by
  by_contra hno
  set ea := valCount v a - p
  set eb := valCount v b - p
  let c : Fin n → ℕ := fun u => mixCoeff p a b (v u)
  let μ : Fin n → ℤ := fun u => mixMean p a b (v u)
  have hc : ∀ u, c u < p := fun u => mixCoeff_lt hp a b (v u)
  have hea_eb : ea + eb ≤ p - 3 := by
    have hs := hsingle xstar (hZ₀X xstar hxZ₀).1 (hZ₀X xstar hxZ₀).2
    have h1 := hs.1 hx_nea; have h2 := hs.2 hx_neb; omega
  have hsafe1 : ∀ Y : Finset (Fin n), Y ⊆ Z₀ →
      ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) →
        (subMean p a b v Y : ZMod r) ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y ∧ (v u : ZMod r) ≠ a := by
    intro Y hYZ r hr habr
    right; obtain ⟨u, hua, hub, huZ, hur⟩ := hZ₀safe r hr habr
    exact ⟨u, hua, hub, fun hm => huZ (hYZ hm), hur⟩
  have hsafe2 : ∀ Y₁ Y₂ : Finset (Fin n), Y₁ ⊆ Z₀ → Y₂ ⊆ Z₀ →
      ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) →
        (subMean p a b v Y₁ : ZMod r) ≠ a ∨ (subMean p a b v Y₂ : ZMod r) ≠ a ∨
        ∃ u : Fin n, v u ≠ a ∧ v u ≠ b ∧ u ∉ Y₁ ∧ u ∉ Y₂ ∧ (v u : ZMod r) ≠ a := by
    intro Y₁ Y₂ h1 h2 r hr habr
    right; right; obtain ⟨u, hua, hub, huZ, hur⟩ := hZ₀safe r hr habr
    exact ⟨u, hua, hub, fun hm => huZ (h1 hm), fun hm => huZ (h2 hm), hur⟩
  refine maximal_block_comb (ea := ea) (eb := eb) (μ := μ) hp5 hea_eb hab hc hZ₀card hxZ₀ hx_nea hx_neb ?_ ?_
  · intro Y hYZ hYv
    constructor
    · intro hne; by_contra hle
      exact hno (validSub_win_1move hp hv h2blocks hab hnd ha hb
        (fun u hu => hZ₀X u (hYZ hu)) hYv (Or.inl ⟨by change cI p c Y ≤ valCount v a - p; omega, hne⟩) (hsafe1 Y hYZ))
    · intro hne; by_contra hle
      exact hno (validSub_win_1move hp hv h2blocks hab hnd ha hb
        (fun u hu => hZ₀X u (hYZ hu)) hYv (Or.inr ⟨by change cJ p c Y ≤ valCount v b - p; omega, hne⟩) (hsafe1 Y hYZ))
  · intro Y₁ Y₂ h1 h2 hdis hv1 hv2 hμne
    by_contra hlt; push Not at hlt
    exact hno (validSub_win_2move hp hv h2blocks hab hnd hdis
      (fun u hu => hZ₀X u (h1 hu)) (fun u hu => hZ₀X u (h2 hu)) hv1 hv2 hμne
      (by change cI p c Y₁ + cI p c Y₂ < valCount v a; omega)
      (by change cJ p c Y₁ + cJ p c Y₂ < valCount v b; omega)
      (hsafe2 Y₁ Y₂ h1 h2))

/- Theorem 3.5.B: Remaining case F_bad ⊆ {2, 3} with p ≥ 5 and ∃ x₀ ∈ X, μ(x₀) ∉ {a, b}! -/
lemma two_blocks_Fbad_le_3 {p q n : ℕ} (hp : p.Prime) (op : Odd p) (hp5 : 5 ≤ p)
    (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hab : a < b) (hnd : ¬((p : ℤ) ∣ b - a))
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b)
    (hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2))
    (hFbad_le3 : ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) → r ≤ 3)
    {x₀ : Fin n} (hx₀a : v x₀ ≠ a) (hx₀b : v x₀ ≠ b)
    (hx₀_nea : mixMean p a b (v x₀) ≠ a) (hx₀_neb : mixMean p a b (v x₀) ≠ b) :
    Descends p q n v := by
  classical
  set ea := valCount v a - p
  set eb := valCount v b - p
  set X := Finset.univ.filter fun u : Fin n => v u ≠ a ∧ v u ≠ b
  set F_bad := (FSet p q n).filter fun r => (a : ZMod r) = (b : ZMod r)
  have hpart : valCount v a + valCount v b + X.card = n := by
    have hdis_ab : Disjoint (valSet v a) (valSet v b) := by
      rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
    have hdis_ABX : Disjoint (valSet v a ∪ valSet v b) X := by
      rw [disjoint_left]; intro u h1 h2
      rcases mem_union.mp h1 with hA | hB
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp hA).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
    have hunion : valSet v a ∪ valSet v b ∪ X = Finset.univ := by
      ext u; simp only [valSet, X, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h1 : v u = a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v u = b
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis_ABX, card_union_of_disjoint hdis_ab, card_univ, Fintype.card_fin] at hc
    exact hc
  have hF_sub23 : F_bad ⊆ {2, 3} := by
    intro r hr
    obtain ⟨hrF, habr⟩ := mem_filter.mp hr
    have hrp := (mem_FSet_props hrF).1
    have hr3 := hFbad_le3 r hrF habr
    have hr2 := hrp.two_le
    simp only [mem_insert, mem_singleton]; omega
  have hFr_ge2 : ∀ r ∈ F_bad, 2 ≤ (Finset.univ.filter fun u : Fin n => (v u : ZMod r) ≠ a).card := by
    intro r hr
    have hrF := (mem_filter.mp hr).1
    exact card_not_congr_ge_two hv.1 (mem_FSet_props hrF).2.1 (hv.2.1 r hrF) a
  by_cases hd0 : F_bad.card = 0
  · exact maximal_block_ge_s hp hp5 hv h2blocks hab hnd ha hb hsingle X
      (fun u hu => (mem_filter.mp hu).2) (by omega)
      (fun r hr habr => by exfalso; have hmem : r ∈ F_bad := mem_filter.mpr ⟨hr, habr⟩; have := card_pos.mpr ⟨r, hmem⟩; omega)
      (mem_filter.mpr ⟨mem_univ _, hx₀a, hx₀b⟩) hx₀_nea hx₀_neb
  by_cases hd1 : F_bad.card = 1
  · obtain ⟨r₀, hr₀_eq⟩ := card_eq_one.mp hd1
    have hr₀_in : r₀ ∈ F_bad := by rw [hr₀_eq]; exact mem_singleton_self r₀
    obtain ⟨hr₀F, habr₀⟩ := mem_filter.mp hr₀_in
    let Fr₀ := Finset.univ.filter fun u : Fin n => (v u : ZMod r₀) ≠ a
    have hFr₀_ge2 : 2 ≤ Fr₀.card := hFr_ge2 r₀ hr₀_in
    obtain ⟨u₁, hu₁, z₀, hz₀, hu1z0⟩ := one_lt_card.mp (show 1 < Fr₀.card by omega)
    have hu₁_ne : (v u₁ : ZMod r₀) ≠ a := (mem_filter.mp hu₁).2
    have hz₀_ne : (v z₀ : ZMod r₀) ≠ a := (mem_filter.mp hz₀).2
    have hu₁X : u₁ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₁_ne (by rw [h]), fun h => hu₁_ne (by rw [h, ← habr₀])⟩
    have hz₀X : z₀ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hz₀_ne (by rw [h]), fun h => hz₀_ne (by rw [h, ← habr₀])⟩
    have hz₀_μr : (mixMean p a b (v z₀) : ZMod r₀) ≠ a := mixMean_ne_mod_of_Fbad hp hr₀F hnd habr₀ hz₀_ne
    exact maximal_block_ge_s hp hp5 hv h2blocks hab hnd ha hb hsingle (X.erase u₁)
      (fun u hu => (mem_filter.mp (erase_subset _ _ hu)).2)
      (by rw [card_erase_of_mem hu₁X]; omega)
      (fun r hr habr => by
        have hr' : r ∈ F_bad := mem_filter.mpr ⟨hr, habr⟩
        rw [hr₀_eq, mem_singleton] at hr'; subst hr'
        exact ⟨u₁, (mem_filter.mp hu₁X).2.1, (mem_filter.mp hu₁X).2.2, notMem_erase _ _, hu₁_ne⟩)
      (mem_erase.mpr ⟨hu1z0.symm, hz₀X⟩)
      (fun h => hz₀_μr (by rw [h])) (fun h => hz₀_μr (by rw [h, ← habr₀]))
  · have hF_eq23 : F_bad = {2, 3} := eq_of_subset_of_card_le hF_sub23
      (by rw [card_pair (by omega : (2 : ℕ) ≠ 3)]; omega)
    have h2_in : 2 ∈ F_bad := by rw [hF_eq23]; exact mem_insert_self 2 {3}
    have h3_in : 3 ∈ F_bad := by rw [hF_eq23]; exact mem_insert_of_mem (mem_singleton_self 3)
    obtain ⟨h2F, hab2⟩ := mem_filter.mp h2_in
    obtain ⟨h3F, hab3⟩ := mem_filter.mp h3_in
    have h2n : 2 ∣ n := (mem_FSet_props h2F).2.1
    have h3n : 3 ∣ n := (mem_FSet_props h3F).2.1
    obtain ⟨k, hk⟩ := op
    obtain ⟨m2, hm2⟩ := h2n
    obtain ⟨m3, hm3⟩ := h3n
    have hn_ge : 3 * p + 3 ≤ n := by omega
    let F2 := Finset.univ.filter fun u : Fin n => (v u : ZMod 2) ≠ a
    let F3 := Finset.univ.filter fun u : Fin n => (v u : ZMod 3) ≠ a
    have hF2_ge2 : 2 ≤ F2.card := hFr_ge2 2 h2_in
    have hF3_ge2 : 2 ≤ F3.card := hFr_ge2 3 h3_in
    by_cases hinter : (F2 ∩ F3).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hinter
      obtain ⟨hu₀2, hu₀3⟩ := mem_inter.mp hu₀
      have hu₀_ne2 : (v u₀ : ZMod 2) ≠ a := (mem_filter.mp hu₀2).2
      have hu₀_ne3 : (v u₀ : ZMod 3) ≠ a := (mem_filter.mp hu₀3).2
      have hu₀X : u₀ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₀_ne2 (by rw [h]), fun h => hu₀_ne2 (by rw [h, ← hab2])⟩
      obtain ⟨z₀, hz₀2, hz₀u₀⟩ := Finset.exists_mem_ne (show 1 < F2.card by omega) u₀
      have hz₀_ne2 : (v z₀ : ZMod 2) ≠ a := (mem_filter.mp hz₀2).2
      have hz₀X : z₀ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hz₀_ne2 (by rw [h]), fun h => hz₀_ne2 (by rw [h, ← hab2])⟩
      have hz₀_μ2 : (mixMean p a b (v z₀) : ZMod 2) ≠ a := mixMean_ne_mod_of_Fbad hp h2F hnd hab2 hz₀_ne2
      exact maximal_block_ge_s hp hp5 hv h2blocks hab hnd ha hb hsingle (X.erase u₀)
        (fun u hu => (mem_filter.mp (erase_subset _ _ hu)).2)
        (by rw [card_erase_of_mem hu₀X]; omega)
        (fun r hr habr => by
          have hr' : r ∈ F_bad := mem_filter.mpr ⟨hr, habr⟩
          rw [hF_eq23] at hr'
          rcases mem_insert.mp hr' with rfl | h
          · exact ⟨u₀, (mem_filter.mp hu₀X).2.1, (mem_filter.mp hu₀X).2.2, notMem_erase _ _, hu₀_ne2⟩
          · rw [mem_singleton.mp h]
            exact ⟨u₀, (mem_filter.mp hu₀X).2.1, (mem_filter.mp hu₀X).2.2, notMem_erase _ _, hu₀_ne3⟩)
        (mem_erase.mpr ⟨hz₀u₀, hz₀X⟩)
        (fun h => hz₀_μ2 (by rw [h])) (fun h => hz₀_μ2 (by rw [h, ← hab2]))
    · have hdis23 : Disjoint F2 F3 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      obtain ⟨u₁, hu₁2, z₀, hz₀2, hu1z0⟩ := one_lt_card.mp (show 1 < F2.card by omega)
      obtain ⟨u₂, hu₂3⟩ := card_pos.mp (show 0 < F3.card by omega)
      have hu₁_ne2 : (v u₁ : ZMod 2) ≠ a := (mem_filter.mp hu₁2).2
      have hz₀_ne2 : (v z₀ : ZMod 2) ≠ a := (mem_filter.mp hz₀2).2
      have hu₂_ne3 : (v u₂ : ZMod 3) ≠ a := (mem_filter.mp hu₂3).2
      have hu₁X : u₁ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₁_ne2 (by rw [h]), fun h => hu₁_ne2 (by rw [h, ← hab2])⟩
      have hz₀X : z₀ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hz₀_ne2 (by rw [h]), fun h => hz₀_ne2 (by rw [h, ← hab2])⟩
      have hu₂X : u₂ ∈ X := mem_filter.mpr ⟨mem_univ _, fun h => hu₂_ne3 (by rw [h]), fun h => hu₂_ne3 (by rw [h, ← hab3])⟩
      have hu12 : u₁ ≠ u₂ := fun h => disjoint_left.mp hdis23 hu₁2 (h ▸ hu₂3)
      have hz0u2 : z₀ ≠ u₂ := fun h => disjoint_left.mp hdis23 hz₀2 (h ▸ hu₂3)
      have hz₀_μ2 : (mixMean p a b (v z₀) : ZMod 2) ≠ a := mixMean_ne_mod_of_Fbad hp h2F hnd hab2 hz₀_ne2
      let Z₀ := (X.erase u₁).erase u₂
      have hu2_in : u₂ ∈ X.erase u₁ := mem_erase.mpr ⟨hu12.symm, hu₂X⟩
      exact maximal_block_ge_s hp hp5 hv h2blocks hab hnd ha hb hsingle Z₀
        (fun u hu => (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hu))).2)
        (by dsimp [Z₀]; rw [card_erase_of_mem hu2_in, card_erase_of_mem hu₁X]; omega)
        (fun r hr habr => by
          have hr' : r ∈ F_bad := mem_filter.mpr ⟨hr, habr⟩
          rw [hF_eq23] at hr'
          rcases mem_insert.mp hr' with rfl | h
          · exact ⟨u₁, (mem_filter.mp hu₁X).2.1, (mem_filter.mp hu₁X).2.2,
              fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl, hu₁_ne2⟩
          · rw [mem_singleton.mp h]
            exact ⟨u₂, (mem_filter.mp hu₂X).2.1, (mem_filter.mp hu₂X).2.2, notMem_erase _ _, hu₂_ne3⟩)
        (mem_erase.mpr ⟨hz0u2, mem_erase.mpr ⟨hu1z0.symm, hz₀X⟩⟩)
        (fun h => hz₀_μ2 (by rw [h])) (fun h => hz₀_μ2 (by rw [h, ← hab2]))

/- =========================================================================
   Step 3 Master Theorem: Two-Block Descent!
   ========================================================================= -/
lemma two_blocks_step {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v)
    (hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = 1)
    {a b : ℤ} (h2blocks : ∀ z : ℤ, z ≠ a → z ≠ b → valCount v z < p)
    (hz0 : valCount v 0 < p) (hab : a < b)
    (ha : p ≤ valCount v a) (hb : p ≤ valCount v b) :
    Descends p q n v := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; omega
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; omega
  by_cases hdvd : (p : ℤ) ∣ b - a
  · exact halving_step hp op hv (by omega) ha hb hdvd
  by_cases hsa : ∃ x : Fin n, v x ≠ a ∧ v x ≠ b ∧
      mixCoeff p a b (v x) ≤ valCount v a - p ∧ mixMean p a b (v x) ≠ a
  · obtain ⟨x, hxa, hxb, hcle, hμne⟩ := hsa
    exact two_blocks_single_a hp hv (by omega) hdvd ha hb hxa hxb hcle hμne
  by_cases hsb : ∃ x : Fin n, v x ≠ a ∧ v x ≠ b ∧
      p - 1 - mixCoeff p a b (v x) ≤ valCount v b - p ∧ mixMean p a b (v x) ≠ b
  · obtain ⟨x, hxa, hxb, hjle, hμne⟩ := hsb
    exact two_blocks_single_b hp hv (by omega) hdvd ha hb hxa hxb hjle hμne
  have hsingle : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      (mixMean p a b (v u) ≠ a → valCount v a - p + 1 ≤ mixCoeff p a b (v u)) ∧
      (mixMean p a b (v u) ≠ b → mixCoeff p a b (v u) + (valCount v b - p) ≤ p - 2) := by
    intro u hua hub
    have hclt := mixCoeff_lt hp a b (v u)
    constructor
    · intro hne; by_contra hlt; exact hsa ⟨u, hua, hub, by omega, hne⟩
    · intro hne; by_contra hlt; exact hsb ⟨u, hua, hub, by omega, hne⟩
  by_cases hall_ab : ∀ u : Fin n, v u ≠ a → v u ≠ b →
      mixMean p a b (v u) = a ∨ mixMean p a b (v u) = b
  · exact two_blocks_all_ab hp hq op hpq hn hv hgcd h2blocks hab ha0 hb0 hdvd ha hb hall_ab hsingle
  push Not at hall_ab
  obtain ⟨x₀, hx₀a, hx₀b, hx₀_nea, hx₀_neb⟩ := hall_ab
  have hea_eb : (valCount v a - p) + (valCount v b - p) ≤ p - 3 := by
    have hs := hsingle x₀ hx₀a hx₀b
    have h1 := hs.1 hx₀_nea; have h2 := hs.2 hx₀_neb; omega
  by_cases hp3 : p = 3
  · subst hp3
    have ha3 : valCount v a = 3 := by omega
    have hb3 : valCount v b = 3 := by omega
    refine two_blocks_p3 hq hpq hn hv h2blocks hab hdvd ha3 hb3 ?_
    intro u hua hub
    have hclt := mixCoeff_lt Nat.prime_three a b (v u)
    have hs := hsingle u hua hub
    by_cases h0 : mixCoeff 3 a b (v u) = 0
    · left; refine ⟨h0, ?_⟩; by_contra hne; have := hs.1 hne; omega
    by_cases h2 : mixCoeff 3 a b (v u) = 2
    · right; left; refine ⟨h2, ?_⟩; by_contra hne; have := hs.2 hne; omega
    · right; right; omega
  · have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le; obtain ⟨k, hk⟩ := op; omega
    by_cases hr5 : ∃ r ∈ FSet p q n, 5 ≤ r ∧ (a : ZMod r) = (b : ZMod r)
    · obtain ⟨r, hrF, hr5', habr⟩ := hr5
      exact two_blocks_r_ge_5 hp op hp5 hn hv h2blocks hab hdvd ha hb hsingle hrF hr5' habr
    · push Not at hr5
      have hFbad_le3 : ∀ r ∈ FSet p q n, (a : ZMod r) = (b : ZMod r) → r ≤ 3 := by
        intro r hrF habr
        have hlt5 : r < 5 := by by_contra hge; exact hr5 r hrF (by omega) habr
        have hrp := (mem_FSet_props hrF).1
        have hne4 : r ≠ 4 := fun h => by rw [h] at hrp; norm_num at hrp
        omega
      exact two_blocks_Fbad_le_3 hp op hp5 hn hv h2blocks hab hdvd ha hb hsingle hFbad_le3
        hx₀a hx₀b hx₀_nea hx₀_neb

/- =========================================================================
   Main Inductive Theorem: Inv p q n v → ReachZero p q v!
   ========================================================================= -/
lemma inv_implies_reachZero {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (hpq : p < q) (hn : 3 * p < n) {v : Fin n → ℤ} (hv : Inv p q n v) :
    ReachZero p q v := by
  have hmain : ∀ E : ℕ, ∀ v : Fin n → ℤ, energy v = E → Inv p q n v → ReachZero p q v := by
    intro E
    induction E using Nat.strong_induction_on with
    | h E ih =>
      intro v hE hv
      subst hE
      by_cases hg1 : 1 < Finset.univ.gcd fun i => (v i).natAbs
      · obtain ⟨w, hvw, hwinv, hwlt⟩ := gcd_red_step hp.pos hv hg1
        exact reachZero_of_scale _ hvw (ih (energy w) hwlt w rfl hwinv)
      have hgcd_ne0 : Finset.univ.gcd (fun i => (v i).natAbs) ≠ 0 := by
        intro h0
        obtain ⟨a, b, hab, ha, hb⟩ := hv.2.2
        have hnz : ∃ c : ℤ, c ≠ 0 ∧ p ≤ valCount v c := by
          by_cases ha0 : a = 0
          · exact ⟨b, by omega, hb⟩
          · exact ⟨a, ha0, ha⟩
        obtain ⟨c, hc0, hc⟩ := hnz
        obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le hp.pos hc)
        have hvi : v i = c := (mem_filter.mp hi).2
        have hdvd : (Finset.univ.gcd fun j => (v j).natAbs) ∣ (v i).natAbs :=
          Finset.gcd_dvd (mem_univ i)
        rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
        exact hc0 (hvi ▸ hdvd)
      have hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = 1 := by omega
      by_cases hz0 : p ≤ valCount v 0
      · exact win_zero hz0
      have hz0' : valCount v 0 < p := by omega
      obtain ⟨a₀, b₀, hab₀, ha₀, hb₀⟩ := hv.2.2
      have hord : ∃ a b : ℤ, a < b ∧ p ≤ valCount v a ∧ p ≤ valCount v b := by
        rcases lt_or_gt_of_ne hab₀ with hlt | hgt
        · exact ⟨a₀, b₀, hlt, ha₀, hb₀⟩
        · exact ⟨b₀, a₀, hgt, hb₀, ha₀⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hord
      have finish_desc : Descends p q n v → ReachZero p q v := fun hdesc => by
        rcases hdesc with hz | ⟨w, hpath, hwinv, hwlt⟩
        · exact hz
        · exact reachZero_of_path hpath (ih (energy w) hwlt w rfl hwinv)
      by_cases h3 : ∃ c : ℤ, c ≠ a ∧ c ≠ b ∧ p ≤ valCount v c
      · obtain ⟨c, hca, hcb, hc⟩ := h3
        rcases lt_or_gt_of_ne hca with hlt_a | hgt_a
        · exact finish_desc (three_blocks_step hp hq op hpq hn hv hz0' hlt_a hab hc ha hb)
        · rcases lt_or_gt_of_ne hcb with hlt_b | hgt_b
          · exact finish_desc (three_blocks_step hp hq op hpq hn hv hz0' hgt_a hlt_b ha hc hb)
          · exact finish_desc (three_blocks_step hp hq op hpq hn hv hz0' hab hgt_b ha hb hc)
      · push Not at h3
        exact finish_desc (two_blocks_step hp hq op hpq hn hv hgcd h3 hz0' hab ha hb)
  exact hmain (energy v) v rfl hv

end H2Proof

theorem OMA.solution : OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R2.H2 := by
  intro p q n hp hq op _oq hpq hn v _U A B a b hv hAcard hBcard hAB hA hB hsep _hU _hUdis _hrest
  open H2Proof in
  by_cases hab : a ≠ b
  · have hinv : H2Proof.Inv p q n v := by
      refine ⟨hv, ?_, a, b, hab, ?_, ?_⟩
      · intro r hr
        obtain ⟨i, hiA⟩ := Finset.card_pos.mp (by rw [hAcard]; exact hp.pos)
        obtain ⟨j, hjB⟩ := Finset.card_pos.mp (by rw [hBcard]; exact hp.pos)
        refine ⟨i, j, ?_⟩
        rw [hA i hiA, hB j hjB]
        exact (hsep ⟨r, hr⟩).symm
      · have hsub : A ⊆ H2Proof.valSet v a := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA i hi⟩
        have := Finset.card_le_card hsub
        unfold H2Proof.valCount; omega
      · have hsub : B ⊆ H2Proof.valSet v b := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB i hi⟩
        have := Finset.card_le_card hsub
        unfold H2Proof.valCount; omega
    exact H2Proof.inv_implies_reachZero hp hq op hpq hn hinv
  · push Not at hab
    subst hab
    have hF_empty : ∀ r, r ∉ H2Proof.FSet p q n := fun r hr => hsep ⟨r, hr⟩ rfl
    by_cases ha0 : a = 0
    · refine ⟨fun i => (v i : ℚ), A, Relation.ReflTransGen.refl, Or.inl hAcard, ?_⟩
      rw [Finset.sum_eq_zero]
      intro i hi; rw [hA i hi, ha0, Int.cast_zero]
    · have hex : ∃ x : Fin n, v x ≠ a := by
        by_contra hall; push Not at hall
        have hsum : ∑ i : Fin n, v i = (n : ℤ) * a := by
          rw [Finset.sum_congr rfl (fun i _ => hall i), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        rw [hv] at hsum
        have := mul_eq_zero.mp hsum.symm
        rcases this with hn0 | ha0'
        · have : (0 : ℤ) < (n : ℤ) := by omega
          omega
        · exact ha0 ha0'
      obtain ⟨x, hxa⟩ := hex
      have hxA : x ∉ A := fun hm => hxa (hA x hm)
      have hxB : x ∉ B := fun hm => hxa (hB x hm)
      obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq (by rw [hBcard]; omega : p - 1 ≤ B.card)
      have hxB' : x ∉ B' := fun hm => hxB (hB'B hm)
      let S := insert x B'
      have hScard : S.card = p := by
        dsimp [S]; rw [Finset.card_insert_of_notMem hxB', hB'card]; have := hp.pos; omega
      have hSA : Disjoint S A := by
        rw [Finset.disjoint_left]; intro i hiS hiA
        rcases Finset.mem_insert.mp hiS with rfl | hiB'
        · exact hxA hiA
        · exact Finset.disjoint_left.mp hAB hiA (hB'B hiB')
      let m : ℤ := v x + ((p - 1 : ℕ) : ℤ) * a
      have hSsum : ∑ i ∈ S, v i = m := by
        dsimp [S, m]
        rw [Finset.sum_insert hxB']
        have hB'sum : ∑ i ∈ B', v i = ((p - 1 : ℕ) : ℤ) * a := by
          calc ∑ i ∈ B', v i = ∑ _i ∈ B', a := Finset.sum_congr rfl fun i hi => hB i (hB'B hi)
            _ = ((p - 1 : ℕ) : ℤ) * a := by rw [Finset.sum_const, hB'card, nsmul_eq_mul]
        rw [hB'sum]
      let w : Fin n → ℤ := fun i => if i ∈ S then m else (p : ℤ) * v i
      let y : Fin n → ℚ := fun i => (1 / (p : ℚ)) * (w i : ℚ)
      have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hstep : Step p q (fun i => (v i : ℚ)) y := by
        refine ⟨S, Or.inl hScard, fun i => ?_⟩
        dsimp only [y, w]
        split_ifs with hi
        · have hqS : ∑ j ∈ S, (v j : ℚ) = (m : ℚ) := by rw [← Int.cast_sum, hSsum]
          rw [hqS, hScard]; ring
        · push_cast; field_simp [hpq0]
      have hwinv : H2Proof.Inv p q n w := by
        refine ⟨?_, ?_, (p : ℤ) * a, m, ?_, ?_, ?_⟩
        · rw [← S.sum_add_sum_compl w]
          have h1 : ∑ i ∈ S, w i = (p : ℤ) * ∑ i ∈ S, v i := by
            calc ∑ i ∈ S, w i = ∑ _i ∈ S, m := Finset.sum_congr rfl fun i hi => by simp [w, hi]
              _ = (p : ℤ) * m := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
              _ = (p : ℤ) * ∑ i ∈ S, v i := by rw [hSsum]
          have h2 : ∑ i ∈ Sᶜ, w i = (p : ℤ) * ∑ i ∈ Sᶜ, v i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => by simp [w, Finset.mem_compl.mp hi]
          rw [h1, h2, ← mul_add, S.sum_add_sum_compl v, hv, mul_zero]
        · intro r hr; exact absurd hr (hF_empty r)
        · dsimp [m]
          have hp2 := hp.two_le
          intro heq
          have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [h1] at heq; apply hxa; linarith
        · have hsub : A ⊆ H2Proof.valSet w ((p : ℤ) * a) := fun i hi => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hiS : i ∉ S := Finset.disjoint_right.mp hSA hi
            simp only [w, if_neg hiS, hA i hi]
          have := Finset.card_le_card hsub
          unfold H2Proof.valCount; omega
        · have hsub : S ⊆ H2Proof.valSet w m := fun i hi => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            simp only [w, if_pos hi]
          have := Finset.card_le_card hsub
          unfold H2Proof.valCount; omega
      obtain ⟨z, T, hpath, hTcard, hTsum⟩ := H2Proof.inv_implies_reachZero hp hq op hpq hn hwinv
      refine ⟨fun i => (1 / (p : ℚ)) * z i, T, ?_, hTcard, ?_⟩
      · exact Relation.ReflTransGen.head hstep (H2Proof.path_scale (1 / (p : ℚ)) hpath)
      · rw [← Finset.mul_sum, hTsum, mul_zero]
