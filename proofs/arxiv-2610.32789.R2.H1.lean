import OMAReductions.R_arxiv_2610_32789_R2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Binary Case of Conjecture 1.7 of arXiv:2610.32789 (`q = 2`)

Proves `OMA.R_arxiv_2610_32789_R2.H1`:
for every `h ≥ 1`, `T 2 n (2 * h) =Θ[atTop] 2^n / n^h`.

* Lower bound: binary BCH syndrome map into `(GaloisField 2 (Nat.log 2 n + 1))^h`
  with distinct nonzero evaluation points, pigeonhole for a large fiber, characteristic-2
  Frobenius squaring to deduce all power sums `1 ≤ k ≤ 2 * h` vanish, and Vandermonde
  nonsingularity (`Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero`) to forbid any
  distance `≤ 2 * h` (hence no edges and no triangles in `H_2(n, 2h)`).
* Upper bound: binary symmetric-difference averaging over the `(2t + 1)`-layer
  (`h = t + 1`), ruling out 3-sunflowers with core size `t`, bounding link hitting sets,
  establishing a `t`-element generating seed via a harmonic double-counting intersection
  lemma, and counting bounded `(t + 2)`-step closures.
-/

namespace OMA.Arxiv261032789R2H1

open Asymptotics Filter Finset OMA.S_arxiv_2610_32789

/-! ### Part 1: Binary BCH Lower Bound -/

private lemma bddAbove_triangleFree_cards (n r : ℕ) :
    BddAbove {k | ∃ A : Finset (Fin n → Fin 2), A.card = k ∧
      ((hammingGraph 2 n r).induce (A : Set (Fin n → Fin 2))).CliqueFree 3} := by
  refine ⟨2 ^ n, ?_⟩
  rintro k ⟨A, rfl, _⟩
  calc A.card ≤ Fintype.card (Fin n → Fin 2) := Finset.card_le_univ A
    _ = 2 ^ n := by simp

private lemma cliqueFree_three_of_no_dist {n r : ℕ} (A : Finset (Fin n → Fin 2))
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → hammingDist x y ≠ r) :
    ((hammingGraph 2 n r).induce (A : Set (Fin n → Fin 2))).CliqueFree 3 := by
  intro s hs
  have hlt : 1 < s.card := by
    have hcard : s.card = 3 := hs.2
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
  have hadj : (hammingGraph 2 n r).Adj u.1 v.1 := hs.1 hu hv huv
  rw [hammingGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with h1 | h2
  · exact hno u.1 u.2 v.1 v.2 hadj.1 h1
  · rw [hammingDist_comm] at h2
    exact hno u.1 u.2 v.1 v.2 hadj.1 h2

private lemma bch_lower_nat (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    2 ^ n ≤ 2 ^ h * n ^ h * T 2 n (2 * h) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m : ℕ := Nat.log 2 n + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  have hn_lt_pow : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpow_le : 2 ^ m ≤ 2 * n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    calc 2 ^ m = 2 ^ Nat.log 2 n * 2 := by simp [m, pow_succ]
      _ ≤ n * 2 := Nat.mul_le_mul_right 2 h1
      _ = 2 * n := by ring
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm_ne
  have hchar2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ a : K, a + a = 0 := fun a => by
    rw [← two_mul, hchar2, zero_mul]
  have hsum_sq : ∀ (s : Finset (Fin n)) (g : Fin n → K),
      (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      calc (g a + ∑ i ∈ s, g i) ^ 2
          = g a ^ 2 + (2 : K) * (g a * ∑ i ∈ s, g i) + (∑ i ∈ s, g i) ^ 2 := by ring
        _ = g a ^ 2 + (∑ i ∈ s, g i) ^ 2 := by rw [hchar2, zero_mul, add_zero]
  let U : Finset K := Finset.univ.erase 0
  have hU_card : n ≤ U.card := by
    have h0 : (0 : K) ∈ (Finset.univ : Finset K) := Finset.mem_univ 0
    rw [Finset.card_erase_of_mem h0, Finset.card_univ, hcardK]
    omega
  obtain ⟨P, hPU, hPcard⟩ := Finset.exists_subset_card_eq hU_card
  let eP : Fin n ≃ P := (Fintype.equivFinOfCardEq (by simp [hPcard])).symm
  let α : Fin n → K := fun i => (eP i).1
  have hα_inj : Function.Injective α := by
    intro i j hij
    exact eP.injective (Subtype.ext hij)
  have hα_ne : ∀ i : Fin n, α i ≠ 0 := by
    intro i
    have hmem : (eP i).1 ∈ U := hPU (eP i).2
    exact (Finset.mem_erase.mp hmem).1
  let Φ : (Fin n → Fin 2) → (Fin h → K) := fun x j =>
    ∑ i : Fin n, if x i = 1 then α i ^ (2 * j.val + 1) else 0
  let fiber : (Fin h → K) → Finset (Fin n → Fin 2) := fun c =>
    Finset.univ.filter fun x => Φ x = c
  have hne_cod : (Finset.univ : Finset (Fin h → K)).Nonempty :=
    ⟨0, Finset.mem_univ 0⟩
  obtain ⟨c₀, _, hc₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin h → K)) (fun c => (fiber c).card) hne_cod
  let A : Finset (Fin n → Fin 2) := fiber c₀
  have hA_pigeon : 2 ^ n ≤ (2 ^ m) ^ h * A.card := by
    have hsum :
        (Finset.univ : Finset (Fin n → Fin 2)).card =
          ∑ c : Fin h → K, (fiber c).card := by
      simpa [fiber] using
        (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin n → Fin 2)))
          (t := (Finset.univ : Finset (Fin h → K)))
          (f := Φ) (fun _ _ => Finset.mem_univ _))
    have hle :
        ∑ c : Fin h → K, (fiber c).card ≤
          ∑ _c : Fin h → K, A.card :=
      Finset.sum_le_sum fun c _ => hc₀_max c (Finset.mem_univ c)
    have hcard_dom : (Finset.univ : Finset (Fin n → Fin 2)).card = 2 ^ n := by simp
    have hcard_cod : (Finset.univ : Finset (Fin h → K)).card = (2 ^ m) ^ h := by
      simp [hcardK]
    rw [hcard_dom] at hsum
    rw [Finset.sum_const, smul_eq_mul, hcard_cod] at hle
    exact hsum.le.trans hle
  have hA_no_dist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → hammingDist x y ≠ 2 * h := by
    intro x hx y hy hxy hdist
    have hΦ : Φ x = Φ y := by
      have hx' : Φ x = c₀ := (Finset.mem_filter.mp hx).2
      have hy' : Φ y = c₀ := (Finset.mem_filter.mp hy).2
      exact hx'.trans hy'.symm
    let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
    have hScard : S.card = 2 * h := by
      simpa [S, hammingDist] using hdist
    have hodd : ∀ j : Fin h, ∑ i ∈ S, α i ^ (2 * j.val + 1) = 0 := by
      intro j
      have h0 : Φ x j + Φ y j = 0 := by
        rw [hΦ]
        exact hadd_self (Φ y j)
      have hpoint : ∀ i : Fin n,
          (if x i = 1 then α i ^ (2 * j.val + 1) else 0) +
            (if y i = 1 then α i ^ (2 * j.val + 1) else 0) =
          if x i ≠ y i then α i ^ (2 * j.val + 1) else 0 := by
        have fin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        intro i
        rcases fin2_cases (x i) with hx | hx <;>
          rcases fin2_cases (y i) with hy | hy <;>
          simp [hx, hy, hadd_self]
      have hrew :
          Φ x j + Φ y j = ∑ i ∈ S, α i ^ (2 * j.val + 1) := by
        dsimp [Φ, S]
        rw [← Finset.sum_add_distrib]
        simp_rw [hpoint, Finset.sum_filter]
      exact hrew.symm.trans h0
    have hall : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * h → ∑ i ∈ S, α i ^ k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk1 hk2
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hr1 : 1 ≤ r := by omega
          have hrlt : r < k := by omega
          have hr2 : r ≤ 2 * h := by omega
          have hih := ih r hrlt hr1 hr2
          have hsq := hsum_sq S (fun i => α i ^ r)
          rw [hih, zero_pow (by decide : 2 ≠ 0)] at hsq
          have hexp : ∀ i ∈ S, (α i ^ r) ^ 2 = α i ^ k := by
            intro i _
            rw [← pow_mul]
            congr 1
            omega
          rw [← Finset.sum_congr rfl hexp]
          exact hsq.symm
        · have hrh : r < h := by omega
          simpa [hr] using hodd ⟨r, hrh⟩
    let d := S.card
    have hd_pos : 0 < d := by omega
    let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [d])).symm
    let f : Fin d → K := fun j => α (eS j).1
    have hf_inj : Function.Injective f := fun a b hab =>
      eS.injective (Subtype.ext (hα_inj hab))
    have hfv : ∀ r : Fin d, (∑ j : Fin d, f j * f j ^ (r : ℕ)) = 0 := by
      intro r
      have h1 : (∑ j : Fin d, f j * f j ^ (r : ℕ)) = ∑ j : Fin d, f j ^ (r.val + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [h1]
      have h2 : ∑ j : Fin d, f j ^ (r.val + 1) = ∑ i ∈ S, α i ^ (r.val + 1) := by
        calc ∑ j : Fin d, f j ^ (r.val + 1)
            = ∑ s : S, α s.1 ^ (r.val + 1) :=
              Fintype.sum_equiv eS _ _ (fun _ => rfl)
          _ = ∑ i ∈ S, α i ^ (r.val + 1) := Finset.sum_coe_sort S (fun i => α i ^ (r.val + 1))
      rw [h2]
      exact hall (r.val + 1) (by omega) (by omega)
    have hf_zero : f = 0 :=
      Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hfv
    have hcontra : f ⟨0, hd_pos⟩ = 0 := congrFun hf_zero ⟨0, hd_pos⟩
    exact hα_ne (eS ⟨0, hd_pos⟩).1 hcontra
  have hA_le_T : A.card ≤ T 2 n (2 * h) := by
    refine le_csSup (bddAbove_triangleFree_cards n (2 * h)) ?_
    exact ⟨A, rfl, cliqueFree_three_of_no_dist A hA_no_dist⟩
  calc 2 ^ n
      ≤ (2 ^ m) ^ h * A.card := hA_pigeon
    _ ≤ (2 * n) ^ h * T 2 n (2 * h) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hpow_le h) hA_le_T
    _ = 2 ^ h * n ^ h * T 2 n (2 * h) := by rw [mul_pow]

private lemma binary_lower_bound (h : ℕ) (hh : 1 ≤ h) :
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop]
      (fun n : ℕ => (T 2 n (2 * h) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ) ^ h, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  have hnat := bch_lower_nat h n hh hn
  have hreal : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ h * (n : ℝ) ^ h * (T 2 n (2 * h) : ℝ) := by
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ h := pow_pos (by exact_mod_cast (by omega : 0 < n)) h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [div_le_iff₀ hn_pos]
  linarith

/-! ### Part 2: Binary Upper Bound via Symmetric-Difference Averaging & Bounded Closures -/

private lemma exists_small_intersection {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (I : Finset β) (F : β → Finset α) (hlt : U.card < I.card) :
    ∃ J ⊆ I, J.Nonempty ∧ (U.filter fun u => ∀ i ∈ J, u ∈ F i).card + 1 = J.card := by
  classical
  induction hU : U.card using Nat.strong_induction_on generalizing U I with
  | _ m ih =>
    subst hU
    by_cases hempty : ∃ i ∈ I, (U ∩ F i) = ∅
    · obtain ⟨i, hi, h0⟩ := hempty
      refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i, ?_⟩
      have hfilt : (U.filter fun u => ∀ j ∈ ({i} : Finset β), u ∈ F j) = U ∩ F i := by
        ext u; simp
      rw [hfilt, h0]
      simp
    push Not at hempty
    let row : β → Finset α := fun i => U ∩ F i
    let deg : α → Finset β := fun u => I.filter fun i => u ∈ F i
    have hrow_pos : ∀ i ∈ I, 0 < (row i).card := fun i hi =>
      Finset.card_pos.mpr (hempty i hi)
    -- Harmonic double counting finds an incident pair (u, i) with |row i| < |deg u|.
    have hpair : ∃ i ∈ I, ∃ u ∈ row i, (row i).card < (deg u).card := by
      by_contra hno
      push Not at hno
      have h1 :
          (I.card : ℚ) = ∑ i ∈ I, ∑ u ∈ row i, (1 : ℚ) / ((row i).card : ℚ) := by
        have each : ∀ i ∈ I, ∑ _u ∈ row i, (1 : ℚ) / ((row i).card : ℚ) = 1 := by
          intro i hi
          have hne : ((row i).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hrow_pos i hi).ne'
          simp [hne]
        rw [Finset.sum_congr rfl each]
        simp
      have h2 :
          ∑ i ∈ I, ∑ u ∈ row i, (1 : ℚ) / ((row i).card : ℚ) ≤
            ∑ i ∈ I, ∑ u ∈ row i, (1 : ℚ) / ((deg u).card : ℚ) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun u hu => ?_
        have hdeg_pos : 0 < (deg u).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hu).2⟩⟩
        exact one_div_le_one_div_of_le (by exact_mod_cast hdeg_pos)
          (by exact_mod_cast hno i hi u hu)
      have h3 :
          ∑ i ∈ I, ∑ u ∈ row i, (1 : ℚ) / ((deg u).card : ℚ) =
            ∑ u ∈ U, ∑ _i ∈ deg u, (1 : ℚ) / ((deg u).card : ℚ) := by
        have hlhs :
            ∑ i ∈ I, ∑ u ∈ row i, (1 : ℚ) / ((deg u).card : ℚ) =
              ∑ i ∈ I, ∑ u ∈ U, if u ∈ F i then (1 : ℚ) / ((deg u).card : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
        have hrhs :
            ∑ u ∈ U, ∑ _i ∈ deg u, (1 : ℚ) / ((deg u).card : ℚ) =
              ∑ u ∈ U, ∑ i ∈ I, if u ∈ F i then (1 : ℚ) / ((deg u).card : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
        rw [hlhs, hrhs, Finset.sum_comm]
      have h4 :
          ∑ u ∈ U, ∑ _i ∈ deg u, (1 : ℚ) / ((deg u).card : ℚ) ≤ (U.card : ℚ) := by
        have each : ∀ u ∈ U, ∑ _i ∈ deg u, (1 : ℚ) / ((deg u).card : ℚ) ≤ 1 := by
          intro u _
          by_cases hd : (deg u).card = 0
          · simp [Finset.card_eq_zero.mp hd]
          · have hne : ((deg u).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
            simp [hne]
        calc ∑ u ∈ U, ∑ _i ∈ deg u, (1 : ℚ) / ((deg u).card : ℚ)
            ≤ ∑ _u ∈ U, (1 : ℚ) := Finset.sum_le_sum each
          _ = (U.card : ℚ) := by simp
      have hcard_le : (I.card : ℚ) ≤ (U.card : ℚ) := by linarith
      have : I.card ≤ U.card := by exact_mod_cast hcard_le
      omega
    obtain ⟨i, hi, u, hu, hlt_deg⟩ := hpair
    let U' : Finset α := (row i).erase u
    let I' : Finset β := (deg u).erase i
    have hU'_card : U'.card = (row i).card - 1 := Finset.card_erase_of_mem hu
    have hi_deg : i ∈ deg u := Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hu).2⟩
    have hI'_card : I'.card = (deg u).card - 1 := Finset.card_erase_of_mem hi_deg
    have hrow_le : (row i).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    have hU'_lt_U : U'.card < U.card := by
      have := hrow_pos i hi
      omega
    have hU'_lt_I' : U'.card < I'.card := by
      have := hrow_pos i hi
      omega
    obtain ⟨J, hJI', hJne, hJeq⟩ := ih U'.card hU'_lt_U U' I' hU'_lt_I' rfl
    have hi_not_J : i ∉ J := fun hmem => (Finset.mem_erase.mp (hJI' hmem)).1 rfl
    have hJ_sub_I : insert i J ⊆ I := by
      refine Finset.insert_subset hi fun j hj => ?_
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hJI' hj)).2).1
    have hfilt_eq :
        (U.filter fun a => ∀ j ∈ insert i J, a ∈ F j) =
          insert u (U'.filter fun a => ∀ j ∈ J, a ∈ F j) := by
      ext a
      by_cases ha : a = u
      · subst ha
        simp only [Finset.mem_filter, Finset.mem_insert, true_or, iff_true]
        refine ⟨(Finset.mem_inter.mp hu).1, fun j hj => ?_⟩
        rcases hj with rfl | hj'
        · exact (Finset.mem_inter.mp hu).2
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hJI' hj')).2).2
      · simp only [Finset.mem_filter, Finset.mem_insert, ha, false_or, U', row,
          Finset.mem_erase, Finset.mem_inter, ne_eq, not_false_eq_true, true_and]
        constructor
        · rintro ⟨haU, hall⟩
          exact ⟨⟨haU, hall i (Or.inl rfl)⟩,
            fun j hj => hall j (Or.inr hj)⟩
        · rintro ⟨⟨haU, haFi⟩, hall⟩
          refine ⟨haU, fun j hj => ?_⟩
          rcases hj with rfl | hj'
          · exact haFi
          · exact hall j hj'
    refine ⟨insert i J, hJ_sub_I, Finset.insert_nonempty i J, ?_⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem (by simp [U']),
      Finset.card_insert_of_notMem hi_not_J]
    omega

private def IsHitClosed {α : Type*} [DecidableEq α] (E : Finset α) (t : ℕ)
    (hit : Finset α → Finset α) (C : Finset α) : Prop :=
  ∀ S ⊆ C, S.card = t → hit S ∩ E ⊆ C

private lemma exists_generating_seed {α : Type*} [DecidableEq α] (E : Finset α) (t : ℕ)
    (hit : Finset α → Finset α) (hE : E.card = 2 * t + 1)
    (hext : ∀ S ⊆ E, S.card = t → ∃ x ∈ hit S ∩ E, x ∉ S) :
    ∃ S ⊆ E, S.card = t ∧ ∀ C ⊆ E, IsHitClosed E t hit C → S ⊆ C → E ⊆ C := by
  classical
  let Gen : Finset α → Prop := fun S =>
    ∀ C ⊆ E, IsHitClosed E t hit C → S ⊆ C → E ⊆ C
  let seeds := E.powerset.filter Gen
  have hE_mem : E ∈ seeds :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, fun _ _ _ h => h⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seeds Finset.card ⟨E, hE_mem⟩
  have hSE : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hSgen : Gen S := (Finset.mem_filter.mp hS_mem).2
  suffices hScard : S.card ≤ t by
    obtain ⟨U, hSU, hUE, hUcard⟩ :=
      Finset.exists_subsuperset_card_eq hSE hScard (by omega : t ≤ E.card)
    exact ⟨U, hUE, hUcard, fun C hCE hCcl hUC => hSgen C hCE hCcl (hSU.trans hUC)⟩
  by_contra hbig
  push Not at hbig
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq (by omega : t + 1 ≤ S.card)
  have hIE : I ⊆ E := hIS.trans hSE
  have hex_omit : ∀ i ∈ I,
      ∃ C : Finset α, C ⊆ E ∧ IsHitClosed E t hit C ∧ S.erase i ⊆ C ∧ i ∉ C := by
    intro i hi
    have hiS : i ∈ S := hIS hi
    have hnot : ¬ Gen (S.erase i) := by
      intro hgen
      have hmem : S.erase i ∈ seeds :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i S).trans hSE), hgen⟩
      have hle := hS_min (S.erase i) hmem
      have hlt := Finset.card_erase_lt_of_mem hiS
      omega
    simp only [Gen, not_forall, exists_prop] at hnot
    obtain ⟨C, hCE, hCcl, hsub, hnotE⟩ := hnot
    refine ⟨C, hCE, hCcl, hsub, fun hiC => hnotE (hSgen C hCE hCcl ?_)⟩
    intro x hx
    by_cases hxi : x = i
    · exact hxi ▸ hiC
    · exact hsub (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  choose! F hFE hFcl hFsub hFmiss using hex_omit
  have hU_lt_I : (E \ I).card < I.card := by
    rw [Finset.card_sdiff_of_subset hIE, hE, hIcard]
    omega
  obtain ⟨J, hJI, hJne, hJeq⟩ := exists_small_intersection (E \ I) I F hU_lt_I
  let C : Finset α := E.filter fun x => ∀ j ∈ J, x ∈ F j
  have hCI : C ∩ I = I \ J := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxI, fun hxJ => ?_⟩
      exact hFmiss x hxI ((Finset.mem_filter.mp hxC).2 x hxJ)
    · intro hx
      obtain ⟨hxI, hxnotJ⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hIE hxI, fun j hj => ?_⟩, hxI⟩
      have hxj : x ≠ j := fun heq => hxnotJ (heq ▸ hj)
      exact hFsub j (hJI hj) (Finset.mem_erase.mpr ⟨hxj, hIS hxI⟩)
  have hCsdiff : C \ I = (E \ I).filter fun u => ∀ j ∈ J, u ∈ F j := by
    ext u
    simp [C, and_assoc, and_left_comm, and_comm]
  have hCcard : C.card = t := by
    have hsplit := Finset.card_inter_add_card_sdiff C I
    rw [hCI, hCsdiff, Finset.card_sdiff_of_subset hJI, hIcard] at hsplit
    have hJle : J.card ≤ t + 1 := hIcard ▸ Finset.card_le_card hJI
    have hJpos : 1 ≤ J.card := Finset.card_pos.mpr hJne
    omega
  have hCE : C ⊆ E := Finset.filter_subset _ E
  obtain ⟨x, hx, hxnotC⟩ := hext C hCE hCcard
  apply hxnotC
  refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, fun j hj => ?_⟩
  have hCFj : C ⊆ F j := fun a ha => (Finset.mem_filter.mp ha).2 j hj
  exact hFcl j (hJI hj) C hCFj hCcard hx

private def iterClosure {α : Type*} [DecidableEq α] (t : ℕ) (hit : Finset α → Finset α)
    (S : Finset α) : ℕ → Finset α
  | 0 => S
  | j + 1 =>
    let H := iterClosure t hit S j
    H ∪ (H.powersetCard t).biUnion hit

private def closureCap (b t : ℕ) : ℕ → ℕ
  | 0 => t
  | j + 1 =>
    let c := closureCap b t j
    c + c.choose t * b

private lemma iterClosure_card_le {α : Type*} [DecidableEq α] {t b : ℕ}
    {hit : Finset α → Finset α} (hcap : ∀ U, (hit U).card ≤ b) {S : Finset α}
    (hSc : S.card = t) (j : ℕ) :
    (iterClosure t hit S j).card ≤ closureCap b t j := by
  classical
  induction j with
  | zero => simp [iterClosure, closureCap, hSc]
  | succ j ih =>
    let H := iterClosure t hit S j
    have hbi : ((H.powersetCard t).biUnion hit).card ≤ H.card.choose t * b := by
      have h1 : ((H.powersetCard t).biUnion hit).card ≤ ∑ U ∈ H.powersetCard t, (hit U).card :=
        Finset.card_biUnion_le
      have h2 : ∑ U ∈ H.powersetCard t, (hit U).card ≤ ∑ _U ∈ H.powersetCard t, b :=
        Finset.sum_le_sum fun U _ => hcap U
      have h3 : ∑ _U ∈ H.powersetCard t, b = H.card.choose t * b := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
      omega
    have hch : H.card.choose t ≤ (closureCap b t j).choose t :=
      Nat.choose_le_choose t ih
    change (H ∪ (H.powersetCard t).biUnion hit).card ≤
      closureCap b t j + (closureCap b t j).choose t * b
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ih (hbi.trans (Nat.mul_le_mul_right b hch)))

private lemma subset_iterClosure {α : Type*} [DecidableEq α] {E S : Finset α} {t : ℕ}
    {hit : Finset α → Finset α} (hE : E.card = 2 * t + 1) (hSE : S ⊆ E) (hScard : S.card = t)
    (hgen : ∀ C ⊆ E, IsHitClosed E t hit C → S ⊆ C → E ⊆ C) :
    E ⊆ iterClosure t hit S (t + 2) := by
  classical
  let H := iterClosure t hit S
  have hstep : ∀ j, H j ⊆ H (j + 1) := fun j => Finset.subset_union_left
  have hseed : ∀ j, S ⊆ H j := by
    intro j
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => exact ih.trans (hstep j)
  have hgrow : ∀ j, E ⊆ H j ∨ t + j ≤ (E ∩ H j).card := by
    intro j
    induction j with
    | zero =>
      right
      have hsub : S ⊆ E ∩ H 0 := Finset.subset_inter hSE (hseed 0)
      have := Finset.card_le_card hsub
      omega
    | succ j ih =>
      by_cases hfull : E ⊆ H j
      · exact Or.inl (hfull.trans (hstep j))
      let C := E ∩ H j
      have hnotcl : ¬ IsHitClosed E t hit C := by
        intro hcl
        have hEC := hgen C Finset.inter_subset_left hcl (Finset.subset_inter hSE (hseed j))
        exact hfull (hEC.trans Finset.inter_subset_right)
      simp only [IsHitClosed, not_forall, exists_prop] at hnotcl
      obtain ⟨U, hUC, hUcard, hnotSub⟩ := hnotcl
      obtain ⟨x, hx, hxnotC⟩ := Finset.not_subset.mp hnotSub
      have hCsub : C ⊆ E ∩ H (j + 1) := Finset.inter_subset_inter_left (hstep j)
      have hx_in : x ∈ E ∩ H (j + 1) := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, ?_⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, ?_, (Finset.mem_inter.mp hx).1⟩)
        exact Finset.mem_powersetCard.mpr ⟨hUC.trans Finset.inter_subset_right, hUcard⟩
      have hlt : C.card < (E ∩ H (j + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hCsub, fun heq => hxnotC (heq ▸ hx_in)⟩)
      have hprev : t + j ≤ C.card := ih.resolve_left hfull
      exact Or.inr (by omega)
  rcases hgrow (t + 2) with hdone | himp
  · exact hdone
  · have hle : (E ∩ H (t + 2)).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
    omega

private def layerConst (t : ℕ) : ℕ :=
  2 ^ closureCap (2 * (t + 1)) t (t + 2)

private lemma symmDiff_card_of_disjoint_petals {n t : ℕ} {S E D : Finset (Fin n)}
    (hS : S.card = t) (hE : E.card = 2 * t + 1) (hD : D.card = 2 * t + 1)
    (hSE : S ⊆ E) (hSD : S ⊆ D) (hdis : Disjoint (E \ S) (D \ S)) :
    (symmDiff E D).card = 2 * (t + 1) := by
  have heq : symmDiff E D = (E \ S) ∪ (D \ S) := by
    ext a
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨haE, haD⟩ | ⟨haD, haE⟩)
      · exact Or.inl ⟨haE, fun haS => haD (hSD haS)⟩
      · exact Or.inr ⟨haD, fun haS => haE (hSE haS)⟩
    · rintro (⟨haE, haS⟩ | ⟨haD, haS⟩)
      · refine Or.inl ⟨haE, fun haD => ?_⟩
        exact Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mpr ⟨haE, haS⟩)
          (Finset.mem_sdiff.mpr ⟨haD, haS⟩)
      · refine Or.inr ⟨haD, fun haE => ?_⟩
        exact Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mpr ⟨haE, haS⟩)
          (Finset.mem_sdiff.mpr ⟨haD, haS⟩)
  rw [heq, Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff_of_subset hSE, Finset.card_sdiff_of_subset hSD, hE, hD, hS]
  omega

private lemma no_three_sunflower_card_le {n t : ℕ}
    (F : Finset (Finset (Fin n)))
    (hunif : ∀ E ∈ F, E.card = 2 * t + 1)
    (hno3 : ∀ S : Finset (Fin n), S.card = t →
      ∀ E₁ ∈ F, S ⊆ E₁ → ∀ E₂ ∈ F, S ⊆ E₂ → ∀ E₃ ∈ F, S ⊆ E₃ →
        Disjoint (E₁ \ S) (E₂ \ S) → Disjoint (E₁ \ S) (E₃ \ S) →
        Disjoint (E₂ \ S) (E₃ \ S) → False) :
    F.card ≤ n.choose t * layerConst t := by
  classical
  have hcover : ∀ S : Finset (Fin n),
      ∃ U : Finset (Fin n), U.card ≤ 2 * (t + 1) ∧
        (S.card = t → ∀ E ∈ F, S ⊆ E → ∃ x ∈ U ∩ E, x ∉ S) := by
    intro S
    by_cases hSc : S.card = t
    · by_cases h1 : ∃ E₁ ∈ F, S ⊆ E₁
      · obtain ⟨E₁, hE₁F, hSE₁⟩ := h1
        have hE₁s : (E₁ \ S).card = t + 1 := by
          rw [Finset.card_sdiff_of_subset hSE₁, hunif E₁ hE₁F, hSc]; omega
        by_cases h2 : ∃ E₂ ∈ F, S ⊆ E₂ ∧ Disjoint (E₁ \ S) (E₂ \ S)
        · obtain ⟨E₂, hE₂F, hSE₂, hdis12⟩ := h2
          have hE₂s : (E₂ \ S).card = t + 1 := by
            rw [Finset.card_sdiff_of_subset hSE₂, hunif E₂ hE₂F, hSc]; omega
          refine ⟨(E₁ \ S) ∪ (E₂ \ S),
            (Finset.card_union_le _ _).trans (by omega), fun _ E hEF hSE => ?_⟩
          have hnd : ¬ Disjoint ((E₁ \ S) ∪ (E₂ \ S)) (E \ S) := by
            intro hdis
            obtain ⟨hd1, hd2⟩ := Finset.disjoint_union_left.mp hdis
            exact hno3 S hSc E₁ hE₁F hSE₁ E₂ hE₂F hSE₂ E hEF hSE hdis12 hd1 hd2
          obtain ⟨x, hxU, hxE⟩ := Finset.not_disjoint_iff.mp hnd
          exact ⟨x, Finset.mem_inter.mpr ⟨hxU, (Finset.mem_sdiff.mp hxE).1⟩,
            (Finset.mem_sdiff.mp hxE).2⟩
        · refine ⟨E₁ \ S, by omega, fun _ E hEF hSE => ?_⟩
          have hnd : ¬ Disjoint (E₁ \ S) (E \ S) := fun hdis => h2 ⟨E, hEF, hSE, hdis⟩
          obtain ⟨x, hxU, hxE⟩ := Finset.not_disjoint_iff.mp hnd
          exact ⟨x, Finset.mem_inter.mpr ⟨hxU, (Finset.mem_sdiff.mp hxE).1⟩,
            (Finset.mem_sdiff.mp hxE).2⟩
      · exact ⟨∅, by simp, fun _ E hEF hSE => (h1 ⟨E, hEF, hSE⟩).elim⟩
    · exact ⟨∅, by simp, fun h => (hSc h).elim⟩
  choose hit hhit_card hhit_ext using hcover
  let seeds := (Finset.univ : Finset (Fin n)).powersetCard t
  let box : Finset (Fin n) → Finset (Finset (Fin n)) := fun S =>
    (iterClosure t hit S (t + 2)).powerset
  have hsub : F ⊆ seeds.biUnion box := by
    intro E hEF
    obtain ⟨S, hSE, hSc, hgen⟩ :=
      exists_generating_seed E t hit (hunif E hEF) (fun S hSE hSc => hhit_ext S hSc E hEF hSE)
    have hcl := subset_iterClosure (hunif E hEF) hSE hSc hgen
    exact Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, Finset.mem_powerset.mpr hcl⟩
  calc F.card
      ≤ (seeds.biUnion box).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ seeds, (box S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ seeds, layerConst t := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSc : S.card = t := (Finset.mem_powersetCard.mp hS).2
        have hc := iterClosure_card_le hhit_card hSc (t + 2)
        simpa only [box, Finset.card_powerset, layerConst] using
          Nat.pow_le_pow_right (by decide : 0 < 2) hc
    _ = n.choose t * layerConst t := by simp [seeds]

private def setToWord {n : ℕ} (X : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i => if i ∈ X then 1 else 0

private lemma hammingDist_setToWord {n : ℕ} (X Y : Finset (Fin n)) :
    hammingDist (setToWord X) (setToWord Y) = (symmDiff X Y).card := by
  rw [hammingDist]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_symmDiff]
  simp only [Finset.mem_univ, true_and, setToWord]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy]

private lemma setToWord_injective {n : ℕ} : Function.Injective (@setToWord n) := by
  intro X Y h
  ext i
  have hi := congrFun h i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [setToWord, hx, hy] at hi ⊢

private lemma binary_layer_bound {n t : ℕ} (A : Finset (Fin n → Fin 2))
    (hA : ((hammingGraph 2 n (2 * (t + 1))).induce (A : Set _)).CliqueFree 3) :
    n.choose (2 * t + 1) * A.card ≤ 2 ^ n * (n.choose t * layerConst t) := by
  classical
  let B : Finset (Finset (Fin n)) := Finset.univ.filter fun X => setToWord X ∈ A
  have hBcard : B.card = A.card := by
    have hbij : B.image setToWord = A := by
      ext w
      constructor
      · intro hw
        obtain ⟨X, hXB, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hXB).2
      · intro hw
        have fin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i => w i = 1), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          convert hw using 1
          ext i
          rcases fin2_cases (w i) with h | h <;> simp [setToWord, h]
        · ext i
          rcases fin2_cases (w i) with h | h <;> simp [setToWord, h]
    rw [← hbij, Finset.card_image_of_injective _ setToWord_injective]
  have hBno3 : ∀ X Y Z : Finset (Fin n), X ∈ B → Y ∈ B → Z ∈ B →
      (symmDiff X Y).card = 2 * (t + 1) →
      (symmDiff X Z).card = 2 * (t + 1) →
      (symmDiff Y Z).card = 2 * (t + 1) → False := by
    intro X Y Z hXB hYB hZB hXY hXZ hYZ
    have hxA : setToWord X ∈ A := (Finset.mem_filter.mp hXB).2
    have hyA : setToWord Y ∈ A := (Finset.mem_filter.mp hYB).2
    have hzA : setToWord Z ∈ A := (Finset.mem_filter.mp hZB).2
    have hdXY : hammingDist (setToWord X) (setToWord Y) = 2 * (t + 1) := by
      rw [hammingDist_setToWord, hXY]
    have hdXZ : hammingDist (setToWord X) (setToWord Z) = 2 * (t + 1) := by
      rw [hammingDist_setToWord, hXZ]
    have hdYZ : hammingDist (setToWord Y) (setToWord Z) = 2 * (t + 1) := by
      rw [hammingDist_setToWord, hYZ]
    have hneXY : setToWord X ≠ setToWord Y := by
      intro heq; rw [heq, hammingDist_self] at hdXY; omega
    have hneXZ : setToWord X ≠ setToWord Z := by
      intro heq; rw [heq, hammingDist_self] at hdXZ; omega
    have hneYZ : setToWord Y ≠ setToWord Z := by
      intro heq; rw [heq, hammingDist_self] at hdYZ; omega
    let u : A := ⟨setToWord X, hxA⟩
    let v : A := ⟨setToWord Y, hyA⟩
    let w : A := ⟨setToWord Z, hzA⟩
    have huv : u ≠ v := fun h => hneXY (congrArg Subtype.val h)
    have huw : u ≠ w := fun h => hneXZ (congrArg Subtype.val h)
    have hvw : v ≠ w := fun h => hneYZ (congrArg Subtype.val h)
    refine hA ({u, v, w} : Finset A) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      change (hammingGraph 2 n (2 * (t + 1))).Adj a.1 b.1
      rw [hammingGraph, SimpleGraph.fromRel_adj]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨hneXY, Or.inl hdXY⟩
      · exact ⟨hneXZ, Or.inl hdXZ⟩
      · exact ⟨hneXY.symm, Or.inr hdXY⟩
      · exact (hab rfl).elim
      · exact ⟨hneYZ, Or.inl hdYZ⟩
      · exact ⟨hneXZ.symm, Or.inr hdXZ⟩
      · exact ⟨hneYZ.symm, Or.inr hdYZ⟩
      · exact (hab rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  let L : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (2 * t + 1)
  have hdouble :
      L.card * B.card =
        ∑ X : Finset (Fin n), (L.filter fun E => symmDiff X E ∈ B).card := by
    have h1 :
        ∑ X : Finset (Fin n), (L.filter fun E => symmDiff X E ∈ B).card =
          ∑ E ∈ L, (Finset.univ.filter fun X : Finset (Fin n) => symmDiff X E ∈ B).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ E ∈ L,
        (Finset.univ.filter fun X : Finset (Fin n) => symmDiff X E ∈ B).card = B.card := by
      intro E _
      refine Finset.card_bij (fun X _ => symmDiff X E)
        (fun X hX => (Finset.mem_filter.mp hX).2)
        (fun X₁ _ X₂ _ heq => by
          have := congrArg (fun Z => symmDiff Z E) heq
          simpa [symmDiff_symmDiff_cancel_right] using this)
        (fun Y hY => ⟨symmDiff Y E,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [symmDiff_symmDiff_cancel_right] using hY⟩,
          symmDiff_symmDiff_cancel_right E Y⟩)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hslice : ∀ X : Finset (Fin n),
      (L.filter fun E => symmDiff X E ∈ B).card ≤ n.choose t * layerConst t := by
    intro X
    let FX := L.filter fun E => symmDiff X E ∈ B
    refine no_three_sunflower_card_le FX
      (fun E hE => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2) ?_
    intro S hSc E₁ hE₁ hSE₁ E₂ hE₂ hSE₂ E₃ hE₃ hSE₃ hd12 hd13 hd23
    have hsd : ∀ P Q : Finset (Fin n), symmDiff (symmDiff X P) (symmDiff X Q) = symmDiff P Q := by
      intro P Q
      rw [symmDiff_assoc, ← symmDiff_assoc P X Q, symmDiff_comm P X,
        symmDiff_assoc X P Q, ← symmDiff_assoc X X (symmDiff P Q), symmDiff_self, bot_symmDiff]
    have hE₁c : E₁.card = 2 * t + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁).1).2
    have hE₂c : E₂.card = 2 * t + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₂).1).2
    have hE₃c : E₃.card = 2 * t + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₃).1).2
    exact hBno3 (symmDiff X E₁) (symmDiff X E₂) (symmDiff X E₃)
      (Finset.mem_filter.mp hE₁).2 (Finset.mem_filter.mp hE₂).2 (Finset.mem_filter.mp hE₃).2
      (by rw [hsd]; exact symmDiff_card_of_disjoint_petals hSc hE₁c hE₂c hSE₁ hSE₂ hd12)
      (by rw [hsd]; exact symmDiff_card_of_disjoint_petals hSc hE₁c hE₃c hSE₁ hSE₃ hd13)
      (by rw [hsd]; exact symmDiff_card_of_disjoint_petals hSc hE₂c hE₃c hSE₂ hSE₃ hd23)
  have hLcard : L.card = n.choose (2 * t + 1) := by simp [L]
  rw [← hBcard, ← hLcard, hdouble]
  calc ∑ X : Finset (Fin n), (L.filter fun E => symmDiff X E ∈ B).card
      ≤ ∑ _X : Finset (Fin n), (n.choose t * layerConst t) :=
        Finset.sum_le_sum fun X _ => hslice X
    _ = 2 ^ n * (n.choose t * layerConst t) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private lemma binary_upper_bound (h : ℕ) (hh : 1 ≤ h) :
    (fun n : ℕ => (T 2 n (2 * h) : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ h) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  let k : ℕ := 2 * t + 1
  let C : ℕ := 2 ^ k * k.factorial * layerConst t
  refine Asymptotics.isBigO_iff.mpr ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨2 * k, ?_⟩⟩
  intro n hn
  have hn_pos : 0 < n := by dsimp [k] at hn; omega
  have hpow_choose : n ^ k ≤ 2 ^ k * k.factorial * n.choose k := calc
    n ^ k ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 2 ^ k * (n + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * n.descFactorial k :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)
    _ = 2 ^ k * k.factorial * n.choose k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos (by dsimp [k] at hn; omega)
  have hT_bound : n.choose k * T 2 n (2 * (t + 1)) ≤ 2 ^ n * (n.choose t * layerConst t) := by
    rw [Nat.mul_comm]
    refine (Nat.le_div_iff_mul_le hchoose_pos).mp ?_
    refine csSup_le' ?_
    rintro _ ⟨A, rfl, hA⟩
    refine (Nat.le_div_iff_mul_le hchoose_pos).mpr ?_
    rw [Nat.mul_comm]
    exact binary_layer_bound A hA
  have hmul : n ^ t * (n ^ (t + 1) * T 2 n (2 * (t + 1))) ≤ n ^ t * (C * 2 ^ n) := calc
    n ^ t * (n ^ (t + 1) * T 2 n (2 * (t + 1)))
        = n ^ k * T 2 n (2 * (t + 1)) := by
          rw [← mul_assoc, ← pow_add]; congr 2; dsimp [k]; omega
    _ ≤ (2 ^ k * k.factorial * n.choose k) * T 2 n (2 * (t + 1)) :=
        Nat.mul_le_mul_right _ hpow_choose
    _ = (2 ^ k * k.factorial) * (n.choose k * T 2 n (2 * (t + 1))) := mul_assoc _ _ _
    _ ≤ (2 ^ k * k.factorial) * (2 ^ n * (n.choose t * layerConst t)) :=
        Nat.mul_le_mul_left _ hT_bound
    _ ≤ (2 ^ k * k.factorial) * (2 ^ n * (n ^ t * layerConst t)) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow n t)))
    _ = n ^ t * (C * 2 ^ n) := by dsimp [C]; ring
  have hcancel : n ^ (t + 1) * T 2 n (2 * (t + 1)) ≤ C * 2 ^ n :=
    Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hn_pos)
  have hreal : (n : ℝ) ^ (t + 1) * (T 2 n (2 * (t + 1)) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast hcancel
  have hnp : (0 : ℝ) < (n : ℝ) ^ (t + 1) := pow_pos (by exact_mod_cast hn_pos) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  exact (le_div_iff₀ hnp).mpr (by linarith)

end OMA.Arxiv261032789R2H1

theorem OMA.solution : OMA.R_arxiv_2610_32789_R2.H1 := by
  intro h hh
  exact ⟨OMA.Arxiv261032789R2H1.binary_upper_bound h hh,
    OMA.Arxiv261032789R2H1.binary_lower_bound h hh⟩
