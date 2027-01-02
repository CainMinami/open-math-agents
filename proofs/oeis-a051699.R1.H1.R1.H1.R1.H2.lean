import OMAReductions.R_oeis_a051699_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Credit: @thatoneguy006 and @kumagi, for the half-gap comparison in the reduction.
A vacant window meets no prime on its right. Each complete gap of length g
contributes exactly g - r vacant starts, and passing to twice the integer half
of the gap changes that count by at most one.
-/

private lemma card_Ico_lt (a b r : ℕ) :
    ((Finset.Ico a b).filter fun j => j + r < b).card = b - a - r := by
  have heq : (Finset.Ico a b).filter (fun j => j + r < b) = Finset.Ico a (b - r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [heq, Nat.card_Ico]
  omega

private lemma sum_gap_cards {p : ℕ → ℕ} {vac : ℕ → Prop} [DecidablePred vac]
    (mono : Monotone p) (k : ℕ) :
    ((Finset.Ico (p 0) (p k)).filter vac).card =
      ∑ i ∈ Finset.range k, ((Finset.Ico (p i) (p (i + 1))).filter vac).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hab : p 0 ≤ p k := mono (Nat.zero_le _)
    have hbc : p k ≤ p (k + 1) := mono (Nat.le_succ _)
    have hun : Finset.Ico (p 0) (p (k + 1)) =
        Finset.Ico (p 0) (p k) ∪ Finset.Ico (p k) (p (k + 1)) := by
      rw [Finset.Ico_union_Ico_eq_Ico hab hbc]
    have hdis : Disjoint ((Finset.Ico (p 0) (p k)).filter vac)
        ((Finset.Ico (p k) (p (k + 1))).filter vac) := by
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro j hj hk
      simp only [Finset.mem_Ico] at hj hk
      omega
    rw [hun, Finset.filter_union, Finset.card_union_of_disjoint hdis, Finset.sum_range_succ, ih]

private lemma half_delta (g : ℕ) (α : ℝ) (r : ℕ)
    (hα : 0 ≤ α) (hr : (r : ℝ) ≤ 2 * α) (hs : 2 * α < (r : ℝ) + 1)
    (he : Even g ∨ g = 1) :
    0 ≤ ((g - r : ℕ) : ℝ) - 2 * max (Nat.cast (g / 2) - α) 0 ∧
      ((g - r : ℕ) : ℝ) - 2 * max (Nat.cast (g / 2) - α) 0 ≤ 1 := by
  rcases he with he | rfl
  · obtain ⟨k, hk⟩ := he
    subst g
    have hk2 : (k + k) / 2 = k := by omega
    have htwo : (2 : ℝ) * k = ((k + k : ℕ) : ℝ) := by simp [two_mul, Nat.cast_add]
    rw [hk2]
    by_cases hka : (k : ℝ) ≤ α
    · have hgr : k + k ≤ r := by
        have hlt : ((k + k : ℕ) : ℝ) < (r : ℝ) + 1 := by linarith
        have : k + k < r + 1 := by exact_mod_cast hlt
        omega
      simp [max_eq_right (sub_nonpos.mpr hka), Nat.sub_eq_zero_of_le hgr]
    · have hgt : α < (k : ℝ) := lt_of_not_ge hka
      have hgr : r < k + k := by
        have : (r : ℝ) < ((k + k : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      have hcast : ((k + k - r : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) - r := Nat.cast_sub hgr.le
      rw [max_eq_left (sub_nonneg.mpr hgt.le), hcast]
      constructor <;> linarith
  · rw [show (1 / 2 : ℕ) = 0 by decide]
    simp only [Nat.cast_zero]
    have hmax : max ((0 : ℝ) - α) 0 = 0 := max_eq_right (sub_nonpos.mpr hα)
    rw [hmax]
    simp

private lemma primeCounting_prime (q : ℕ) (hq : q.Prime) :
    q.primeCounting = (q - 1).primeCounting + 1 := by
  have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  simp only [Nat.primeCounting, Nat.primeCounting', hsub]
  rw [Nat.count_succ Nat.Prime q]
  simp [hq]

private lemma pi_eq_of_none {j s : ℕ}
    (hnone : ∀ z, j < z → z ≤ j + s → ¬ z.Prime) :
    (j + s).primeCounting = j.primeCounting := by
  apply le_antisymm
  · simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_eq_card_filter_range Nat.Prime, Nat.count_eq_card_filter_range Nat.Prime]
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    by_cases hzl : z ≤ j
    · exact ⟨by omega, hz.2⟩
    · exact (hnone z (by omega) (by omega) hz.2).elim
  · exact Nat.monotone_primeCounting (Nat.le_add_right _ _)

theorem OMA.solution : OMA.R_oeis_a051699_R1_H1_R1_H1_R1.H2 := by
  intro n hn t ht
  classical
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let α : ℝ := t * Real.log n
  let r : ℕ := ⌊2 * t * Real.log n⌋₊
  let vac : ℕ → Prop := fun j => (j + r).primeCounting = j.primeCounting
  have hlog : 0 < Real.log n := by
    refine Real.log_pos ?_
    exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hn : 1 < n)
  have hα : 0 < α := mul_pos ht hlog
  have hrle : (r : ℝ) ≤ 2 * α := by
    simpa [r, α, mul_assoc] using Nat.floor_le (le_of_lt (mul_pos two_pos hα))
  have hrlt : 2 * α < (r : ℝ) + 1 := by
    simpa [r, α, mul_assoc] using Nat.lt_floor_add_one (2 * t * Real.log n)
  have hp0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : p 1 = 3 := Nat.nth_prime_one_eq_three
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpi : 1 ≤ n.primeCounting := by
    have hone : (2).primeCounting = 1 := by decide
    exact hone.symm ▸ Nat.monotone_primeCounting hn
  let m : ℕ := n.primeCounting - 1
  have hm : m + 1 = n.primeCounting := by unfold m; omega
  have hqle : p m ≤ n := by
    by_contra hgt
    have hltn : n + 1 ≤ p m := by omega
    have hcount : Nat.count Nat.Prime (p m) = m :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
    have : n.primeCounting ≤ m := by
      rw [Nat.primeCounting]
      exact (Nat.count_monotone Nat.Prime hltn).trans_eq hcount
    omega
  let q : ℕ := p m
  have hq : q ≤ n := hqle
  have hbetween {i z : ℕ} (hi : i < m) (hz1 : p i < z) (hz2 : z < p (i + 1)) :
      ¬ z.Prime := by
    intro hz
    have _ : i < m := hi
    have hcnt : Nat.count Nat.Prime (p (i + 1)) = i + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i + 1)
    have hjump : Nat.count Nat.Prime (z + 1) = Nat.count Nat.Prime z + 1 := by
      rw [Nat.count_succ Nat.Prime z]
      simp [hz]
    have hle : Nat.count Nat.Prime (z + 1) ≤ Nat.count Nat.Prime (p (i + 1)) :=
      Nat.count_monotone Nat.Prime (by omega)
    have hidx : Nat.count Nat.Prime z ≤ i := by omega
    have hzp : p (Nat.count Nat.Prime z) = z := Nat.nth_count hz
    have hle' : p (Nat.count Nat.Prime z) ≤ p i := by
      by_cases hlt : Nat.count Nat.Prime z < i
      · exact (hmono hlt).le
      · have : Nat.count Nat.Prime z = i := by omega
        rw [this]
    omega
  have hpi_lt {j s q' : ℕ} (hq' : q'.Prime) (h1 : j < q') (h2 : q' ≤ j + s) :
      j.primeCounting < (j + s).primeCounting := by
    have hstep := primeCounting_prime q' hq'
    have hlow : j.primeCounting ≤ (q' - 1).primeCounting :=
      Nat.monotone_primeCounting (by omega)
    have hup : q'.primeCounting ≤ (j + s).primeCounting := Nat.monotone_primeCounting h2
    omega
  have hvac {i j : ℕ} (hi : i < m) (hj1 : p i ≤ j) (hj2 : j < p (i + 1)) :
      vac j ↔ j + r < p (i + 1) := by
    constructor
    · intro hv
      by_contra hge
      have hle : p (i + 1) ≤ j + r := by omega
      exact (hpi_lt (Nat.prime_nth_prime (i + 1)) hj2 hle).ne hv.symm
    · intro hsmall
      apply pi_eq_of_none
      intro z hz1 hz2 hz
      exact hbetween hi (lt_of_le_of_lt hj1 hz1) (lt_of_le_of_lt hz2 hsmall) hz
  have hgap (i : ℕ) (hi : i ∈ Finset.range m) :
      ((Finset.Ico (p i) (p (i + 1))).filter vac).card = p (i + 1) - p i - r := by
    have hi' : i < m := Finset.mem_range.mp hi
    have heq : (Finset.Ico (p i) (p (i + 1))).filter vac =
        (Finset.Ico (p i) (p (i + 1))).filter (fun j => j + r < p (i + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hv⟩
        exact ⟨⟨hj1, hj2⟩, (hvac hi' hj1 hj2).mp hv⟩
      · rintro ⟨⟨hj1, hj2⟩, hlt⟩
        exact ⟨⟨hj1, hj2⟩, (hvac hi' hj1 hj2).mpr hlt⟩
    rw [heq, card_Ico_lt]
  have hB : ((Finset.Ico 2 q).filter vac).card =
      ∑ i ∈ Finset.range m, (p (i + 1) - p i - r) := by
    have hsum := sum_gap_cards (p := p) (vac := vac) hmono.monotone m
    rw [hp0] at hsum
    change ((Finset.Ico 2 q).filter vac).card =
      ∑ i ∈ Finset.range m, ((Finset.Ico (p i) (p (i + 1))).filter vac).card at hsum
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact hgap i hi
  have hparity (i : ℕ) (hi : i < m) : Even (p (i + 1) - p i) ∨ p (i + 1) - p i = 1 := by
    by_cases h0 : i = 0
    · subst i
      right
      simp [hp0, hp1]
    · left
      have hi0 : 0 < i := by omega
      have hodd1 : Odd (p i) :=
        Nat.Prime.odd_of_ne_two (Nat.prime_nth_prime i) (by
          have : p 0 < p i := hmono hi0
          omega)
      have hodd2 : Odd (p (i + 1)) :=
        Nat.Prime.odd_of_ne_two (Nat.prime_nth_prime (i + 1)) (by
          have : p 0 < p (i + 1) := hmono (by omega)
          omega)
      exact Nat.Odd.sub_odd hodd2 hodd1
  let δ : ℕ → ℝ := fun i =>
    ((p (i + 1) - p i - r : ℕ) : ℝ) - 2 * max (Nat.cast ((p (i + 1) - p i) / 2) - α) 0
  have hδ (i : ℕ) (hi : i < m) : 0 ≤ δ i ∧ δ i ≤ 1 := by
    simpa [δ] using half_delta (p (i + 1) - p i) α r hα.le hrle hrlt (hparity i hi)
  let V : ℝ := (((Finset.range n).filter vac).card : ℝ)
  let S : ℝ := ∑ i ∈ Finset.range m, max (Nat.cast ((p (i + 1) - p i) / 2) - α) 0
  have hnonneg : 0 ≤ V - 2 * S := by
    have hBcard : (((Finset.Ico 2 q).filter vac).card : ℝ) ≤ V := by
      have hsub : (Finset.Ico 2 q).filter vac ⊆ (Finset.range n).filter vac := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
        exact ⟨by omega, hj.2⟩
      have hle := Finset.card_le_card hsub
      simpa [V] using (Nat.cast_le (α := ℝ)).mpr hle
    have hsumδ : (((Finset.Ico 2 q).filter vac).card : ℝ) - 2 * S = ∑ i ∈ Finset.range m, δ i := by
      rw [hB, Nat.cast_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range m, δ i :=
      Finset.sum_nonneg fun i hi => (hδ i (Finset.mem_range.mp hi)).1
    linarith
  have hup : V - 2 * S ≤ (n.primeCounting : ℝ) + n - q + 2 := by
    let A := (Finset.Ico 0 2).filter vac
    let C := (Finset.Ico q n).filter vac
    let B := (Finset.Ico 2 q).filter vac
    have hsub : (Finset.range n).filter vac ⊆ A ∪ B ∪ C := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, A, B, C]
      by_cases h2 : j < 2
      · exact Or.inl (Or.inl ⟨⟨by omega, h2⟩, hj.2⟩)
      · by_cases hqj : j < q
        · exact Or.inl (Or.inr ⟨⟨by omega, hqj⟩, hj.2⟩)
        · exact Or.inr ⟨⟨by omega, hj.1⟩, hj.2⟩
    have hV : V ≤ (A.card : ℝ) + B.card + C.card := by
      have : ((Finset.range n).filter vac).card ≤ (A ∪ B ∪ C).card := Finset.card_le_card hsub
      have : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
        have h1 := Finset.card_union_le (A ∪ B) C
        have h2 := Finset.card_union_le A B
        omega
      have hle3 : ((Finset.range n).filter vac).card ≤ A.card + B.card + C.card :=
        (Finset.card_le_card hsub).trans this
      simpa [V] using (Nat.cast_le (α := ℝ)).mpr hle3
    have hA : A.card ≤ 2 := by
      have : A.card ≤ (Finset.Ico 0 2).card := Finset.card_filter_le _ _
      simpa [Nat.card_Ico] using this
    have hC : C.card ≤ n - q := by
      have : C.card ≤ (Finset.Ico q n).card := Finset.card_filter_le _ _
      simpa [Nat.card_Ico] using this
    have hδsum : ∑ i ∈ Finset.range m, δ i ≤ (m : ℝ) := by
      have : ∑ i ∈ Finset.range m, δ i ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => (hδ i (Finset.mem_range.mp hi)).2
      simpa using this
    have hsplit : V - 2 * S ≤ (A.card : ℝ) + (n - q : ℕ) + ∑ i ∈ Finset.range m, δ i := by
      have hBcast : (B.card : ℝ) - 2 * S = ∑ i ∈ Finset.range m, δ i := by
        rw [show B = (Finset.Ico 2 q).filter vac from rfl, hB, Nat.cast_sum,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hAc : (A.card : ℝ) + B.card + C.card - 2 * S =
          (A.card : ℝ) + (C.card : ℝ) + ((B.card : ℝ) - 2 * S) := by ring
      have hCc : (C.card : ℝ) ≤ (n - q : ℕ) := by exact_mod_cast hC
      linarith
    have hmcast : (m : ℝ) = (n.primeCounting : ℝ) - 1 := by
      have : (m : ℝ) + 1 = n.primeCounting := by exact_mod_cast hm
      linarith
    have hnq : Nat.cast (n - q) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hq
    calc
      V - 2 * S ≤ (A.card : ℝ) + Nat.cast (n - q) + ∑ i ∈ Finset.range m, δ i := hsplit
      _ ≤ (2 : ℝ) + Nat.cast (n - q) + ∑ i ∈ Finset.range m, δ i := by
        linarith [show (A.card : ℝ) ≤ 2 by exact_mod_cast hA]
      _ ≤ (2 : ℝ) + Nat.cast (n - q) + (m : ℝ) := by
        linarith [hδsum]
      _ = (2 : ℝ) + ((n : ℝ) - (q : ℝ)) + ((n.primeCounting : ℝ) - 1) := by
        rw [hnq, hmcast]
      _ = (n.primeCounting : ℝ) + (n : ℝ) - (q : ℝ) + 1 := by
        ring
      _ ≤ (n.primeCounting : ℝ) + n - q + 2 := by
        linarith
  -- Match the stated half-gap sum. The absolute value is the nonnegative difference.
  have hsumS : (∑ i ∈ Finset.range m,
      max (Nat.cast ((p (i + 1) - p i) / 2) - t * Real.log n) 0) = S := rfl
  rw [show n.primeCounting - 1 = m from rfl, hsumS, abs_of_nonneg hnonneg]
  exact hup
