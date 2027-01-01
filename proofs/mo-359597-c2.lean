import OMAStatements.S_mo_359597_c2

open scoped Classical
open Finset Nat OMA.S_mo_359597_c2

private lemma box_card (k m i : ℕ) :
    (univ : Finset (Fin i → ↥((primorial k ^ m).divisors))).card =
      (m + 1) ^ ((primesLE k).card * i) := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_mul]
  congr 1
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.card_divisors (pow_ne_zero m (primorial_ne_zero k)), primeFactors_pow _ hm,
    primeFactors_primorial, ← Finset.prod_const]
  refine prod_congr rfl fun p hp => ?_
  have h := mem_primesLE.mp hp
  simp [factorization_pow, factorization_eq_one_of_squarefree (squarefree_primorial k)
    h.2 (h.2.dvd_primorial_iff.mpr h.1)]

private lemma in_box {k n a : ℕ} (ha : a < n) (hs : a ∈ smoothNumbers (k + 1)) :
    a ∈ (primorial k ^ Nat.log 2 n).divisors := by
  have hz := ne_zero_of_mem_smoothNumbers hs
  have hd := pow_ne_zero (Nat.log 2 n) (primorial_ne_zero k)
  refine mem_divisors.mpr ⟨(factorization_le_iff_dvd hz hd).mp ?_, hd⟩
  intro p
  by_cases hp : p.Prime
  · by_cases h : p ∣ a
    · have hp' : p ∣ primorial k :=
        hp.dvd_primorial_iff.mpr (Nat.le_of_lt_succ (mem_smoothNumbers'.mp hs p hp h))
      have hpow : p ^ a.factorization p ∣ a :=
        (hp.pow_dvd_iff_le_factorization hz).mpr le_rfl
      have hl : a.factorization p ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by decide)
          ((Nat.pow_le_pow_left hp.two_le _).trans
            ((Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hpow).trans ha.le))
      simpa [factorization_pow, factorization_eq_one_of_squarefree
        (squarefree_primorial k) hp hp'] using hl
    · simp [factorization_eq_zero_of_not_dvd h]
  · simp [factorization_eq_zero_of_not_prime _ hp]

private def value {i : ℕ} (b : ℕ) (a : Fin i → ℕ) := ∑ j, b ^ j.val * a j

private lemma split_value {i b : ℕ} (a : Fin (i + 1) → ℕ) :
    value b a = a 0 + b * value b (fun j : Fin i => a j.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ', mul_assoc]

private lemma value_lt {i b : ℕ} (a : Fin i → ℕ) (ha : ∀ j, a j < b) :
    value b a < b ^ i := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    rw [split_value, pow_succ']
    have ht := ih (fun j => a j.succ) (fun j => ha j.succ)
    have h := Nat.mul_le_mul_left b ht
    rw [Nat.mul_succ] at h
    have := ha 0
    omega

private lemma value_inj {i b : ℕ} (hb : 0 < b) (a c : Fin i → ℕ)
    (ha : ∀ j, a j < b) (hc : ∀ j, c j < b) (he : value b a = value b c) :
    a = c := by
  induction i with
  | zero => exact Subsingleton.elim _ _
  | succ i ih =>
    rw [split_value, split_value (b := b) c] at he
    have h := congrArg (· % b) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0),
      Nat.mod_eq_of_lt (hc 0)] at h
    rw [h] at he
    have ht := ih (fun j => a j.succ) (fun j => c j.succ)
      (fun j => ha j.succ) (fun j => hc j.succ)
      (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he))
    funext j
    exact Fin.cases h (fun t => congrFun ht t) j

private lemma smooth_pow {k a : ℕ} (ha : a ∈ smoothNumbers (k + 1)) (j : ℕ) :
    a ^ j ∈ smoothNumbers (k + 1) := by
  induction j with
  | zero => simp [mem_smoothNumbers]
  | succ j ih => rw [pow_succ]; exact mul_mem_smoothNumbers ih ha

private lemma lower_box {k n i m : ℕ} (hi : 1 ≤ i) (hp : 1 < primorial k)
    (hn : (primorial k ^ (m + 1)) ^ i ≤ n) :
    (m + 1) ^ ((primesLE k).card * i) ≤ (sumsetBelow k n i).card := by
  let b := primorial k ^ (m + 1)
  let D := ↥((primorial k ^ m).divisors)
  have hb : 0 < b := pow_pos (primorial_pos k) _
  have hd (d : D) : d.val < b :=
    lt_of_le_of_lt (divisor_le d.property) (Nat.pow_lt_pow_right hp (by omega))
  have hs : primorial k ∈ smoothNumbers (k + 1) := by
    apply mem_smoothNumbers_iff_primeFactors_subset.mpr
    rw [primeFactors_primorial]
    exact ⟨primorial_ne_zero k, Finset.Subset.refl _⟩
  rw [← box_card]
  apply Finset.card_le_card_of_injOn (fun a : Fin i → D => value b (fun j => (a j).val))
  · intro a _
    let f : Fin i → ℕ := fun j => b ^ j.val * (a j).val
    have ht : ∑ j, f j < n :=
      lt_of_lt_of_le (value_lt (b := b) (fun j => (a j).val) (fun j => hd (a j))) hn
    have hle (j : Fin i) : f j ≤ ∑ x, f x :=
      Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ j)
    let z : Fin i := ⟨0, hi⟩
    have hz : 0 < f z := Nat.mul_pos (pow_pos hb _) (pos_of_mem_divisors (a z).property)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hz.trans_le (hle z), ht.le⟩, f, ?_, rfl⟩
    intro j
    exact ⟨lt_of_le_of_lt (hle j) ht, mul_mem_smoothNumbers (smooth_pow (smooth_pow hs _) _)
      (mem_smoothNumbers_of_dvd (smooth_pow hs m) (mem_divisors.mp (a j).property).1)⟩
  · intro a _ c _ he
    have h := value_inj hb (fun j => (a j).val) (fun j => (c j).val)
      (fun j => hd (a j)) (fun j => hd (c j)) he
    exact funext fun j => Subtype.ext (congrFun h j)

private lemma feasible {k n i t : ℕ} (ht : t ∈ sumsetBelow k n i) :
    2 ≤ n ∧ 1 ≤ i ∧ i ≤ t ∧ t ≤ n := by
  obtain ⟨ht', a, ha, rfl⟩ := mem_filter.mp ht
  have h := mem_Icc.mp ht'
  have hi : 1 ≤ i := by
    by_contra! h0
    have : i = 0 := by omega
    subst i
    simp at h
  have hp (j : Fin i) : 1 ≤ a j :=
    Nat.pos_of_ne_zero (ne_zero_of_mem_smoothNumbers (ha j).2)
  have hn := lt_of_le_of_lt (hp ⟨0, hi⟩) (ha ⟨0, hi⟩).1
  refine ⟨hn, hi, ?_, h.2⟩
  simpa using Finset.sum_le_sum (s := univ) (fun j _ => hp j)

theorem OMA.solution : type_of% @OMA.S_mo_359597_c2.main := by
  intro k n i
  split
  · next h =>
      obtain ⟨hn, hi, hin⟩ := h
      refine ⟨?_, le_min ?_ ?_⟩
      · generalize hq : Nat.log (primorial k) n / i = q
        cases q with
        | zero =>
          have hmem : i ∈ sumsetBelow k n i := by
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hin⟩, fun _ => 1, ?_, by simp⟩
            intro j
            exact ⟨hn, by simp [mem_smoothNumbers]⟩
          exact le_trans (Nat.pow_le_pow_left (Nat.zero_le 1) _)
            (by rw [one_pow]; exact Finset.card_pos.mpr ⟨i, hmem⟩)
        | succ m =>
          have hp : 1 < primorial k := by
            by_contra! h
            simp [Nat.log_of_left_le_one h] at hq
          apply lower_box hi hp
          rw [← pow_mul, ← hq]
          exact Nat.pow_le_of_le_log (by omega) (Nat.div_mul_le_self _ _)
      · have hsub : sumsetBelow k n i ⊆ Icc i n := by
          intro t ht
          exact mem_Icc.mpr (feasible ht).2.2
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      · rw [← box_card]
        apply Finset.card_le_card_of_surjOn
          (fun a : Fin i → ↥((primorial k ^ Nat.log 2 n).divisors) => ∑ j, (a j).val)
        intro t ht
        obtain ⟨_, a, ha, he⟩ := mem_filter.mp ht
        exact ⟨fun j => ⟨a j, in_box (ha j).1 (ha j).2⟩, mem_univ _, he⟩
  · next h =>
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨hn, hi, hit, htn⟩ := feasible ht
      exact h ⟨hn, hi, hit.trans htn⟩
