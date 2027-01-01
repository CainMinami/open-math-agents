import OMAReductions.R_Erdos461_erdos_461_R3

/-! When n < t, every even number in the interval is twice a number below t.
For t ≥ 3 all these numbers survive intact. An odd input contributes a distinct
odd value even if it loses some prime factors. The factor 1/2 is sharp at t = 2. -/

open Erdos461 Finset

private lemma smooth_double {t k : ℕ} (ht : 3 ≤ t) (hk : 0 < k) (hlt : k < t) :
    smoothComponent t (2*k) = 2*k := by
  have hn : 2*k ≠ 0 := by omega
  unfold smoothComponent
  rw [List.filter_eq_self.mpr, Nat.prod_primeFactorsList hn]
  intro p hp
  obtain ⟨prime,dvd⟩ := (Nat.mem_primeFactorsList hn).mp hp
  apply decide_eq_true
  rcases prime.dvd_mul.mp dvd with h|h
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 2) h) ht
  · exact lt_of_le_of_lt (Nat.le_of_dvd hk h) hlt

private lemma smooth_dvd {t m : ℕ} (hm : 0 < m) : smoothComponent t m ∣ m := by
  unfold smoothComponent
  exact (List.filter_sublist (l := m.primeFactorsList)
    (p := fun p => decide (p < t))).prod_dvd_prod.trans
      (dvd_of_eq (Nat.prod_primeFactorsList hm.ne'))

private lemma small_shift (n t : ℕ) (ht : 1 ≤ t) (hn : n < t) : t ≤ 2 * f n t := by
  unfold f
  let S := (Icc (n+1) (n+t)).image (smoothComponent t)
  change t ≤ 2 * S.card
  by_cases h : t < 3
  · have hs : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_Icc.mpr
      (show n+1 ≤ n+1 ∧ n+1 ≤ n+t by omega))⟩
    have := card_pos.mpr hs
    omega
  let D (i : ℕ) := 2 * (n/2 + i + 1)
  let A := (range (t/2)).image D
  have sub : A ⊆ S := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have := mem_range.mp hi
    refine mem_image.mpr ⟨D i,mem_Icc.mpr ?_,?_⟩
    · unfold D
      omega
    · exact smooth_double (by omega) (by omega) (by omega)
  have size : A.card = t/2 := by
    unfold A
    rw [card_image_of_injective _ (show Function.Injective D by
      intro i j e
      unfold D at e
      omega),card_range]
  let m := 2 * ((n+1)/2) + 1
  have mem : smoothComponent t m ∈ S :=
    mem_image_of_mem _ (mem_Icc.mpr (by unfold m; omega))
  have fresh : smoothComponent t m ∉ A := by
    intro he
    obtain ⟨i,_,e⟩ := mem_image.mp he
    have hd := smooth_dvd (t := t) (m := m) (by unfold m; omega)
    rw [← e] at hd
    have : 2 ∣ m := dvd_trans (dvd_mul_right 2 _) hd
    unfold m at this
    omega
  have le := card_le_card (insert_subset mem sub)
  rw [card_insert_of_notMem fresh,size] at le
  omega

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R3.H1 := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro n t ht hn
  have b : (t : ℝ) ≤ 2 * (f n t : ℝ) := by exact_mod_cast small_shift n t ht hn
  linarith

