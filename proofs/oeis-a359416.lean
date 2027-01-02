import OMAStatements.S_oeis_a359416
import Mathlib

section
open OMA.S_oeis_a359416 Finset

theorem OMA.base_le {n : ℕ} (hn : n ≠ 0) : base n ≤ n := Nat.pow_log_le_self 2 hn

theorem OMA.lt_two_base (n : ℕ) : n < 2 * base n :=
  (Nat.lt_pow_succ_log_self one_lt_two n).trans_eq (pow_succ' ..)

theorem OMA.base_eq_of {n d : ℕ} (h1 : 2 ^ d ≤ n) (h2 : n < 2 * 2 ^ d) : base n = 2 ^ d :=
  congrArg (2 ^ ·) (Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [pow_succ']))

theorem OMA.base_two_mul {n : ℕ} (hn : n ≠ 0) : base (2 * n) = 2 * base n := by
  rw [base, mul_comm, Nat.log_mul_base one_lt_two hn, pow_succ', base]

theorem OMA.base_one_or_even (n : ℕ) : base n = 1 ∨ base n % 2 = 0 := by
  unfold base; cases Nat.log 2 n <;> simp [pow_succ]

theorem OMA.mirror_mirror : Function.Involutive mirror := fun n => by
  by_cases h : n = 0 ∨ n = base n
  · simp [mirror, h]
  have := base_le (n := n) (by omega)
  have := lt_two_base n
  have hm : mirror n = 3 * base n - n := if_neg h
  have hb : base (mirror n) = base n :=
    base_eq_of (show base n ≤ _ by omega) (show _ < 2 * base n by omega)
  rw [mirror, if_neg (by omega), hb]; omega

theorem OMA.mirror_two_mul (n : ℕ) : mirror (2 * n) = 2 * mirror n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  unfold mirror; rw [base_two_mul hn]; split_ifs <;> omega

theorem OMA.parent_facts {t k : ℕ} (h0 : t ≠ 0) (h : t ≠ base t) (hk : t - base t = k) :
    mirror k < t ∧ mirror k ≠ 0 ∧ (t % 2 = 1 → mirror k % 2 = 1) := by
  have := base_le h0
  have := lt_two_base t
  have := base_one_or_even t
  have := base_le (n := k) (by omega)
  have := lt_two_base k
  have := base_one_or_even k
  unfold mirror; split_ifs <;> omega

theorem OMA.value_zero : value 0 = 0 := by simp [value]

theorem OMA.value_of_eq {t : ℕ} (h : t = base t) : value t = t := by
  have := lt_two_base t
  rw [value]; split_ifs <;> omega

theorem OMA.value_spec (t : ℕ) (h0 : t ≠ 0) : 0 < value t ∧ (t ≠ base t →
    IsLeast {m | usable (image value (range t)) (value (mirror (t - base t))) m} (value t)) := by
  by_cases h : t = base t
  · rw [value_of_eq h]; exact ⟨by omega, (absurd h ·)⟩
  have hp := parent_facts h0 h rfl
  have hx := (value_spec _ hp.2.1).1
  have hu : ∃ m, usable (image value (range t)) (value (mirror (t - base t))) m := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((image value (range t)).sup id + 3)
    refine ⟨_, fun hm => ?_, p, hp2, by omega, rfl⟩
    have := (Nat.le_mul_of_pos_left p hx).trans (le_sup (f := id) hm)
    omega
  rw [value, dif_neg h0, dif_neg h, dif_pos hp.1,
    show image (fun i : Fin t => value i) univ = image value (range t) by ext; simp [Fin.exists_iff],
    next, dif_pos hu]
  classical
  obtain ⟨_, p, hq, _, he⟩ := Nat.find_spec hu
  exact ⟨(Nat.mul_pos hx hq.pos).trans_eq he.symm, fun _ => Nat.isLeast_find hu⟩

theorem OMA.value_injective : Function.Injective value :=
  Function.Injective.of_lt_imp_ne fun i t hi heq => by
  by_cases h : t = base t
  · rw [value_of_eq h] at heq
    by_cases hib : i = base i
    · rw [value_of_eq hib] at heq; omega
    have hi0 : i ≠ 0 := by rintro rfl; rw [value_zero] at heq; omega
    obtain ⟨_, p, hp, hp2, he⟩ := ((value_spec i hi0).2 hib).1
    exact hp2 ((Nat.le_of_dvd two_pos
      (hp.dvd_of_dvd_pow (Dvd.intro_left _ (he.symm.trans (heq.trans h))))).antisymm hp.two_le)
  exact ((value_spec t (by omega)).2 h).1.1 (mem_image.2 ⟨i, mem_range.2 hi, heq⟩)

theorem OMA.value_surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ value (mirror n) = m := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with ⟨k, rfl⟩ | ⟨p, hp, ⟨x, rfl⟩, hodd⟩
  · exact ⟨2 ^ k, hm, by simp [mirror, base, Nat.log_pow, value_of_eq]⟩
  by_contra hno
  have hx := Nat.pos_of_mul_pos_left hm
  have := lt_mul_of_one_lt_left hx hp.one_lt
  obtain ⟨j, hj, hs⟩ := value_surj x hx
  obtain ⟨N, hN⟩ := ((Set.finite_Iic (p * x)).preimage value_injective.injOn).bddAbove
  have := Nat.lt_two_pow_self (n := j + N)
  have hb : base (2 ^ (j + N) + j) = 2 ^ (j + N) := base_eq_of (by omega) (by omega)
  suffices value (2 ^ (j + N) + j) ≤ p * x by have := hN this; omega
  refine ((value_spec _ (by omega)).2 (by omega)).2 ⟨fun h => ?_, p, hp, ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_image.1 h
    refine hno ⟨mirror i, Nat.pos_of_ne_zero fun e => ?_, by rwa [mirror_mirror]⟩
    rw [← mirror_mirror i, e] at hi
    exact absurd hi (value_zero.trans_ne hm.ne)
  · rintro rfl; exact absurd hodd (by decide)
  · rw [hb, Nat.add_sub_cancel_left, hs, mul_comm]

theorem OMA.prime_value {t : ℕ} (hp : (value t).Prime) :
    t = 2 ∨ t = base t + 1 ∧ mirror t + 1 = 2 * base t ∧ 2 < mirror t := by
  by_cases h : t = base t
  · rw [value_of_eq h, h] at hp
    exact .inl (h.trans (by simp [base, hp.eq_one_of_pow]))
  have h0 : t ≠ 0 := by rintro rfl; exact Nat.not_prime_zero (value_zero ▸ hp)
  obtain ⟨_, q, hq, _, he⟩ := ((value_spec t h0).2 h).1
  rw [he, Nat.prime_mul_iff] at hp
  have hx := (hp.resolve_left fun h => hq.ne_one h.2).2
  have h1 : t - base t = 1 := (mirror_mirror _).symm.trans
    (congrArg mirror (value_injective (hx.trans (value_of_eq (t := 1) rfl).symm)))
  have := lt_two_base t
  rw [mirror, if_neg (by omega)]; omega

theorem OMA.value_odd (t : ℕ) (ht : t % 2 = 1) : value t % 2 = 1 := by
  by_cases h : t = base t
  · rwa [value_of_eq h]
  have h0 : t ≠ 0 := by omega
  have hp := parent_facts h0 h rfl
  have hx := value_odd _ (hp.2.2 ht)
  obtain ⟨_, p, hq, hq2, he⟩ := ((value_spec t h0).2 h).1
  rw [he, Nat.mul_mod, hx, hq.eq_two_or_odd.resolve_left hq2]

theorem OMA.value_two_mul (t : ℕ) : value (2 * t) = 2 * value t := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [value_zero]
  have hb := base_two_mul h0
  by_cases h : t = base t
  · rw [value_of_eq h, value_of_eq (by omega)]
  have hp := parent_facts h0 h rfl
  have hu := (value_spec t h0).2 h
  have hud := (value_spec (2 * t) (by omega)).2 (by omega)
  rw [show 2 * t - base (2 * t) = 2 * (t - base t) by omega, mirror_two_mul,
    value_two_mul (mirror _)] at hud
  obtain ⟨hnot, p, hp, hp2, he⟩ := hu.1
  obtain ⟨hn, q, hq, hq2, hf⟩ := hud.1
  refine le_antisymm (hud.2 ⟨fun hm => ?_, p, hp, hp2, by rw [he, mul_assoc]⟩) ?_
  · obtain ⟨i, hi, hv⟩ := mem_image.1 hm
    have := mem_range.1 hi
    obtain ⟨k, rfl⟩ : 2 ∣ i := by have := value_odd i; omega
    rw [value_two_mul k] at hv
    exact hnot (mem_image.2 ⟨k, mem_range.2 (by omega), by omega⟩)
  rw [hf, mul_assoc]
  refine Nat.mul_le_mul_left 2 (hu.2 ⟨fun hm => ?_, q, hq, hq2, rfl⟩)
  obtain ⟨i, hi, hv⟩ := mem_image.1 hm
  have := mem_range.1 hi
  exact hn (mem_image.2 ⟨2 * i, mem_range.2 (by omega), by rw [value_two_mul i, hv, hf, mul_assoc]⟩)
termination_by t

theorem OMA.solution : type_of% @OMA.S_oeis_a359416.main := by
  have inj : Function.Injective sequence :=
    value_injective.comp mirror_mirror.injective
  refine ⟨⟨inj, value_surj⟩, fun i j hij hi hj => lt_of_le_of_ne ?_ (inj.ne hij.ne),
    fun n => (congrArg value (mirror_two_mul n)).trans (value_two_mul _)⟩
  rcases prime_value hi with h | ⟨h, ei, l⟩
  · show value (mirror i) ≤ _
    rw [h, value_of_eq (t := 2) rfl]; exact hj.two_le
  rw [mirror_mirror] at ei l
  rcases prime_value hj with g | ⟨g, ej, -⟩
  · have : j = 2 := by rw [← mirror_mirror j, g]; rfl
    omega
  rw [mirror_mirror] at ej
  refine ((value_spec (mirror i) (by omega)).2 (by omega)).2 ?_
  obtain ⟨hn, hr⟩ := ((value_spec (mirror j) (by omega)).2 (by omega)).1
  rw [show mirror j - base (mirror j) = mirror i - base (mirror i) by omega] at hr
  exact ⟨fun hm => hn (image_subset_image (range_mono (by omega)) hm), hr⟩

end
