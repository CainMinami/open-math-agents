import OMAStatements.S_oeis_a105412_c2
import Mathlib

namespace W105412
open OMA.S_oeis_a105412_c2

lemma P_prime (k : ℕ) : (P k).Prime := Nat.prime_nth_prime k

lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma exP {y : ℕ} (hy : y.Prime) : ∃ c, P c = y := ⟨Nat.count Nat.Prime y, Nat.nth_count hy⟩

lemma nxt {j x y : ℕ} (hx : P j = x) (hy : y.Prime) (hxy : x < y)
    (hno : ∀ z, x < z → z < y → ¬ z.Prime) : P (j + 1) = y := by
  obtain ⟨c, rfl⟩ := exP hy
  subst hx
  have h1 : j < c := P_mono.lt_iff_lt.1 hxy
  by_contra hne
  have h2 : j + 1 ≠ c := fun e => hne (by rw [e])
  exact hno (P (j + 1)) (P_mono (by omega)) (P_mono (by omega)) (P_prime _)

lemma val {c y : ℕ} (hy : y.Prime) (hc : Nat.count Nat.Prime y = c) : P c = y := by
  rw [← hc]; exact Nat.nth_count hy

lemma two : Hits 2 = {1} := by
  ext k
  simp only [Hits, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hk := P_prime k
    have h3 : P (k + 1) = P k + 2 := by
      refine nxt rfl h1 (by omega) fun z hz1 hz2 hz => ?_
      have e : z = P k + 1 := by omega
      subst e
      rcases hk.eq_two_or_odd' with h | h
      · rw [h] at h1; norm_num at h1
      · rcases hz.eq_two_or_odd' with h' | h'
        · have := hk.two_le; omega
        · obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; omega
    have h4 : P (k + 1) < P (k + 2) := P_mono (by omega)
    obtain ⟨c, hc⟩ := exP h2
    have h5 : c < k + 2 := P_mono.lt_iff_lt.1 (by omega)
    have h6 : k < c := P_mono.lt_iff_lt.1 (by omega)
    have h7 : c = k + 1 := by omega
    subst h7
    have h8 : P (k + 2) = P k + 4 := by omega
    have hq := P_prime (k + 2)
    rw [h8] at hq
    have h9 : P k = 3 := by
      have : P k % 3 = 0 ∨ (P k + 2) % 3 = 0 ∨ (P k + 4) % 3 = 0 := by omega
      rcases this with h | h | h
      · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).1 (Nat.dvd_of_mod_eq_zero h)).symm
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).1 (Nat.dvd_of_mod_eq_zero h)
        have := hk.two_le; omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero h)
        omega
    have h10 : P 1 = 3 := val (by norm_num) (by decide)
    exact P_mono.injective (h9.trans h10.symm)
  · rintro rfl
    have h10 : P 1 = 3 := val (by norm_num) (by decide)
    have h11 : P 3 = 7 := val (by norm_num) (by decide)
    rw [h10, show 1 + 2 = 3 from rfl, h11]
    norm_num

/-- consecutive primes with prescribed offsets, from the tuples conjecture -/
lemma tuples (H : PrimeTuples) (m : ℕ) (h : ℕ → ℕ) (hm : ∀ i < m, h i < h (i + 1))
    (adm : ∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ i ≤ m, ¬ q ∣ r + h i) :
    {n : ℕ | (∀ i ≤ m, (n + h i).Prime) ∧
      ∀ x, x ≤ h m → (∀ i ≤ m, h i ≠ x) → ¬ (n + x).Prime}.Infinite := by
  classical
  have hle : ∀ d i, i + d = m → h i ≤ h m := by
    intro d
    induction d with
    | zero => intro i hi; rw [← hi]; simp
    | succ d ih => intro i hi; exact (hm i (by omega)).le.trans (ih (i + 1) (by omega))
  have hle' : ∀ i ≤ m, h i ≤ h m := fun i hi => hle (m - i) i (by omega)
  set D := h m + 1 with hD
  set G := (Finset.range D).filter (fun x => ∀ i ≤ m, h i ≠ x) with hG
  let qf : ℕ → ℕ := fun x => Nat.nth Nat.Prime (D + x)
  have qp : ∀ x, (qf x).Prime := fun x => Nat.prime_nth_prime _
  have qbig : ∀ x, D + x < qf x := fun x => by
    have := Nat.add_two_le_nth_prime (D + x)
    show D + x < Nat.nth Nat.Prime (D + x)
    omega
  have qinj : ∀ x y, qf x = qf y → x = y := fun x y e => by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e
    omega
  obtain ⟨b0, hb0⟩ := Nat.chineseRemainderOfFinset (fun x => qf x - x) qf G
    (fun x _ => (qp x).ne_zero)
    (fun x _ y _ hxy => (Nat.coprime_primes (qp x) (qp y)).2 fun e => hxy (qinj x y e))
  have hb : ∀ x ∈ G, qf x ∣ b0 + x := by
    intro x hx
    have h1 := (hb0 x hx).add_right x
    have h2 : qf x - x + x = qf x := Nat.sub_add_cancel (by have := qbig x; omega)
    rw [h2] at h1
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (by simp [Nat.ModEq]))
  set a := ∏ x ∈ G, qf x with ha
  have apos : 0 < a := Finset.prod_pos fun x _ => (qp x).pos
  have hda : ∀ x ∈ G, qf x ∣ a := fun x hx => Finset.dvd_prod_of_mem qf hx
  have inf := H a apos ((Finset.range (m + 1)).image fun i => b0 + h i) (by
    intro q hq
    by_cases hqa : q ∣ a
    · obtain ⟨x, hx, hqx⟩ := (hq.prime.dvd_finsetProd_iff _).1 hqa
      have e : q = qf x := (Nat.prime_dvd_prime_iff_eq hq (qp x)).1 hqx
      refine ⟨0, fun b hb' hd => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb'
      have hi' : i ≤ m := by have := Finset.mem_range.1 hi; omega
      have h1 := hb x hx
      rw [← e] at h1
      rw [mul_zero, zero_add] at hd
      have hx2 := Finset.mem_filter.1 hx
      have hxD := Finset.mem_range.1 hx2.1
      have h3 := hle' i hi'
      have h4 := qbig x
      have h5 : (q : ℤ) ∣ (h i : ℤ) - x := by
        have := dvd_sub (Int.natCast_dvd_natCast.2 hd) (Int.natCast_dvd_natCast.2 h1)
        push_cast at this
        rwa [add_sub_add_left_eq_sub] at this
      have h6 : (h i : ℤ) - x = 0 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; omega)
      exact hx2.2 i hi' (by omega)
    · obtain ⟨r, hr⟩ := adm q hq
      haveI := Fact.mk hq
      have ha0 : (a : ZMod q) ≠ 0 := fun e => hqa ((ZMod.natCast_eq_zero_iff a q).1 e)
      refine ⟨(((r : ZMod q) - b0) / a).val, fun b hb' hd => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb'
      have hi' : i ≤ m := by have := Finset.mem_range.1 hi; omega
      refine hr i hi' ((ZMod.natCast_eq_zero_iff _ q).1 ?_)
      have h1 := (ZMod.natCast_eq_zero_iff _ q).2 hd
      push_cast at h1 ⊢
      rw [ZMod.natCast_val, ZMod.cast_id, mul_div_cancel₀ _ ha0] at h1
      linear_combination h1)
  have inf2 := (inf.sdiff (Set.finite_le_nat a)).image (f := fun t => a * t + b0)
    (fun s _ t _ e => by
      have : a * s = a * t := Nat.add_right_cancel e
      exact Nat.eq_of_mul_eq_mul_left apos this)
  refine inf2.mono ?_
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  simp only [Set.mem_ofPred_eq, not_le] at ht1 ht2
  refine ⟨fun i hi => ?_, fun x hx hxi hp => ?_⟩
  · have := ht1 (b0 + h i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
    rwa [← add_assoc] at this
  · have hxG : x ∈ G := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hxi⟩
    have h1 : qf x ∣ a * t + b0 + x := by
      rw [add_assoc]; exact dvd_add ((hda x hxG).mul_right t) (hb x hxG)
    have h2 : qf x = a * t + b0 + x := (Nat.prime_dvd_prime_iff_eq (qp x) hp).1 h1
    have h3 : qf x ≤ a := Nat.le_of_dvd apos (hda x hxG)
    have h4 : t ≤ a * t := Nat.le_mul_of_pos_left t apos
    omega

def off (L m i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 2 else if i = m then L * m + 2 else if i = m - 1 then L * m else L * i

lemma off_lt (L m : ℕ) (hL : 2 ≤ L) (hm : 3 ≤ m) (i : ℕ) (hi : i < m) : off L m i < off L m (i + 1) := by
  have e1 : ∀ x y, x < y → L * x + 2 ≤ L * y := fun x y h => by
    have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, mul_add] at this; omega
  have v0 : off L m 0 = 0 := rfl
  have v1 : off L m 1 = 2 := rfl
  have vm : off L m m = L * m + 2 := by
    unfold off; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have vm1 : ∀ j, j + 1 = m → off L m j = L * m := fun j hj => by
    unfold off; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have vj : ∀ j, 2 ≤ j → j + 1 < m → off L m j = L * j := fun j h1 h2 => by
    unfold off; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have up : ∀ j, 2 ≤ j → j < m → L * j ≤ off L m j := fun j h1 h2 => by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [vj j h1 h]
    · rw [vm1 j (by omega)]; exact Nat.mul_le_mul_left L h2.le
  rcases Nat.lt_or_ge i 2 with h | h
  · rcases Nat.lt_or_ge i 1 with h' | h'
    · rw [show i = 0 by omega, v0, show 0 + 1 = 1 from rfl, v1]; omega
    · rw [show i = 1 by omega, v1]
      have := up 2 le_rfl (by omega)
      show 2 < off L m 2
      omega
  · rcases Nat.lt_or_ge (i + 1) m with h' | h'
    · rw [vj i h h']
      have := up (i + 1) (by omega) h'
      have := e1 i (i + 1) (by omega)
      omega
    · rw [vm1 i (by omega), show i + 1 = m by omega, vm]; omega

lemma off_form (L m i : ℕ) : ∃ k, off L m i = L * k ∨ off L m i = L * k + 2 := by
  unfold off
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨m, Or.inr rfl⟩
  · exact ⟨m, Or.inl rfl⟩
  · exact ⟨i, Or.inl rfl⟩

lemma off_adm (m q : ℕ) (hq : q.Prime) :
    ∃ r : ℕ, ∀ i ≤ m, ¬ q ∣ r + off (m + 2).factorial m i := by
  by_cases h : q ∣ (m + 2).factorial
  · refine ⟨q - 1, fun i _ hd => ?_⟩
    have hq1 := hq.one_lt
    obtain ⟨k, hk | hk⟩ := off_form (m + 2).factorial m i <;> rw [hk] at hd
    · have := (Nat.dvd_add_left (h.mul_right k)).1 hd
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [show q - 1 + ((m + 2).factorial * k + 2) = 1 + (q + (m + 2).factorial * k) by omega] at hd
      have := (Nat.dvd_add_left ((dvd_refl q).add (h.mul_right k))).1 hd
      have := Nat.le_of_dvd (by omega) this
      omega
  · have hlt : m + 2 < q := by
      by_contra hc
      exact h ((hq.dvd_factorial).2 (by omega))
    haveI := Fact.mk hq
    obtain ⟨r, hr⟩ : ∃ r : ZMod q, r ∉ (Finset.range (m + 1)).image
        (fun i => -((off (m + 2).factorial m i : ℕ) : ZMod q)) := by
      by_contra hc
      have hc' : ∀ r : ZMod q, r ∈ (Finset.range (m + 1)).image
        (fun i => -((off (m + 2).factorial m i : ℕ) : ZMod q)) := by
        intro r; by_contra h'; exact hc ⟨r, h'⟩
      have h1 := Finset.card_le_card (fun r _ => hc' r : (Finset.univ : Finset (ZMod q)) ⊆ _)
      have h2 := h1.trans Finset.card_image_le
      rw [Finset.card_univ, ZMod.card, Finset.card_range] at h2
      omega
    refine ⟨r.val, fun i hi hd => hr (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩)⟩
    have h1 := (ZMod.natCast_eq_zero_iff _ q).2 hd
    push_cast at h1
    rw [ZMod.natCast_val, ZMod.cast_id] at h1
    exact (eq_neg_of_add_eq_zero_left h1).symm

lemma cond (H : PrimeTuples) (m : ℕ) (hm : 3 ≤ m) : (Hits m).Infinite := by
  set L := (m + 2).factorial with hL
  have hL2 : 2 ≤ L := le_trans (by omega) (Nat.self_le_factorial (m + 2))
  have hlt := off_lt L m hL2 hm
  have inf := tuples H m (off L m) hlt (fun q hq => off_adm m q hq)
  have h0 : off L m 0 = 0 := rfl
  have h1 : off L m 1 = 2 := rfl
  have hmm : off L m m = L * m + 2 := by
    unfold off; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hm1 : off L m (m - 1) = L * m := by
    unfold off; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have mono : ∀ i j, i < j → j ≤ m → off L m i < off L m j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact (ih h (by omega)).trans (hlt j (by omega))
      · subst h; exact hlt i (by omega)
  refine Set.Infinite.of_image P (inf.mono ?_)
  rintro n ⟨hn1, hn2⟩
  have hp0 := hn1 0 (by omega)
  rw [h0, add_zero] at hp0
  obtain ⟨k, hk⟩ := exP hp0
  have step : ∀ i, i ≤ m → P (k + i) = n + off L m i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact hk
    | succ i ih =>
      intro hi
      refine nxt (ih (by omega)) (hn1 _ hi) (by have := hlt i (by omega); omega) fun z hz1 hz2 => ?_
      obtain ⟨x, rfl⟩ : ∃ x, z = n + x := ⟨z - n, by omega⟩
      have htop : off L m (i + 1) ≤ off L m m := by
        rcases Nat.lt_or_ge (i + 1) m with h | h
        · exact (mono _ _ h le_rfl).le
        · rw [show i + 1 = m by omega]
      refine hn2 x (by omega) fun j hj e => ?_
      rcases Nat.lt_or_ge i j with h | h
      · rcases Nat.lt_or_ge (i + 1) j with h' | h'
        · have := mono _ _ h' hj; omega
        · rw [show j = i + 1 by omega] at e; omega
      · rcases Nat.lt_or_ge j i with h' | h'
        · have := mono _ _ h' (by omega); omega
        · rw [show j = i by omega] at e; omega
  refine ⟨k, ⟨?_, ?_⟩, hk⟩
  · rw [hk]; have := hn1 1 (by omega); rwa [h1] at this
  · rw [step m le_rfl, hmm]
    have := hn1 (m - 1) (by omega)
    rw [hm1] at this
    rwa [show n + (L * m + 2) - 2 = n + L * m by omega]

end W105412

theorem OMA.solution : type_of% @OMA.S_oeis_a105412_c2.main := by
  refine ⟨?_, W105412.two, ?_, W105412.cond⟩
  · have a1 : OMA.S_oeis_a105412_c2.P 2 = 5 := W105412.val (by norm_num) (by decide)
    have a2 : OMA.S_oeis_a105412_c2.P 7 = 19 := W105412.val (by norm_num) (by decide +kernel)
    have a3 : OMA.S_oeis_a105412_c2.P 12 = 41 := W105412.val (by norm_num) (by decide +kernel)
    have a4 : OMA.S_oeis_a105412_c2.P 17 = 61 := W105412.val (by norm_num) (by decide +kernel)
    refine ⟨a1, ⟨?_, ?_⟩, a3, ⟨?_, ?_⟩⟩
    · rw [a1]; norm_num
    · rw [show 2 + 5 = 7 from rfl, a2]; norm_num
    · rw [a3]; norm_num
    · rw [show 12 + 5 = 17 from rfl, a4]; norm_num
  · intro m hm
    refine (hm.image (f := OMA.S_oeis_a105412_c2.P) W105412.P_mono.injective.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨W105412.P_prime k, hk.1⟩
