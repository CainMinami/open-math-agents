import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Exit B Low Regime (u0 Dominates)
-- Credit: @pokemonlover1234
--
-- Proves H2 of R1.H3.R1.H1.R1 (Exit B low regime where hub defect u0 dominates all Stage-1 defects) via s5_originB_D0, s5_originB_M3Y3, and s5_originB_hub0_dom.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma ofFn_split_multiset {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) =
    (List.ofFn (fun i : Fin m => f (Fin.castLE hm i)) : Multiset ℕ) +
    (List.ofFn (fun i : Fin (n - m) => f ⟨m + i.val, by omega⟩) : Multiset ℕ) := by
  rw [Multiset.coe_add]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with him
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_snoc_multiset {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc f a) : Multiset ℕ) = (List.ofFn f : Multiset ℕ) + {a} := by
  have h : List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hin
      · simp [Fin.snoc, hin]
      · have hi_eq : i = n := by simp at hi1; omega
        subst hi_eq; simp [Fin.snoc]
  rw [h, ← Multiset.coe_add, Multiset.coe_singleton]

private lemma ofFn_update_add_one {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) :
    (List.ofFn (Function.update f i₀ (f i₀ + 1)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + 1} := by
  have h1 : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length),
      (L.set idx (L[idx] + 1) : Multiset ℕ) + {L[idx]} = (L : Multiset ℕ) + {L[idx] + 1} := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a t ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [List.set_cons_zero, List.getElem_cons_zero, multiset_coe_cons_eq]
        rw [← Multiset.singleton_add, ← Multiset.singleton_add]; abel
      | succ k =>
        simp only [List.set_cons_succ, List.getElem_cons_succ, multiset_coe_cons_eq]
        have hk : k < t.length := by simp at hidx; omega
        have hrec := ih k hk
        calc a ::ₘ (t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}
            = a ::ₘ ((t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}) := by rw [Multiset.cons_add]
          _ = a ::ₘ ((t : Multiset ℕ) + {t[k] + 1}) := by rw [hrec]
          _ = a ::ₘ (t : Multiset ℕ) + {t[k] + 1} := by rw [Multiset.cons_add]
  have hset : List.ofFn (Function.update f i₀ (f i₀ + 1)) =
      (List.ofFn f).set i₀.val ((List.ofFn f)[i₀.val]'(by simp) + 1) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, List.getElem_set]
      split_ifs with h
      · have hj : (⟨j, by simp at hj1; omega⟩ : Fin n) = i₀ := Fin.ext h.symm
        rw [hj, Function.update_self]
      · exact Function.update_of_ne (fun heq => h (congrArg Fin.val heq).symm) _ _
  have h2 := h1 (List.ofFn f) i₀.val (by simp)
  rw [hset]
  simpa only [List.getElem_ofFn, Fin.eta] using h2

private lemma fin_update_sub_one_sum {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (h : 1 ≤ f i₀) :
    (∑ i, Function.update f i₀ (f i₀ - 1) i) + 1 = ∑ i, f i := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update f i₀ (f i₀ - 1)) (Finset.mem_univ i₀)
  have hrest : ∑ x ∈ Finset.univ.erase i₀, Function.update f i₀ (f i₀ - 1) x =
      ∑ x ∈ Finset.univ.erase i₀, f x :=
    Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
  rw [Function.update_self, hrest] at h2
  clear * - h h1 h2; omega

private lemma fin_exists_pos_of_sum_pos {n : ℕ} {f : Fin n → ℕ} (h : 1 ≤ ∑ i, f i) :
    ∃ i : Fin n, 1 ≤ f i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero (fun i _ => Nat.lt_one_iff.mp (hnone i))
  clear * - h h0; omega

private lemma multiset_exists_ge_two_of_card_lt_sum {M : Multiset ℕ} (h : M.card < M.sum) :
    ∃ x ∈ M, 2 ≤ x := by
  by_contra hnone
  push Not at hnone
  have hle_gen : ∀ S : Multiset ℕ, (∀ x ∈ S, x < 2) → S.sum ≤ S.card := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hlt
      have ha : a ≤ 1 := Nat.lt_succ_iff.mp (hlt a (Multiset.mem_cons_self a s))
      have hs := ih (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      clear * - ha hs; omega
  have hle := hle_gen M hnone
  clear * - h hle; omega

private def HasFacesState (r d s nb nc : ℕ) (F : Fin r → ℕ)
    (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop) (b_ext c_ext : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e)

private lemma facesState_cast {r d d' s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d')
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F bw bc wTouch cTouch adj b_ext c_ext := by
  subst hd; exact h

private lemma facesState_to_realizable {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
      fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
      fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, hfx, _, _, _, _, _, _, hfy, hfz, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma facesState_weaken {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop}
    {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F bw bc wTouch' cTouch' adj' b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  exact ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    fun i t ht => hwt i t (hw i t ht),
    fun j t ht => hct j t (hc j t ht),
    fun i j hij => hadj i j (ha i j hij)⟩

private lemma facesState_congr {r d d' s nb nc : ℕ} {F F' : Fin r → ℕ}
    {bw bw' : Fin nb → ℕ} {bc bc' : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop} {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d') (hF : F = F') (hbw : bw = bw') (hbc : bc = bc')
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F' bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  subst hd hF hbw hbc
  exact facesState_weaken hw hc ha h

private lemma facesState_symm_bc {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nc nb F bc bw cTouch wTouch (fun j i => adj i j) c_ext b_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hij⟩
    exact ⟨g, hsub hg, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ t e, x⁻¹.SameCycle (G t) (z⁻¹ e) ↔ x.SameCycle (G t) (y e) := by
    intro t e
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun hc => hc.trans ⟨-1, by simp⟩, fun hc => hc.trans ⟨1, rfl⟩⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, G, C, W, hxyz', htr',
    by rw [fullCycleType_inv, hfx],
    fun t => by rw [oL_inv, hG t],
    fun t₁ t₂ hne hc => hGd t₁ t₂ hne ((sameCycle_inv_iff x _ _).mp hc),
    fun j => by rw [oL_inv, hC j],
    fun j₁ j₂ hne hc => hCd j₁ j₂ hne ((sameCycle_inv_iff z _ _).mp hc),
    fun i => by rw [oL_inv, hW i],
    fun i₁ i₂ hne hc => hWd i₁ i₂ hne ((sameCycle_inv_iff y _ _).mp hc),
    by rw [fullCycleType_inv, hfz],
    by rw [fullCycleType_inv, hfy],
    ?_, ?_, ?_⟩
  · intro j t hj
    rcases hct j t hj with ⟨e, hCe, hge⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (hface_iff t e).mpr hge⟩
  · intro i t hi
    rcases hwt i t hi with ⟨e, hWe, hge⟩
    exact ⟨e, (sameCycle_inv_iff y _ _).mpr hWe, (hface_iff t e).mpr hge⟩
  · intro j i hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (sameCycle_inv_iff y _ _).mpr hWe⟩

private lemma facesState_trim {r d s nb₀ nc₀ nb nc : ℕ}
    (hnb : nb₀ ≤ nb) (hnc : nc₀ ≤ nc) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb₀ nc₀ F
      (fun i => bw (Fin.castLE hnb i)) (fun j => bc (Fin.castLE hnc j))
      (fun i t => wTouch (Fin.castLE hnb i) t) (fun j t => cTouch (Fin.castLE hnc j) t)
      (fun i j => adj (Fin.castLE hnb i) (Fin.castLE hnc j))
      ((List.ofFn (fun i : Fin (nb - nb₀) => bw ⟨nb₀ + i.val, by omega⟩) : Multiset ℕ) + b_ext)
      ((List.ofFn (fun j : Fin (nc - nc₀) => bc ⟨nc₀ + j.val, by omega⟩) : Multiset ℕ) + c_ext) := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  refine ⟨x, y, z, G, fun i => W (Fin.castLE hnb i), fun j => C (Fin.castLE hnc j),
    hxyz, htr, hfx, hG, hGd,
    fun i => hW _, fun i₁ i₂ hne => hWd _ _ (fun heq => hne (Fin.castLE_injective hnb heq)),
    fun j => hC _, fun j₁ j₂ hne => hCd _ _ (fun heq => hne (Fin.castLE_injective hnc heq)),
    by rw [hfy, ofFn_split_multiset hnb bw, add_assoc],
    by rw [hfz, ofFn_split_multiset hnc bc, add_assoc],
    fun i t ht => hwt _ t ht, fun j t ht => hct _ t ht, fun i j hij => hadj _ _ hij⟩

private lemma facesState_add_black_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 1) s nb (nc + 1)
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 1)) (Fin.snoc bc 1)
      wTouch (Fin.snoc cTouch (fun t => t = t₀))
      (fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0))
      b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u, hWu, hGu⟩
  rcases lift_opW hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', _, hoLz0, _, hy_other, hy_same, hz_pres⟩
  let ty := swap (y u).succ (0 : Fin (d + 1))
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := ext0 x * ty
  let y' := ext0 y * tsw
  let z' := ext0 z
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hx'_same : ∀ e : Fin d, x.SameCycle (G t₀) e →
      x'.SameCycle (G t₀).succ e.succ ∧ oL x' e.succ = F t₀ + 1 := by
    intro e he
    have h1 : (ext0 x).SameCycle (y u).succ (G t₀).succ :=
      (ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm
    have h2 : (ext0 x).SameCycle (y u).succ e.succ :=
      (ext0_sameCycle_succ x (y u) e).mpr (hGu.symm.trans he)
    have hsc1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr (Or.inl h1)
    have hsc2 : x'.SameCycle (y u).succ e.succ :=
      (sameCycle_mul_swap (ext0 x) hnx e.succ).mpr (Or.inl h2)
    refine ⟨hsc1.symm.trans hsc2, ?_⟩
    rw [← oL_of_sameCycle hsc2, oL_mul_swap_left (ext0 x) hnx, ext0_oL_succ, ext0_oL_zero,
      ← oL_of_sameCycle hGu, hG t₀]
  have hx'_t0_0 : x'.SameCycle (G t₀).succ 0 := by
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    have h2 : x'.SameCycle (y u).succ 0 :=
      (sameCycle_mul_swap (ext0 x) hnx 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans h2
  have hx'_other : ∀ t : Fin r, t ≠ t₀ →
      (∀ e : Fin d, x'.SameCycle (G t).succ e.succ ↔ x.SameCycle (G t) e) ∧
      oL x' (G t).succ = F t ∧ ¬ x'.SameCycle (G t₀).succ (G t).succ := by
    intro t ht
    have hne : ¬ x.SameCycle (G t₀) (G t) := hGd t₀ t ht.symm
    have ha : ¬ (ext0 x).SameCycle (y u).succ (G t).succ := fun hc =>
      hne (hGu.trans ((ext0_sameCycle_succ x (y u) (G t)).mp hc))
    have hb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (G t).succ := fun hc =>
      ext0_not_sameCycle_zero x (G t) hc.symm
    refine ⟨fun e => by rw [sameCycle_mul_swap_other (ext0 x) ha hb, ext0_sameCycle_succ],
      by rw [oL_mul_swap_other (ext0 x) ha hb, ext0_oL_succ, hG t], ?_⟩
    intro hsc
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    rcases (sameCycle_mul_swap (ext0 x) hnx (G t).succ).mp (h1.trans hsc) with hca | hcb
    · exact ha hca
    · exact hb hcb
  have hoL_xyu : oL x (y u) = F t₀ := by rw [← oL_of_sameCycle hGu, hG t₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1 := by
    rw [hoL_xyu, hfx] at hfx'
    have hupd := ofFn_update_add_one F t₀
    have h1 : fullCycleType x' + {F t₀} =
        ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1) + {F t₀} := by
      calc fullCycleType x' + {F t₀}
          = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 + {F t₀ + 1} := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + 1}) + Multiset.replicate s 1 := by abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + {F t₀}) +
              Multiset.replicate s 1 := by rw [← hupd]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) +
              Multiset.replicate s 1) + {F t₀} := by abel
    exact add_right_cancel h1
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 1) : Multiset ℕ) + c_ext := by
    rw [hfz', hfz, ofFn_snoc_multiset]; abel
  let G' : Fin r → Fin (d + 1) := fun t => (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin (nc + 1) → Fin (d + 1) := Fin.snoc (fun j => (C j).succ) 0
  have hy'_same_succ : ∀ e : Fin d, y'.SameCycle u.succ e.succ ↔ y.SameCycle u e := fun e =>
    sameCycle_mul_swap_zero_iff y u u e
  have hy'_map_succ : ∀ t : Fin r, ∀ e : Fin d,
      x.SameCycle (G t) (y e) → x'.SameCycle (G' t) (y' e.succ) := by
    intro t e hge
    by_cases heu : e = u
    · subst heu
      have ht_eq : t = t₀ := by
        by_contra hne
        exact hGd t₀ t (Ne.symm hne) (hGu.trans hge.symm)
      subst ht_eq
      have hy0 : y' e.succ = 0 := by simp [y', tsw, ext0_zero]
      rw [hy0]; exact hx'_t0_0
    · have hne : e.succ ≠ u.succ := fun hc => heu (Fin.succ_injective _ hc)
      have hye : y' e.succ = (y e).succ := by
        simp [y', tsw, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e), ext0_succ]
      rw [hye]
      by_cases ht : t = t₀
      · subst ht; exact (hx'_same (y e) hge).1
      · exact ((hx'_other t ht).1 (y e)).mpr hge
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [G', Function.update_self]; exact (hx'_same (G t) (SameCycle.refl _ _)).2
    · simp only [G', Function.update_of_ne ht]; exact (hx'_other t ht).2.1
  · intro t₁ t₂ hne
    by_cases h1 : t₁ = t₀
    · subst h1; exact (hx'_other t₂ hne.symm).2.2
    · by_cases h2 : t₂ = t₀
      · subst h2; intro hc; exact (hx'_other t₁ h1).2.2 hc.symm
      · intro hc; exact hGd t₁ t₂ hne (((hx'_other t₁ h1).1 (G t₂)).mp hc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]
      rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_mul_swap_zero_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hoLz0
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz_pres (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C j0) hsc.symm
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C i0) hsc
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) (((hz_pres (C i0)).2 (C j0)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, hy'_map_succ t e hge⟩
  · intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, C']
      rintro rfl
      refine ⟨0, SameCycle.refl _ _, ?_⟩
      have hy0 : y' 0 = (y u).succ := by simp [y', tsw, ext0_succ]
      rw [hy0]; exact (hx'_same (y u) hGu).1
    | cast j0 =>
      simp only [Fin.snoc_castSucc, C']
      intro hj
      rcases hct j0 t hj with ⟨e, hCe, hge⟩
      exact ⟨e.succ, ((hz_pres (C j0)).2 e).mpr hCe, hy'_map_succ t e hge⟩
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last, Fin.lastCases_last]
      rintro rfl
      have hsc_u0 : y'.SameCycle u.succ 0 :=
        (sameCycle_mul_swap (ext0 y) (ext0_not_sameCycle_zero y u) 0).mpr (Or.inr (SameCycle.refl _ 0))
      have hsc_Wi_u : y'.SameCycle (W i).succ u.succ :=
        (sameCycle_mul_swap_zero_iff y u (W i) u).mpr hWu
      exact ⟨0, hsc_Wi_u.trans hsc_u0, SameCycle.refl _ _⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
      intro hij
      rcases hadj i j0 hij with ⟨e, hWe, hCe⟩
      exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, ((hz_pres (C j0)).2 e).mpr hCe⟩

private lemma facesState_add_white_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 1) s (nb + 1) nc
      (Function.update F t₀ (F t₀ + 1))
      (Fin.snoc bw 1) (Function.update bc j₀ (bc j₀ + 1))
      (Fin.snoc wTouch (fun t => t = t₀)) cTouch
      (fun i j => i.lastCases (j = j₀) (fun i0 => adj i0 j))
      b_ext c_ext :=
  facesState_symm_bc (facesState_add_black_leaf (facesState_symm_bc h) j₀ t₀ hjt)

private lemma facesState_add_digon {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + 1) (s + 1) nb nc F
      (Function.update bw i₀ (bw i₀ + 1)) (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hadj i₀ j₀ hadj0 with ⟨u, hWu, hCu⟩
  rcases lift_opA hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := tsw * ext0 x * tsw
  let y' := tsw * ext0 y
  let z' := ext0 z * tsw
  have htsw_inv : tsw * tsw = 1 := swap_mul_self _ _
  have hsc_x' : ∀ a b : Fin (d + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (tsw a) (tsw b) := by
    intro a b
    have hpow : ∀ n : ℤ, x' ^ n = tsw * (ext0 x ^ n) * tsw := fun n => by
      have h1 : x' = tsw * ext0 x * tsw⁻¹ := by rw [swap_inv]
      rw [h1, conj_zpow, swap_inv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 := congrArg tsw hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, hn, swap_apply_self]
  have hoL_x' : ∀ a : Fin (d + 1), oL x' a = oL (ext0 x) (tsw a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun v _ => tsw v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢; exact (hsc_x' a v).mp hv
    · intro v1 _ v2 _ h; exact tsw.injective h
    · intro b hb; refine ⟨tsw b, ?_, swap_apply_self _ _ b⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x' a (tsw b)).mpr (by simpa [tsw] using hb)
  have hfx_new : fullCycleType x' = (List.ofFn F : Multiset ℕ) + Multiset.replicate (s + 1) 1 := by
    rw [hfx', hfx, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hoL_zu : oL z u = bc j₀ := by rw [← oL_of_sameCycle hCu, hC j₀]
  have hfz_new : fullCycleType z' =
      (List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext := by
    rw [hoL_zu, hfz] at hfz'
    have hupd := ofFn_update_add_one bc j₀
    have h1 : fullCycleType z' + {bc j₀} =
        ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by
      calc fullCycleType z' + {bc j₀}
          = (List.ofFn bc : Multiset ℕ) + c_ext + {bc j₀ + 1} := hfz'
        _ = ((List.ofFn bc : Multiset ℕ) + {bc j₀ + 1}) + c_ext := by abel
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + {bc j₀}) + c_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by abel
    exact add_right_cancel h1
  let G' : Fin r → Fin (d + 1) := fun t => tsw (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin nc → Fin (d + 1) := fun j => (C j).succ
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t; rw [hoL_x', show tsw (G' t) = (G t).succ by simp [G', tsw], ext0_oL_succ, hG t]
  · intro t₁ t₂ hne hsc
    rw [hsc_x'] at hsc
    simp only [G', tsw, swap_apply_self] at hsc
    exact hGd t₁ t₂ hne ((ext0_sameCycle_succ x _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]; rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_swap_zero_mul_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    by_cases hj : j = j₀
    · subst hj; simp only [C', Function.update_self]; rw [(hz_same (C j) hCu.symm).1, hC j]
    · simp only [C', Function.update_of_ne hj]
      have hns : ¬ z.SameCycle u (C j) := fun hc => hCd j₀ j (Ne.symm hj) (hCu.trans hc)
      rw [(hz_other (C j) hns).1, hC j]
  · intro j₁ j₂ hne hsc
    exact hCd j₁ j₂ hne ((sameCycle_mul_swap_zero_iff z u (C j₁) (C j₂)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    refine ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro j t ht
    rcases hct j t ht with ⟨e, hCe, hge⟩
    refine ⟨e.succ, (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro i j hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe,
      (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe⟩

private lemma facesState_add_digons (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + k) (s + k) nb nc F
      (Function.update bw i₀ (bw i₀ + k)) (Function.update bc j₀ (bc j₀ + k))
      wTouch cTouch adj b_ext c_ext := by
  induction k with
  | zero =>
    simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_add_digon ih i₀ j₀ hadj0
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + k)) i₀
        (Function.update bw i₀ (bw i₀ + k) i₀ + 1) = Function.update bw i₀ (bw i₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbc : Function.update (Function.update bc j₀ (bc j₀ + k)) j₀
        (Function.update bc j₀ (bc j₀ + k) j₀ + 1) = Function.update bc j₀ (bc j₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    rw [hbw, hbc] at h1
    simpa [add_assoc] using h1

private lemma facesState_attach_digon_C {r d s nb nc y : ℕ} (hy : 1 ≤ y) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + y) (s + (y - 1)) nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + y)) bc
      wTouch cTouch adj b_ext ({y} + c_ext) := by
  have h1 := facesState_add_black_leaf h i₀ t₀ hit
  have h2 := facesState_add_digons (y - 1) h1 i₀ (Fin.last nc) (by simp)
  have h3 := facesState_trim (le_refl nb) (Nat.le_succ nc) h2
  have hlen : d + 1 + (y - 1) = d + y := by clear * - hy; omega
  have hbw_eq : (fun i => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
      (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) (Fin.castLE le_rfl i)) =
      Function.update bw i₀ (bw i₀ + y) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp; clear * - hy; omega
    · simp [hi]
  have hbc_eq : (fun j : Fin nc => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
      ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) (Fin.castLE (Nat.le_succ nc) j)) = bc := by
    funext j
    have hne : Fin.castLE (Nat.le_succ nc) j ≠ Fin.last nc := Fin.castSucc_ne_last j
    rw [Function.update_of_ne hne]
    exact Fin.snoc_castSucc _ _ j
  have hcext_eq :
      (List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) : Multiset ℕ) = {y} := by
    have hsub : nc + 1 - nc = 1 := by omega
    have hL : List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) = [y] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0
        simp only [List.getElem_ofFn, List.getElem_cons_zero]
        have hlast : (⟨nc + 0, by omega⟩ : Fin (nc + 1)) = Fin.last nc := Fin.ext (by simp)
        rw [hlast, Function.update_self, Fin.snoc_last]; clear * - hy; omega
    rw [hL]; rfl
  have hbext_eq :
      (List.ofFn (fun i : Fin (nb - nb) => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
        (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩) : Multiset ℕ) = 0 := by
    have : nb - nb = 0 := Nat.sub_self nb
    have hL : (List.ofFn (fun i : Fin (nb - nb) =>
        Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
          (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩)).length = 0 := by
      simp
    rw [List.eq_nil_of_length_eq_zero hL]; rfl
  have hct_eq : (fun j t => (Fin.snoc cTouch (fun t => t = t₀) : Fin (nc + 1) → Fin r → Prop)
      (Fin.castLE (Nat.le_succ nc) j) t) = cTouch := by
    funext j t; exact congrFun (Fin.snoc_castSucc _ _ j) t
  have hadj_eq : (fun i j => (Fin.castLE (Nat.le_succ nc) j).lastCases (Fin.castLE le_rfl i = i₀)
      (fun j0 => adj (Fin.castLE le_rfl i) j0)) = adj := by
    funext i j
    have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
    rw [hcast, Fin.lastCases_castSucc]; rfl
  rw [hbw_eq, hbc_eq, hcext_eq, hbext_eq, zero_add, hct_eq, hadj_eq] at h3
  exact facesState_cast hlen h3

private lemma ofFn_update_add_k {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (k : ℕ) :
    (List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + k} := by
  induction k with
  | zero => simp [Function.update_eq_self]
  | succ k ih =>
    have hstep := ofFn_update_add_one (Function.update f i₀ (f i₀ + k)) i₀
    simp only [Function.update_self, Function.update_idem] at hstep
    have h1 : (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k} =
        ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by
      calc (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k}
          = ((List.ofFn (Function.update f i₀ (f i₀ + k + 1)) : Multiset ℕ) + {f i₀ + k}) + {f i₀} := by
              rw [show f i₀ + (k + 1) = f i₀ + k + 1 by omega]; abel
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀ + k + 1}) + {f i₀} := by
              rw [hstep]
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀}) + {f i₀ + (k + 1)} := by
              rw [show f i₀ + k + 1 = f i₀ + (k + 1) by omega]; abel
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + k}) + {f i₀ + (k + 1)} := by rw [ih]
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by abel
    exact add_right_cancel h1

private lemma facesState_glue_multiTree_W {r d₁ d₂ s nb nc e k₂ : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext B C : Multiset ℕ}
    (hk₂ : (e ::ₘ B).card + C.card - 1 = k₂)
    (h1 : HasFacesState r d₁ s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀)
    (h2 : HasMultiTree d₂ (e ::ₘ B) C) :
    HasFacesState r (d₁ + d₂) (s + (d₂ - k₂)) nb nc
      (Function.update F t₀ (F t₀ + k₂))
      (Function.update bw i₀ (bw i₀ + e)) bc
      wTouch cTouch adj (b_ext + B) (c_ext + C) := by
  rcases h1 with ⟨x₁, y₁, z₁, G, W, C₁, hxyz₁, htr₁, hfx₁, hG, hGd, hW, hWd, hC, hCd,
    hfy₁, hfz₁, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u₁, hWu₁, hGu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk₂] at hgoL₂ hfx₂
  have he_mem : e ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType he_mem with ⟨u₂0, hu₂0⟩
  rcases hyf₂ u₂0 with ⟨u₂, hyu₂_sc, hxu₂_sc⟩
  have hyu₂ : oL y₂ u₂ = e := by rw [← oL_of_sameCycle hyu₂_sc, hu₂0]
  have hxu₂ : oL x₂ (y₂ u₂) = k₂ := by rw [← oL_of_sameCycle hxu₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ u₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hny : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnx : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
  have hxu₁ : oL x₁ (y₁ u₁) = F t₀ := by rw [← oL_of_sameCycle hGu₁, hG t₀]
  have hyu₁ : oL y₁ u₁ = bw i₀ := by rw [← oL_of_sameCycle hWu₁, hW i₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
      Multiset.replicate (s + (d₂ - k₂)) 1 := by
    have hm := fullCycleType_mul_swap (permSum x₁ x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxu₂] at hm
    have hupd := ofFn_update_add_k F t₀ k₂
    have hcancel : fullCycleType x' + ({F t₀} + {k₂}) =
        ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
          Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by
      calc fullCycleType x' + ({F t₀} + {k₂})
          = fullCycleType x' + {F t₀, k₂} := rfl
        _ = ((List.ofFn F : Multiset ℕ) + Multiset.replicate s 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {F t₀ + k₂} := hm
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + k₂}) +
            (Multiset.replicate s 1 + Multiset.replicate (d₂ - k₂) 1) + {k₂} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) + {F t₀}) +
            Multiset.replicate (s + (d₂ - k₂)) 1 + {k₂} := by
              rw [← hupd, ← Multiset.replicate_add]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
            Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by abel
    exact add_right_cancel hcancel
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B) := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hm
    have hupd := ofFn_update_add_k bw i₀ e
    have hcancel : fullCycleType y' + ({bw i₀} + {e}) =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B)) + ({bw i₀} + {e}) := by
      calc fullCycleType y' + ({bw i₀} + {e})
          = fullCycleType y' + {bw i₀, e} := rfl
        _ = ((List.ofFn bw : Multiset ℕ) + b_ext) + (e ::ₘ B) + {bw i₀ + e} := hm
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + e}) + (b_ext + B) + {e} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + {bw i₀}) +
            (b_ext + B) + {e} := by rw [← hupd]
        _ = _ := by abel
    exact add_right_cancel hcancel
  have hfz_new : fullCycleType z' = (List.ofFn bc : Multiset ℕ) + (c_ext + C) := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂, add_assoc]
  have hx'_inl_iff : ∀ a b : Fin d₁,
      x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ x₁.SameCycle a b := by
    intro a b
    by_cases ha : x₁.SameCycle (y₁ u₁) a
    · have h1 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mpr ha
      have hsc1 : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr x₁ x₂ b (y₂ u₂))
      · intro hab
        have h2 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h2))
    · have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mp h)
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr x₁ x₂ a (y₂ u₂) h.symm
      rw [sameCycle_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_sameCycle_inl]
  have hy'_inl_iff : ∀ a b : Fin d₁,
      y'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ y₁.SameCycle a b := by
    intro a b
    by_cases ha : y₁.SameCycle u₁ a
    · have h1 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl y₁ y₂ u₁ a).mpr ha
      have hsc1 : y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum y₁ y₂) hny _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl y₁ y₂ u₁ b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr y₁ y₂ b u₂)
      · intro hab
        have h2 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl y₁ y₂ u₁ b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h2))
    · have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl y₁ y₂ u₁ a).mp h)
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr y₁ y₂ a u₂ h.symm
      rw [sameCycle_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_sameCycle_inl]
  let G' : Fin r → Fin (d₁ + d₂) := fun t => finSumFinEquiv (Sum.inl (G t))
  let W' : Fin nb → Fin (d₁ + d₂) := fun i => finSumFinEquiv (Sum.inl (W i))
  let C' : Fin nc → Fin (d₁ + d₂) := fun j => finSumFinEquiv (Sum.inl (C₁ j))
  have hy'_touch : ∀ t : Fin r, ∀ v : Fin d₁,
      x₁.SameCycle (G t) (y₁ v) → x'.SameCycle (G' t) (y' (finSumFinEquiv (Sum.inl v))) := by
    intro t v hv
    by_cases hvu : v = u₁
    · subst hvu
      have ht_eq : t = t₀ := by
        by_contra hne; exact hGd t₀ t (Ne.symm hne) (hGu₁.trans hv.symm)
      subst ht_eq
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = j₂ := by
        simp only [y', Perm.mul_apply, i₁, i₂, j₂, swap_apply_left, permSum_inr]
      rw [hy_val]
      have h1 : x'.SameCycle (G' t) j₁ := (hx'_inl_iff (G t) (y₁ v)).mpr hv
      have h2 : x'.SameCycle j₁ j₂ :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx j₂).mpr (Or.inr (SameCycle.refl _ _))
      exact h1.trans h2
    · have hne1 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₁ := fun h =>
        hvu (Sum.inl.inj (finSumFinEquiv.injective h))
      have hne2 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₂ := fun h =>
        Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = finSumFinEquiv (Sum.inl (y₁ v)) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
      rw [hy_val]
      exact (hx'_inl_iff (G t) (y₁ v)).mpr hv
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [Function.update_self]
      have hsc : x'.SameCycle j₁ (G' t) := (hx'_inl_iff (y₁ u₁) (G t)).mpr hGu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum x₁ x₂) hnx,
        permSum_oL_inl, permSum_oL_inr, hxu₁, hxu₂]
    · simp only [Function.update_of_ne ht]
      have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (G' t) := fun h =>
        hGd t₀ t (Ne.symm ht) (hGu₁.trans ((permSum_sameCycle_inl x₁ x₂ _ _).mp h))
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (G' t) := fun h =>
        permSum_not_sameCycle_lr x₁ x₂ (G t) (y₂ u₂) h.symm
      rw [oL_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_oL_inl, hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_inl_iff _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]
      have hsc : y'.SameCycle i₁ (W' i) := (hy'_inl_iff u₁ (W i)).mpr hWu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum y₁ y₂) hny,
        permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
    · simp only [Function.update_of_ne hi]
      have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (W' i) := fun h =>
        hWd i₀ i (Ne.symm hi) (hWu₁.trans ((permSum_sameCycle_inl y₁ y₂ _ _).mp h))
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (W' i) := fun h =>
        permSum_not_sameCycle_lr y₁ y₂ (W i) u₂ h.symm
      rw [oL_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_oL_inl, hW i]
  · intro i₁' i₂' hne hsc; exact hWd i₁' i₂' hne ((hy'_inl_iff _ _).mp hsc)
  · intro j; rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hC j]
  · intro j₁' j₂' hne hsc
    exact hCd j₁' j₂' hne ((permSum_sameCycle_inl z₁ z₂ _ _).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨v, hWv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv, hy'_touch t v hgv⟩
  · intro j t ht
    rcases hct j t ht with ⟨v, hCv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv, hy'_touch t v hgv⟩
  · intro i j hij
    rcases hadj i j hij with ⟨v, hWv, hCv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv,
      (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv⟩

private lemma facesState_grow_forest_face (m : ℕ) :
    ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
      HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i, 0 < eb i → wTouch i t₀) →
      (∀ j, 0 < ec j → cTouch j t₀) →
      B_in.card + C_in.card = m →
      (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
      (∑ i, eb i) + B_in.sum = m →
      (∑ j, ec j) + C_in.sum = m →
      (0 < m → 1 ≤ (∑ i, eb i) + (∑ j, ec j)) →
      ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
        (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
        (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
        (adj' : Fin nb' → Fin nc' → Prop),
        (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
        (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
        (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
        (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
        (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
        (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
        (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
        (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
        HasFacesState r (d + m) s nb' nc' (Function.update F t₀ (F t₀ + m))
          bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  induction m with
  | zero =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate _ _ hcard _ _ hsb hsc _
    have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    have hC0 : C_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    subst hB0 hC0
    simp only [Multiset.sum_zero, add_zero] at hsb hsc
    have heb0 : ∀ i, eb i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hsb) i (Finset.mem_univ i)
    have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc) j (Finset.mem_univ j)
    refine ⟨nb, nc, le_rfl, le_rfl, bw, bc, wTouch, cTouch, adj,
      fun i => by simp [heb0 i], fun j => by simp [hec0 j],
      by simp [heb0], by simp [hec0],
      fun _ _ h => h, fun _ _ h => h,
      fun i hi => absurd hi (not_le_of_gt i.isLt),
      fun j hj => absurd hj (not_le_of_gt j.isLt),
      fun _ _ h => h, by simpa [Function.update_eq_self] using hstate⟩
  | succ m ih =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot
    have hroot1 : 1 ≤ (∑ i, eb i) + (∑ j, ec j) := hroot (Nat.succ_pos m)
    have h1_mem : 1 ∈ C_in ∨ 1 ∈ B_in := by
      by_contra hnone; push Not at hnone
      have hB2 : ∀ x ∈ B_in, 2 ≤ x := fun x hx => by
        have hxp := hBpos x hx; have hx1 : x ≠ 1 := fun h => hnone.2 (h ▸ hx); clear * - hxp hx1; omega
      have hC2 : ∀ y ∈ C_in, 2 ≤ y := fun y hy => by
        have hyp := hCpos y hy; have hy1 : y ≠ 1 := fun h => hnone.1 (h ▸ hy); clear * - hyp hy1; omega
      have hBs := multiset_sum_ge_mul_card hB2
      have hCs := multiset_sum_ge_mul_card hC2
      clear * - hcard hsb hsc hroot1 hBs hCs; omega
    -- Core asymmetric step: given `1 ∈ C_in`, peel it last via `facesState_add_black_leaf`!
    have hstep_C1 : ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
        (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (∀ i, 0 < eb i → wTouch i t₀) → (∀ j, 0 < ec j → cTouch j t₀) →
        B_in.card + C_in.card = m + 1 →
        (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
        (∑ i, eb i) + B_in.sum = m + 1 → (∑ j, ec j) + C_in.sum = m + 1 →
        1 ≤ (∑ i, eb i) + (∑ j, ec j) → 1 ∈ C_in →
        ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
          (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
          (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
          (adj' : Fin nb' → Fin nc' → Prop),
          (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
          (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
          (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
          (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
          (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
          (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
          (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
          (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
          (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
          HasFacesState r (d + (m + 1)) s nb' nc' (Function.update F t₀ (F t₀ + (m + 1)))
            bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
        hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
      set C_in' := C_in.erase 1
      have hC_eq : C_in = 1 ::ₘ C_in' := (Multiset.cons_erase h1C).symm
      have hC_card : C_in'.card + 1 = C_in.card := by
        have := congrArg Multiset.card hC_eq; simp only [Multiset.card_cons] at this; omega
      have hC_sum : C_in'.sum + 1 = C_in.sum := by
        have := congrArg Multiset.sum hC_eq; simp only [Multiset.sum_cons] at this; omega
      have hC'_pos : ∀ y ∈ C_in', 0 < y := fun y hy => hCpos y (Multiset.mem_of_mem_erase hy)
      by_cases hm0 : m = 0
      · subst hm0
        have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC'0 : C_in' = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC_sing : C_in = {1} := by rw [hC_eq, hC'0]; rfl
        have hsb1 : ∑ i, eb i = 1 := by rw [hB0, Multiset.sum_zero, add_zero] at hsb; exact hsb
        have hsc0 : ∑ j, ec j = 0 := by rw [hC_sing, Multiset.sum_singleton] at hsc; clear * - hsc; omega
        have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc0) j (Finset.mem_univ j)
        rcases fin_exists_pos_of_sum_pos (by omega : 1 ≤ ∑ i, eb i) with ⟨i₀, hi₀⟩
        have hupd_sum := fin_update_sub_one_sum eb i₀ hi₀
        have hupd0 : ∀ i, Function.update eb i₀ (eb i₀ - 1) i = 0 := fun i =>
          (Finset.sum_eq_zero_iff.mp (by clear * - hsb1 hupd_sum; omega)) i (Finset.mem_univ i)
        have heb_eq : ∀ i, bw i + eb i = Function.update bw i₀ (bw i₀ + 1) i := by
          intro i
          by_cases hi : i = i₀
          · subst hi; have h1 := hupd0 i; rw [Function.update_self] at h1
            rw [Function.update_self]; clear * - hi₀ h1; omega
          · have h1 := hupd0 i; rw [Function.update_of_ne hi] at h1
            rw [Function.update_of_ne hi]; clear * - h1; omega
        have hstep := facesState_add_black_leaf hstate i₀ t₀ (hwt_eb i₀ (by omega))
        refine ⟨nb, nc + 1, le_rfl, Nat.le_succ nc,
          Function.update bw i₀ (bw i₀ + 1), Fin.snoc bc 1,
          wTouch, Fin.snoc cTouch (fun t => t = t₀),
          fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0),
          fun i => (heb_eq i).symm,
          fun j => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hec0 j, add_zero],
          by rw [hB0, add_zero]; congr 1; apply List.ext_getElem <;> simp [heb_eq],
          by rw [ofFn_snoc_multiset, hC_sing]; congr 2; apply List.ext_getElem <;> simp [hec0],
          fun _ _ h => h,
          fun j t hj => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hj,
          fun i hi => absurd hi (not_le_of_gt i.isLt),
          fun j hj => by
            have hj_eq : j = Fin.last nc := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
            subst hj_eq; simp,
          fun i j hij => by
            dsimp only
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hij,
          hstep⟩
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        by_cases hcaseB : 1 ≤ ∑ i, eb i ∧ 2 ≤ (∑ i, eb i) + (∑ j, ec j)
        · rcases fin_exists_pos_of_sum_pos hcaseB.1 with ⟨i₀, hi₀⟩
          set eb' := Function.update eb i₀ (eb i₀ - 1)
          have hsum_eb' : (∑ i, eb' i) + 1 = ∑ i, eb i := fin_update_sub_one_sum eb i₀ hi₀
          have hwt_eb' : ∀ i, 0 < eb' i → wTouch i t₀ := fun i hi => by
            by_cases heq : i = i₀
            · subst heq; exact hwt_eb i (by omega)
            · simp only [eb', Function.update_of_ne heq] at hi; exact hwt_eb i hi
          rcases ih t₀ eb' ec B_in C_in' hstate hwt_eb' hct_ec
              (by clear * - hcard hC_card; omega) hBpos hC'_pos
              (by clear * - hsb hsum_eb'; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => by clear * - hcaseB hsum_eb'; omega) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          set i₁ : Fin nb' := Fin.castLE hnb i₀
          have hstep := facesState_add_black_leaf hstate' i₁ t₀
            (hwt_p i₀ t₀ (hwt_eb i₀ (by omega)))
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          have hbw'_i1 : bw' i₁ = bw i₀ + (eb i₀ - 1) := by
            rw [hbw' i₀]; simp only [eb', Function.update_self]
          have hfun_eq : (fun i => bw i + eb i) =
              Function.update (fun i => bw i + eb' i) i₀ ((bw i₀ + eb' i₀) + 1) := by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp only [eb', Function.update_self]; clear * - hi₀; omega
            · simp only [eb', Function.update_of_ne hi]
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self, hbw'_i1]; clear * - hi₀; omega
            · have hne : Fin.castLE hnb i ≠ i₁ := fun hc => hi (Fin.castLE_injective hnb hc)
              rw [Function.update_of_ne hne, hbw' i]; simp only [eb', Function.update_of_ne hi]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hupd2 := ofFn_update_add_one (fun i => bw i + eb' i) i₀
            have heq_val : bw' i₁ = bw i₀ + eb' i₀ := by
              rw [hbw'_i1]; simp only [eb', Function.update_self]
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', heq_val, hfun_eq]
              calc (List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + B_in + {bw i₀ + eb' i₀ + 1}
                  = ((List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + {bw i₀ + eb' i₀ + 1}) + B_in := by abel
                _ = ((List.ofFn (Function.update (fun i => bw i + eb' i) i₀ (bw i₀ + eb' i₀ + 1)) : Multiset ℕ) +
                    {bw i₀ + eb' i₀}) + B_in := by rw [← hupd2]
                _ = _ := by abel
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
        · -- Subcase A: attach black leaf to an interior `x ∈ B_in` (`x ≥ 2`)!
          have hB_lt : B_in.card < B_in.sum := by
            have hsum_ec_le : ∑ j, ec j ≤ m := by
              have hC'_ge : C_in'.card ≤ C_in'.sum := by
                have := multiset_sum_ge_mul_card (m := 1) (fun y hy => hC'_pos y hy)
                simpa using this
              clear * - hcard hC_card hC_sum hsc hC'_ge; omega
            have hsum_eb_le : ∑ i, eb i ≤ 1 := by
              by_cases h0 : ∑ i, eb i = 0
              · omega
              · have : ¬ 2 ≤ (∑ i, eb i) + (∑ j, ec j) := fun h2 => hcaseB ⟨by omega, h2⟩
                clear * - this; omega
            have h1 : B_in.card ≤ m := by clear * - hcard hC_card; omega
            by_cases hC'0 : C_in'.card = 0
            · have hC'_empty : C_in' = 0 := Multiset.card_eq_zero.mp hC'0
              have hsc_eq : ∑ j, ec j = m := by
                rw [hC'_empty, Multiset.sum_zero] at hC_sum; clear * - hsc hC_sum; omega
              have heb0 : ∑ i, eb i = 0 := by
                by_contra hne
                exact hcaseB ⟨by omega, by clear * - hne hsc_eq hm_pos; omega⟩
              clear * - hsb heb0 hcard hC_card hC'0; omega
            · clear * - hcard hC_card hsb hsum_eb_le hC'0; omega
          rcases multiset_exists_ge_two_of_card_lt_sum hB_lt with ⟨x, hx_mem, hx2⟩
          set B_in' := (x - 1) ::ₘ B_in.erase x
          have hB_eq : B_in = x ::ₘ B_in.erase x := (Multiset.cons_erase hx_mem).symm
          have hB'_card : B_in'.card = B_in.card := by
            have := congrArg Multiset.card hB_eq; simp only [B_in', Multiset.card_cons] at this ⊢; omega
          have hB'_sum : B_in'.sum + 1 = B_in.sum := by
            have := congrArg Multiset.sum hB_eq; simp only [B_in', Multiset.sum_cons] at this ⊢; omega
          have hB'_pos : ∀ z ∈ B_in', 0 < z := fun z hz => by
            rcases Multiset.mem_cons.mp hz with rfl | hz'
            · omega
            · exact hBpos z (Multiset.mem_of_mem_erase hz')
          rcases ih t₀ eb ec B_in' C_in' hstate hwt_eb hct_ec
              (by clear * - hcard hB'_card hC_card; omega) hB'_pos hC'_pos
              (by clear * - hsb hB'_sum; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => hroot1) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          -- Find index `i₁ : Fin nb'` with `nb ≤ i₁.val` and `bw' i₁ = x - 1`!
          have hsplit_bw' := ofFn_split_multiset hnb bw'
          have hpref_eq : (List.ofFn (fun i : Fin nb => bw' (Fin.castLE hnb i)) : Multiset ℕ) =
              (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ) := by
            congr 1; apply List.ext_getElem <;> simp [hbw']
          have htail_eq :
              (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) = B_in' := by
            apply add_left_cancel (a := (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ))
            rw [← hlistB', hsplit_bw', hpref_eq]
          have hxm1_mem : x - 1 ∈ (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) := by
            rw [htail_eq]; exact Multiset.mem_cons_self _ _
          rw [Multiset.mem_coe, List.mem_ofFn] at hxm1_mem
          rcases hxm1_mem with ⟨k₁, hk₁⟩
          set i₁ : Fin nb' := ⟨nb + k₁.val, by omega⟩
          have hi₁_ge : nb ≤ i₁.val := Nat.le_add_right nb k₁.val
          have hi₁_val : bw' i₁ = x - 1 := hk₁
          have hstep := facesState_add_black_leaf hstate' i₁ t₀ (hwt_new i₁ hi₁_ge)
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            have hne : Fin.castLE hnb i ≠ i₁ := fun hc => by
              have hval := congrArg Fin.val hc; dsimp [i₁] at hval; have := i.isLt; omega
            rw [Function.update_of_ne hne, hbw' i]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hx_add : bw' i₁ + 1 = x := by rw [hi₁_val]; omega
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', hx_add, hi₁_val]
              calc (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in' + {x}
                  = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    ((x - 1) ::ₘ B_in.erase x) + {x} := rfl
                _ = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    (x ::ₘ B_in.erase x) + {x - 1} := by simp only [← Multiset.singleton_add]; abel
                _ = ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {x - 1} := by rw [← hB_eq]
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
    rcases h1_mem with h1C | h1B
    · exact hstep_C1 t₀ eb ec B_in C_in hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
    · rcases hstep_C1 t₀ ec eb C_in B_in (facesState_symm_bc hstate) hct_ec hwt_eb
          (by rw [add_comm]; exact hcard) hCpos hBpos hsc hsb (by omega) h1B with
        ⟨nc', nb', hnc, hnb, bc', bw', cTouch', wTouch', adj',
          hbc', hbw', hlistC', hlistB', hct_p, hwt_p, hct_new, hwt_new, hadj_p, hstate'⟩
      exact ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', fun i j => adj' j i,
        hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new,
        fun i j hij => hadj_p j i hij, facesState_symm_bc hstate'⟩

private lemma subdivide_edge_perm {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hsep : ¬ x.SameCycle u (y u)) :
    let a : Fin (d + 2) := 0
    let b : Fin (d + 2) := 1
    let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
    let ext2 : Perm (Fin d) → Perm (Fin (d + 2)) := fun p => ext0 (ext0 p)
    let φ : Perm (Fin (d + 2)) := swap (ι u) a
    let x' : Perm (Fin (d + 2)) := ext2 x * swap (ι (y u)) b * swap (ι (x⁻¹ u)) a
    let y' : Perm (Fin (d + 2)) := ext2 y * swap a b
    let z' : Perm (Fin (d + 2)) := φ * ext2 z * φ * swap (ι u) b
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    x'.SameCycle (ι u) a ∧ x'.SameCycle (ι (y u)) b ∧ ¬ x'.SameCycle a b ∧
    (∀ v : Fin d, x.SameCycle u v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, x.SameCycle (y u) v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, ¬ x.SameCycle u v → ¬ x.SameCycle (y u) v → oL x' (ι v) = oL x v) ∧
    (∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w) ∧
    oL y' a = 2 ∧ y'.SameCycle a b ∧ y' a = b ∧ y' b = a ∧ (∀ v : Fin d, y' (ι v) = ι (y v)) ∧
    (∀ v : Fin d, oL y' (ι v) = oL y v ∧ ¬ y'.SameCycle a (ι v)) ∧
    (∀ v w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w) ∧
    oL z' b = 2 ∧ z'.SameCycle b (ι u) ∧
    (∀ v : Fin d, oL z' (φ (ι v)) = oL z v ∧ ¬ z'.SameCycle b (φ (ι v))) ∧
    (∀ v w : Fin d, z'.SameCycle (φ (ι v)) (φ (ι w)) ↔ z.SameCycle v w) := by
  intro a b ι ext2 φ x' y' z'
  have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
  have ha_ne : ∀ i : Fin d, a ≠ ι i := fun i => (Fin.succ_ne_zero _).symm
  have hb_ne : ∀ i : Fin d, b ≠ ι i := fun i hc =>
    Fin.succ_ne_zero i (Fin.succ_injective _ hc.symm)
  have hι_inj : Function.Injective ι := fun i j h => Fin.succ_injective _ (Fin.succ_injective _ h)
  have hext2_a : ∀ p : Perm (Fin d), ext2 p a = a := fun p => ext0_zero _
  have hext2_b : ∀ p : Perm (Fin d), ext2 p b = b := fun p => by
    change ext0 (ext0 p) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hext2_ι : ∀ (p : Perm (Fin d)) (i : Fin d), ext2 p (ι i) = ι (p i) := fun p i => by
    change ext0 (ext0 p) i.succ.succ = (p i).succ.succ
    rw [ext0_succ, ext0_succ]
  have hext2_sc : ∀ (p : Perm (Fin d)) (i j : Fin d),
      (ext2 p).SameCycle (ι i) (ι j) ↔ p.SameCycle i j := fun p i j => by
    change (ext0 (ext0 p)).SameCycle i.succ.succ j.succ.succ ↔ p.SameCycle i j
    rw [ext0_sameCycle_succ, ext0_sameCycle_succ]
  have hext2_not_a : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) a := fun p i =>
    ext0_not_sameCycle_zero (ext0 p) i.succ
  have hext2_not_b : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) b := fun p i hc => by
    have h1 : (ext0 p).SameCycle i.succ 0 := (ext0_sameCycle_succ (ext0 p) i.succ 0).mp hc
    exact ext0_not_sameCycle_zero p i h1
  have hext2_not_ab : ∀ p : Perm (Fin d), ¬ (ext2 p).SameCycle a b := fun p hc =>
    ext0_not_sameCycle_zero (ext0 p) 0 hc.symm
  have hext2_oL_ι : ∀ (p : Perm (Fin d)) (i : Fin d), oL (ext2 p) (ι i) = oL p i := fun p i => by
    change oL (ext0 (ext0 p)) i.succ.succ = oL p i
    rw [ext0_oL_succ, ext0_oL_succ]
  have hext2_oL_a : ∀ p : Perm (Fin d), oL (ext2 p) a = 1 := fun p => ext0_oL_zero _
  have hext2_oL_b : ∀ p : Perm (Fin d), oL (ext2 p) b = 1 := fun p => by
    change oL (ext0 (ext0 p)) (0 : Fin (d + 1)).succ = 1
    rw [ext0_oL_succ, ext0_oL_zero]
  have hext2_fct : ∀ p : Perm (Fin d), fullCycleType (ext2 p) = fullCycleType p + {1, 1} := fun p => by
    change fullCycleType (ext0 (ext0 p)) = fullCycleType p + {1, 1}
    rw [ext0_fullCycleType, ext0_fullCycleType, add_assoc]; rfl
  have hzu_ne : z u ≠ u := by
    intro hzu
    have h1 : x (y u) = u := by
      have := congrArg (fun p : Perm (Fin d) => p u) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, hzu] at this
      exact this
    exact hsep ⟨-1, by rw [zpow_neg_one]; exact x.injective (by simp [h1])⟩
  have hxu_ne_yu : x⁻¹ u ≠ y u := fun heq => hsep ⟨-1, by simpa using heq⟩
  have hxyz_inv : ∀ i : Fin d, y (z i) = x⁻¹ i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simp only [Perm.mul_apply, Perm.one_apply] at h1
    exact x.injective (by simp [h1])
  have hxyz_eq : ∀ i : Fin d, x (y (z i)) = i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simpa [Perm.mul_apply] using h1
  -- 1. Verify `x' * y' * z' = 1` pointwise!
  have hmul' : x' * y' * z' = 1 := by
    ext v
    simp only [Perm.mul_apply, Perm.one_apply]
    by_cases hva : v = a
    · subst hva
      have hz_a : z' a = ι (z u) := by
        have hne1 : a ≠ ι u := ha_ne u
        have hne2 : a ≠ b := hab
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        have hne4 : ι (z u) ≠ a := (ha_ne _).symm
        simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2,
          swap_apply_right, hext2_ι, swap_apply_of_ne_of_ne hne3 hne4]
      have hy_zu : y' (ι (z u)) = ι (x⁻¹ u) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
          hext2_ι, hxyz_inv]
      have hx_xinv : x' (ι (x⁻¹ u)) = a := by
        have hne1 : a ≠ ι (y u) := ha_ne _
        have hne2 : a ≠ b := hab
        simp only [x', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne1 hne2, hext2_a]
      rw [hz_a, hy_zu, hx_xinv]
    · by_cases hvb : v = b
      · subst hvb
        have hz_b : z' b = ι u := by
          simp only [z', φ, Perm.mul_apply, swap_apply_right, swap_apply_left, hext2_a]
        have hy_u : y' (ι u) = ι (y u) := by
          simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
            hext2_ι]
        have hx_yu : x' (ι (y u)) = b := by
          have hne1 : ι (y u) ≠ ι (x⁻¹ u) := fun h => hxu_ne_yu (hι_inj h).symm
          have hne2 : ι (y u) ≠ a := (ha_ne _).symm
          simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_left, hext2_b]
        rw [hz_b, hy_u, hx_yu]
      · -- `v = ι i` for some `i : Fin d`
        obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
        have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
        have hv_eq : i.succ.succ = ι i := rfl
        rw [hv_eq]
        by_cases hiu : i = u
        · subst i
          have hz_u : z' (ι u) = b := by
            simp only [z', φ, Perm.mul_apply, swap_apply_left,
              swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
          have hy_b : y' b = a := by
            simp only [y', Perm.mul_apply, swap_apply_right, hext2_a]
          have hx_a : x' a = ι u := by
            have hne1 : ι (x⁻¹ u) ≠ ι (y u) := fun h => hxu_ne_yu (hι_inj h)
            have hne2 : ι (x⁻¹ u) ≠ b := (hb_ne _).symm
            simp only [x', Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2,
              hext2_ι, perm_apply_inv]
          rw [hz_u, hy_b, hx_a]
        · by_cases hzi : z i = u
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hz_i : z' (ι i) = a := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi, swap_apply_left]
            have hy_a : y' a = b := by simp only [y', Perm.mul_apply, swap_apply_left, hext2_b]
            have hx_b : x' b = ι i := by
              have hxyu : x (y u) = i := by rw [← hzi, hxyz_eq]
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne (hb_ne _) hab.symm,
                swap_apply_right, hext2_ι, hxyu]
            rw [hz_i, hy_a, hx_b]
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
            have hz_i : z' (ι i) = ι (z i) := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
                swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
            have hy_zi : y' (ι (z i)) = ι (y (z i)) := by
              simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
                hext2_ι]
            have hne_xinv : ι (y (z i)) ≠ ι (x⁻¹ u) := fun h =>
              hiu (x⁻¹.injective (by rw [← hxyz_inv i]; exact hι_inj h))
            have hne_yu : ι (y (z i)) ≠ ι (y u) := fun h =>
              hzi (y.injective (hι_inj h))
            have hx_yzi : x' (ι (y (z i))) = ι i := by
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_xinv (ha_ne _).symm,
                swap_apply_of_ne_of_ne hne_yu (hb_ne _).symm, hext2_ι, hxyz_eq]
            rw [hz_i, hy_zi, hx_yzi]
  -- 2. Verify `Transitive x' y' z'` via `y'` and `z'`!
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hyG : y' ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy_ab : y' a = b := by simp [y', hext2_b]
    have hy_ba : y' b = a := by simp [y', hext2_a]
    have hz_bu : z' b = ι u := by simp [z', φ, hext2_a]
    have hz_ub : z' (ι u) = b := by
      simp [z', φ, swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
    have hstep : ∀ i : Fin d,
        (∃ g ∈ G, g (ι i) = ι (y i)) ∧ (∃ g ∈ G, g (ι i) = ι (z i)) := by
      intro i
      refine ⟨⟨y', hyG, by
        simp [y', swap_apply_of_ne_of_ne (ha_ne i).symm (hb_ne i).symm, hext2_ι]⟩, ?_⟩
      by_cases hiu : i = u
      · subst i
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
        simp only [Perm.mul_apply, hz_ub, hy_ba]
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        simp [z', φ, swap_apply_of_ne_of_ne (ha_ne u) hab, hext2_ι,
          swap_apply_of_ne_of_ne hne3 (ha_ne _).symm]
      · by_cases hzi : z i = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hzi_a : z' (ι i) = a := by
            simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
              swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi]
          simp only [Perm.mul_apply, hzi_a, hy_ab, hz_bu, hzi]
        · refine ⟨z', hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
          simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
            swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
            swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ i : Fin d, ∃ g ∈ G, g (ι i) = ι (g0 i) := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro i; rcases hs with rfl | rfl
        · exact (hstep i).1
        · exact (hstep i).2
      | one => intro i; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro i
        rcases ih2 i with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 i) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro i
        rcases ih (f⁻¹ i) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (ι (f⁻¹ i)) = ι i := by simpa using h
        rw [← h', perm_inv_apply]
    have hreach : ∀ v : Fin (d + 2), ∃ g ∈ G, g a = v := by
      intro v
      by_cases hva : v = a
      · subst hva; exact ⟨1, G.one_mem, rfl⟩
      · by_cases hvb : v = b
        · subst hvb; exact ⟨y', hyG, hy_ab⟩
        · obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
          have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
          rcases htr_yz u i with ⟨g0, hg0, hgi⟩
          rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
          refine ⟨g * z' * y', G.mul_mem (G.mul_mem hg hzG) hyG, ?_⟩
          simp only [Perm.mul_apply, hy_ab, hz_bu, hgg, hgi]; rfl
    intro v1 v2
    rcases hreach v1 with ⟨g1, hg1, h1⟩
    rcases hreach v2 with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, G.mul_mem hg2 (G.inv_mem hg1), by simp [← h1, h2]⟩
  -- 3. Cycle structure of `x' = (ext2 x * swap (ι (y u)) b) * swap (ι (x⁻¹ u)) a`
  let x₁ := ext2 x * swap (ι (y u)) b
  have hnb1 : ¬ (ext2 x).SameCycle (ι (y u)) b := hext2_not_b x (y u)
  have hsc_xinv : x.SameCycle u (x⁻¹ u) := ⟨-1, by simp⟩
  have hx1_sc_xinv : ¬ x₁.SameCycle (ι (x⁻¹ u)) a := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [sameCycle_mul_swap_other (ext2 x) h1 h2]
    exact hext2_not_a x (x⁻¹ u)
  have hoL_x1_xinv : oL x₁ (ι (x⁻¹ u)) = oL x u := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_ι, ← oL_of_sameCycle hsc_xinv]
  have hoL_x1_a : oL x₁ a = 1 := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
    have h2 : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_a]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    have hm1 := fullCycleType_mul_swap (ext2 x) hnb1
    rw [hext2_fct, hext2_oL_ι, hext2_oL_b] at hm1
    have hm2 := fullCycleType_mul_swap x₁ hx1_sc_xinv
    rw [hoL_x1_xinv, hoL_x1_a] at hm2
    have hsum : fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1}) =
        (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by
      have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
      have hp2 : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
      have hp3 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
      have hp4 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
      have hp5 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
      rw [hp1] at hm2; rw [hp2, hp3] at hm1
      calc fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1})
          = (fullCycleType x' + ({oL x u} + {1})) + {oL x (y u)} + {1} := by rw [hp4]; abel
        _ = (fullCycleType x₁ + {oL x u + 1}) + {oL x (y u)} + {1} := by rw [hm2]
        _ = (fullCycleType x₁ + ({oL x (y u)} + {1})) + {oL x u + 1} := by abel
        _ = (fullCycleType x + ({1} + {1}) + {oL x (y u) + 1}) + {oL x u + 1} := by rw [hm1]
        _ = (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by rw [hp5]; abel
    exact add_right_cancel hsum
  -- 4. Cycle structure of `y' = ext2 y * swap a b`
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have hm := fullCycleType_mul_swap (ext2 y) (hext2_not_ab y)
    rw [hext2_fct, hext2_oL_a, hext2_oL_b] at hm
    have hcancel : fullCycleType y' + {1, 1} = (fullCycleType y + {2}) + {1, 1} := by
      calc fullCycleType y' + {1, 1}
          = fullCycleType y + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType y + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 5. Cycle structure of `z' = (φ * ext2 z * φ) * swap (ι u) b`
  let z₀ := φ * ext2 z * φ
  have hφ_inv : φ⁻¹ = φ := swap_inv _ _
  have hφ_sc : ∀ p q : Fin (d + 2), z₀.SameCycle (φ p) (φ q) ↔ (ext2 z).SameCycle p q := by
    intro p q
    have hpow : ∀ n : ℤ, z₀ ^ n = φ * (ext2 z ^ n) * φ := fun n => by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, conj_zpow, hφ_inv]
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      have h1 := congrArg φ hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, swap_apply_self, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, hn]
  have hφ_oL : ∀ p : Fin (d + 2), oL z₀ (φ p) = oL (ext2 z) p := by
    intro p; simp only [oL]
    refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢
      have hv' : z₀.SameCycle (φ p) (φ (φ v)) := by simpa [φ] using hv
      exact (hφ_sc p (φ v)).mp hv'
    · intro v1 _ v2 _ h; exact φ.injective h
    · intro q hq; refine ⟨φ q, ?_, swap_apply_self _ _ q⟩
      rw [mem_orbSet] at hq ⊢; exact (hφ_sc p q).mpr hq
  have hφ_b : φ b = b := swap_apply_of_ne_of_ne (hb_ne u) hab.symm
  have hz0_nb : ¬ z₀.SameCycle (ι u) b := by
    have h1 : ι u = φ a := (swap_apply_right (ι u) a).symm
    rw [h1, ← hφ_b, hφ_sc]; exact hext2_not_ab z
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    have hm := fullCycleType_mul_swap z₀ hz0_nb
    have hz0_fct : fullCycleType z₀ = fullCycleType z + {1, 1} := by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, fullCycleType_conj, hext2_fct]
    have hoL_z0_u : oL z₀ (ι u) = 1 := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_oL, hext2_oL_a]
    have hoL_z0_b : oL z₀ b = 1 := by rw [← hφ_b, hφ_oL, hext2_oL_b]
    rw [hz0_fct, hoL_z0_u, hoL_z0_b] at hm
    have hcancel : fullCycleType z' + {1, 1} = (fullCycleType z + {2}) + {1, 1} := by
      calc fullCycleType z' + {1, 1}
          = fullCycleType z + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType z + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 6. Detailed `SameCycle` and `oL` facts for `x'`, `y'`, `z'`
  have hx1_sc_ι : ∀ v w : Fin d, x₁.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (y u) v
    · have h1 : x₁.SameCycle (ι (y u)) (ι v) :=
        (sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (ext2 x) hnb1 _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hext2_sc x _ _).mp hbl)
        · exact absurd hbr.symm (hext2_not_b x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr (hv.trans hvw))))
    · have hna : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hv ((hext2_sc x _ _).mp h)
      have hnb : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
      rw [sameCycle_mul_swap_other (ext2 x) hna hnb, hext2_sc]
  have hx'_sc_ι : ∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (x⁻¹ u) v
    · have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
        (sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap x₁ hx1_sc_xinv _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hx1_sc_ι _ _).mp hbl)
        · have hna : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
          have hnb : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
          have h2 := (sameCycle_mul_swap_other (ext2 x) hna hnb).mp hbr
          exact absurd h2.symm (hext2_not_a x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr (hv.trans hvw))))
    · have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h => hv ((hx1_sc_ι _ _).mp h)
      have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
        have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
        have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
        exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
      rw [sameCycle_mul_swap_other x₁ hna hnb, hx1_sc_ι]
  have hx'_ua : x'.SameCycle (ι u) a := by
    have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι u) := (hx'_sc_ι _ _).mpr ⟨1, by simp⟩
    have h2 : x'.SameCycle (ι (x⁻¹ u)) a :=
      (sameCycle_mul_swap x₁ hx1_sc_xinv a).mpr (Or.inr (SameCycle.refl _ a))
    exact h1.symm.trans h2
  have hx'_yub : x'.SameCycle (ι (y u)) b := by
    have h1 : x₁.SameCycle (ι (y u)) b :=
      (sameCycle_mul_swap (ext2 x) hnb1 b).mpr (Or.inr (SameCycle.refl _ b))
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι (y u)) := fun h =>
      hsep (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι (y u)) := fun h => by
      have h2 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h3 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x (y u) ((sameCycle_mul_swap_other (ext2 x) h2 h3).mp h).symm
    exact (sameCycle_mul_swap_other x₁ hna hnb).mpr h1
  have hx'_not_ab : ¬ x'.SameCycle a b := fun h =>
    hsep ((hx'_sc_ι u (y u)).mp ((hx'_ua.trans h).trans hx'_yub.symm))
  refine ⟨hmul', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_not_ab, ?_, ?_, ?_, hx'_sc_ι,
    ?_, ?_, by simp [y', hext2_b], by simp [y', hext2_a],
    fun v => by simp [y', swap_apply_of_ne_of_ne (ha_ne v).symm (hb_ne v).symm, hext2_ι],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hsc : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
      (hx'_sc_ι _ _).mpr (hsc_xinv.symm.trans hv)
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left x₁ hx1_sc_xinv, hoL_x1_xinv, hoL_x1_a,
      oL_of_sameCycle hv]
  · intro v hv
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hsep (hsc_xinv.trans (((hx1_sc_ι _ _).mp h).trans hv.symm))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    rw [oL_mul_swap_other x₁ hna hnb]
    have hsc1 : x₁.SameCycle (ι (y u)) (ι v) := (hx1_sc_ι _ _).mpr hv
    rw [← oL_of_sameCycle hsc1, oL_mul_swap_left (ext2 x) hnb1, hext2_oL_ι, hext2_oL_b,
      oL_of_sameCycle hv]
  · intro v hnu hnyu
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hnu (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    have hna2 : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hnyu ((hext2_sc x _ _).mp h)
    have hnb2 : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
    rw [oL_mul_swap_other x₁ hna hnb, oL_mul_swap_other (ext2 x) hna2 hnb2, hext2_oL_ι]
  · rw [oL_mul_swap_left (ext2 y) (hext2_not_ab y), hext2_oL_a, hext2_oL_b]
  · exact (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) b).mpr (Or.inr (SameCycle.refl _ b))
  · intro v
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    refine ⟨by rw [oL_mul_swap_other (ext2 y) hna hnb, hext2_oL_ι], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) (ι v)).mp hsc with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    rw [sameCycle_mul_swap_other (ext2 y) hna hnb, hext2_sc]
  · have hsc : z'.SameCycle (ι u) b :=
      (sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left z₀ hz0_nb,
      show ι u = φ a from (swap_apply_right _ _).symm, ← hφ_b, hφ_oL, hφ_oL, hext2_oL_a, hext2_oL_b]
  · exact ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).symm
  · intro v
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    refine ⟨by rw [oL_mul_swap_other z₀ hna hnb, hφ_oL, hext2_oL_ι], fun hsc => ?_⟩
    have hsc' : z'.SameCycle (ι u) (φ (ι v)) :=
      ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).trans hsc
    rcases (sameCycle_mul_swap z₀ hz0_nb (φ (ι v))).mp hsc' with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    rw [sameCycle_mul_swap_other z₀ hna hnb, hφ_sc, hext2_sc]

private def HasSubState (r p d nb nc : ℕ) (F : Fin r → ℕ) (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop)
    (fa fb : Fin p → Fin r) (ew : Fin p → Fin nb) (ec : Fin p → Fin nc) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d)
    (E : Fin p → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → E k₁ ≠ E k₂) ∧
    (∀ k, fa k ≠ fb k ∧ x.SameCycle (G (fa k)) (E k) ∧ x.SameCycle (G (fb k)) (y (E k)) ∧
      y.SameCycle (W (ew k)) (E k) ∧ z.SameCycle (C (ec k)) (E k))

private lemma subState_step {r p d nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop}
    {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc}
    (h : HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec)
    (k₀ : Fin p) :
    HasSubState r p (d + 2) (nb + 1) (nc + 1)
      (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀) (F (fb k₀) + 1))
      (Fin.snoc bw 2) (Fin.snoc bc 2)
      (Fin.snoc wTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (Fin.snoc cTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (fun i j =>
        i.lastCases
          (j.lastCases True (fun j0 => j0 = ec k₀))
          (fun i0 => j.lastCases (i0 = ew k₀)
            (fun j0 => adj i0 j0 ∧ ¬ (i0 = ew k₀ ∧ j0 = ec k₀))))
      fa fb
      (Function.update (fun k => Fin.castSucc (ew k)) k₀ (Fin.last nb))
      (fun k => Fin.castSucc (ec k)) := by
  rcases h with ⟨x, y, z, G, W, C, E, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    hwt, hct, hadj, hE_inj, hE_prop⟩
  rcases hE_prop k₀ with ⟨hfab0, hGfa0, hGfb0, hW0, hC0⟩
  have hsep : ¬ x.SameCycle (E k₀) (y (E k₀)) := fun hc =>
    hGd (fa k₀) (fb k₀) hfab0 ((hGfa0.trans hc).trans hGfb0.symm)
  rcases subdivide_edge_perm hxyz htr (E k₀) hsep with
    ⟨hxyz', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_nab,
      hx'_oL1, hx'_oL2, hx'_oL0, hx'_sc,
      hy'_oLa, hy'_ab, hy'_a, hy'_b, hy'_ι, hy'_oLι, hy'_sc,
      hz'_oLb, hz'_bu, hz'_oLφ, hz'_sc⟩
  let a : Fin (d + 2) := 0
  let b : Fin (d + 2) := 1
  let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
  let φ : Perm (Fin (d + 2)) := swap (ι (E k₀)) a
  let x' : Perm (Fin (d + 2)) := ext0 (ext0 x) * swap (ι (y (E k₀))) b * swap (ι (x⁻¹ (E k₀))) a
  let y' : Perm (Fin (d + 2)) := ext0 (ext0 y) * swap a b
  let z' : Perm (Fin (d + 2)) := φ * ext0 (ext0 z) * φ * swap (ι (E k₀)) b
  let G' : Fin r → Fin (d + 2) := fun t => ι (G t)
  let W' : Fin (nb + 1) → Fin (d + 2) := Fin.snoc (fun i => ι (W i)) a
  let C' : Fin (nc + 1) → Fin (d + 2) := Fin.snoc (fun j => φ (ι (C j))) b
  let E' : Fin p → Fin (d + 2) := Function.update (fun k => ι (E k)) k₀ a
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
        (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) := by
    have hoL1 : oL x (E k₀) = F (fa k₀) := by rw [← oL_of_sameCycle hGfa0, hG]
    have hoL2 : oL x (y (E k₀)) = F (fb k₀) := by rw [← oL_of_sameCycle hGfb0, hG]
    rw [hoL1, hoL2, hfx] at hfx'
    have hupd1 := ofFn_update_add_one F (fa k₀)
    have hupd2 := ofFn_update_add_one (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀)
    rw [Function.update_of_ne hfab0.symm] at hupd2
    have h1 : fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)}) =
        (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
          (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + ({F (fa k₀)} + {F (fb k₀)}) := by
      have hp1 : ({F (fa k₀), F (fb k₀)} : Multiset ℕ) = {F (fa k₀)} + {F (fb k₀)} := rfl
      have hp2 : ({F (fa k₀) + 1, F (fb k₀) + 1} : Multiset ℕ) = {F (fa k₀) + 1} + {F (fb k₀) + 1} := rfl
      rw [hp1, hp2] at hfx'
      calc fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)})
          = (List.ofFn F : Multiset ℕ) + ({F (fa k₀) + 1} + {F (fb k₀) + 1}) := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F (fa k₀) + 1}) + {F (fb k₀) + 1} := by abel
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) + {F (fa k₀)}) +
            {F (fb k₀) + 1} := by rw [← hupd1]
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) +
            {F (fb k₀) + 1}) + {F (fa k₀)} := by abel
        _ = ((List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
            (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + {F (fb k₀)}) + {F (fa k₀)} := by rw [← hupd2]
        _ = _ := by abel
    exact add_right_cancel h1
  have hfy_new : fullCycleType y' = (List.ofFn (Fin.snoc bw 2) : Multiset ℕ) := by
    rw [hfy', hfy, ofFn_snoc_multiset]
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 2) : Multiset ℕ) := by
    rw [hfz', hfz, ofFn_snoc_multiset]
  refine ⟨x', y', z', G', W', C', E', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases htb : t = fb k₀
    · subst htb; simp only [Function.update_self]
      rw [hx'_oL2 (G (fb k₀)) hGfb0.symm, hG (fb k₀)]
    · rw [Function.update_of_ne htb]
      by_cases hta : t = fa k₀
      · subst hta; simp only [Function.update_self]
        rw [hx'_oL1 (G (fa k₀)) hGfa0.symm, hG (fa k₀)]
      · rw [Function.update_of_ne hta]
        rw [hx'_oL0 (G t) (fun hc => hGd (fa k₀) t (Ne.symm hta) (hGfa0.trans hc))
          (fun hc => hGd (fb k₀) t (Ne.symm htb) (hGfb0.trans hc)), hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_sc _ _).mp hsc)
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [W', Fin.snoc_last]; exact hy'_oLa
    | cast i0 => simp only [W', Fin.snoc_castSucc]; rw [(hy'_oLι (W i0)).1, hW i0]
  · intro i₁ i₂
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W j0)).2 hsc
    | cast i0 =>
      induction i₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [W', Fin.snoc_castSucc] at hsc
        exact hWd i0 j0 (fun hc => hne (by rw [hc])) ((hy'_sc _ _).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hz'_oLb
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz'_oLφ (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C j0)).2 hsc
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) ((hz'_sc _ _).mp hsc)
  · -- `wTouch'`
    intro i t
    induction i using Fin.lastCases with
    | last =>
      simp only [W', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, hy'_ab, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨a, SameCycle.refl _ _, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
    | cast i0 =>
      simp only [W', Fin.snoc_castSucc]
      intro hit
      rcases hwt i0 t hit with ⟨e, hWe, hge⟩
      exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
  · -- `cTouch'`
    intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, SameCycle.refl _ _, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨ι (E k₀), hz'_bu, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfb0⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc]
      intro hjt
      rcases hct j0 t hjt with ⟨e, hCe, hge⟩
      by_cases he0 : e = E k₀
      · subst he0
        have ht_eq : t = fb k₀ := by
          by_contra hne; exact hGd (fb k₀) t (Ne.symm hne) (hGfb0.trans hge.symm)
        subst ht_eq
        refine ⟨a, ?_, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
        have h1 : a = φ (ι (E k₀)) := (swap_apply_left _ _).symm
        rw [h1]; exact (hz'_sc _ _).mpr hCe
      · have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        refine ⟨ι e, ?_, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
        rw [← hφe]; exact (hz'_sc _ _).mpr hCe
  · -- `adj'`
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => intro _; simp only [W', C', Fin.snoc_last]; exact ⟨b, hy'_ab, SameCycle.refl _ _⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        refine ⟨a, SameCycle.refl _ _, ?_⟩
        rw [show a = φ (ι (E k₀)) from (swap_apply_left _ _).symm]
        exact (hz'_sc _ _).mpr hC0
    | cast i0 =>
      induction j using Fin.lastCases with
      | last =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        exact ⟨ι (E k₀), (hy'_sc _ _).mpr hW0, hz'_bu⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
        rintro ⟨hij, hnot⟩
        rcases hadj i0 j0 hij with ⟨e, hWe, hCe⟩
        have he0 : e ≠ E k₀ := by
          rintro rfl
          apply hnot
          refine ⟨?_, ?_⟩
          · by_contra hne; exact hWd i0 (ew k₀) hne (hWe.trans hW0.symm)
          · by_contra hne; exact hCd j0 (ec k₀) hne (hCe.trans hC0.symm)
        have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [← hφe]; exact (hz'_sc _ _).mpr hCe⟩
  · -- `E'` injective
    intro k₁ k₂ hne
    by_cases h1 : k₁ = k₀
    · subst h1; simp only [E', Function.update_self, Function.update_of_ne hne.symm]
      exact (Fin.succ_ne_zero _).symm
    · by_cases h2 : k₂ = k₀
      · subst h2; simp only [E', Function.update_self, Function.update_of_ne h1]
        exact Fin.succ_ne_zero _
      · simp only [E', Function.update_of_ne h1, Function.update_of_ne h2]
        intro hc; exact hE_inj k₁ k₂ hne (Fin.succ_injective _ (Fin.succ_injective _ hc))
  · -- `E'` properties
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [E', W', C', Function.update_self, Fin.snoc_last, Fin.snoc_castSucc]
      refine ⟨hfab0, ((hx'_sc _ _).mpr hGfa0).trans hx'_ua,
        by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub,
        SameCycle.refl _ _, ?_⟩
      rw [show a = φ (ι (E k)) from (swap_apply_left _ _).symm]
      exact (hz'_sc _ _).mpr hC0
    · simp only [E', W', C', Function.update_of_ne hk, Fin.snoc_castSucc]
      rcases hE_prop k with ⟨hfabk, hGfak, hGfbk, hWk, hCk⟩
      have he_ne : E k ≠ E k₀ := hE_inj k k₀ hk
      have hφk : φ (ι (E k)) = ι (E k) :=
        swap_apply_of_ne_of_ne (fun hc => he_ne (Fin.succ_injective _ (Fin.succ_injective _ hc)))
          (Fin.succ_ne_zero _)
      refine ⟨hfabk, (hx'_sc _ _).mpr hGfak,
        by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfbk,
        (hy'_sc _ _).mpr hWk, by rw [← hφk]; exact (hz'_sc _ _).mpr hCk⟩

private lemma subState_ThetaWB111 :
    HasSubState 3 3 3 1 1 ![1, 1, 1] ![3] ![3]
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      ![0, 1, 2] ![1, 2, 0] ![0, 0, 0] ![0, 0, 0] := by
  let x : Perm (Fin 3) := 1
  let y : Perm (Fin 3) := swap 0 1 * swap 1 2
  let z : Perm (Fin 3) := y⁻¹
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![0, 1, 2], ![0], ![0], ![0, 1, 2], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 3, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 3))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨y ^ 2, Subgroup.pow_mem _ hy 2, by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩
    rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i; decide
  · intro i₁ i₂ hne; exact absurd (Subsingleton.elim i₁ i₂) hne
  · intro j; fin_cases j; decide
  · intro j₁ j₂ hne; exact absurd (Subsingleton.elim j₁ j₂) hne
  · decide
  · decide
  · intro i t _; fin_cases i; fin_cases t
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  · intro j t _; fin_cases j; fin_cases t
    · exact ⟨2, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
  · intro i j _; fin_cases i; fin_cases j; exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  · intro k; fin_cases k
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩

private lemma subState_iter (n : ℕ) :
    ∀ {r p d nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop}
      {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc},
      HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec →
      ∀ (k₀ : Fin p),
      ∃ (adj' : Fin (nb + n) → Fin (nc + n) → Prop) (ew' : Fin p → Fin (nb + n)),
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → ¬ (i = ew k₀ ∧ j = ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) i) (Fin.castLE (Nat.le_add_right nc n) j)) ∧
        (n = 0 → adj (ew k₀) (ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀))
               (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (∀ m (hm : m < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m, by omega⟩) ∧
        (∀ m (hm : m + 1 < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m + 1, by omega⟩) ∧
        (∀ hn : 0 < n,
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ⟨nc, by omega⟩ ∧
          adj' ⟨nb + n - 1, by omega⟩ (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (n = 0 → ew' k₀ = Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ∧
        (∀ hn : 0 < n, ew' k₀ = ⟨nb + n - 1, by omega⟩) ∧
        (∀ k, k ≠ k₀ → ew' k = Fin.castLE (Nat.le_add_right nb n) (ew k)) ∧
        HasSubState r p (d + 2 * n) (nb + n) (nc + n)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
          (fun i => if h : i.val < nb then bw ⟨i.val, h⟩ else 2)
          (fun j => if h : j.val < nc then bc ⟨j.val, h⟩ else 2)
          (fun i t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          (fun j t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          adj' fa fb ew' (fun k => Fin.castLE (Nat.le_add_right nc n) (ec k)) := by
  induction n with
  | zero =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    refine ⟨adj, ew, fun i j hij _ => hij, fun _ h0 => h0,
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun h0 => absurd h0 (Nat.lt_irrefl 0),
      fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ _ => rfl, ?_⟩
    have hbw : (fun i : Fin nb => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) = bw := by
      funext i; simp [i.isLt]
    have hbc : (fun j : Fin nc => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) = bc := by
      funext j; simp [j.isLt]
    have hwt : (fun (i : Fin nb) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = wTouch := by
      funext i t; simp [i.isLt]
    have hct : (fun (j : Fin nc) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = cTouch := by
      funext j t; simp [j.isLt]
    simpa [Function.update_eq_self, hbw, hbc, hwt, hct] using h
  | succ n ih =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    rcases ih h k₀ with ⟨adj₁, ew₁, hadj_old, hadj_0, hadj_diag, hadj_next, hadj_ends,
      hew1_0, hew1_pos, hew_ne, hst₁⟩
    have hstep := subState_step hst₁ k₀
    rcases hst₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE_prop⟩
    have hfab0 : fa k₀ ≠ fb k₀ := (hE_prop k₀).1
    have hF_eq :
        Function.update
          (Function.update
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
            (fa k₀)
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fa k₀) + 1))
          (fb k₀)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fb k₀) + 1) =
        Function.update (Function.update F (fa k₀) (F (fa k₀) + (n + 1))) (fb k₀) (F (fb k₀) + (n + 1)) := by
      funext t
      by_cases htb : t = fb k₀
      · subst htb; simp [Function.update_self, add_assoc]
      · by_cases hta : t = fa k₀
        · subst hta; simp [Function.update_of_ne hfab0, Function.update_self, add_assoc]
        · simp [Function.update_of_ne htb, Function.update_of_ne hta]
    have hbw_eq : Fin.snoc (fun i : Fin (nb + n) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) 2 =
        (fun i : Fin (nb + (n + 1)) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hbc_eq : Fin.snoc (fun j : Fin (nc + n) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) 2 =
        (fun j : Fin (nc + (n + 1)) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hwt_eq : Fin.snoc (fun (i : Fin (nb + n)) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (i : Fin (nb + (n + 1))) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext i t
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hct_eq : Fin.snoc (fun (j : Fin (nc + n)) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (j : Fin (nc + (n + 1))) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext j t
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hec_eq : (fun k => Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k))) =
        (fun k => Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k)) := by
      funext k; exact Fin.ext rfl
    let adj₂ : Fin (nb + n + 1) → Fin (nc + n + 1) → Prop := fun i j =>
      i.lastCases
        (j.lastCases True (fun j0 => j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀)))
        (fun i0 => j.lastCases (i0 = ew₁ k₀)
          (fun j0 => adj₁ i0 j0 ∧ ¬ (i0 = ew₁ k₀ ∧ j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀))))
    let ew₂ : Fin p → Fin (nb + n + 1) :=
      Function.update (fun k => Fin.castSucc (ew₁ k)) k₀ (Fin.last (nb + n))
    rw [hF_eq, hbw_eq, hbc_eq, hwt_eq, hct_eq, hec_eq] at hstep
    have hd_eq : d + 2 * n + 2 = d + 2 * (n + 1) := by omega
    refine ⟨adj₂, ew₂, ?_, fun h0 => absurd h0 (Nat.succ_ne_zero n), ?_, ?_, ?_,
      fun h0 => absurd h0 (Nat.succ_ne_zero n),
      fun _ => by simp only [ew₂, Function.update_self]; exact Fin.ext (by simp),
      fun k hk => by simp only [ew₂, Function.update_of_ne hk, hew_ne k hk]; exact Fin.ext rfl,
      hd_eq ▸ hstep⟩
    · intro i j hij hnot
      have hcast_i : (Fin.castLE (Nat.le_add_right nb (n + 1)) i : Fin (nb + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) i) := Fin.ext rfl
      have hcast_j : (Fin.castLE (Nat.le_add_right nc (n + 1)) j : Fin (nc + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) j) := Fin.ext rfl
      change adj₂ _ _
      rw [hcast_i, hcast_j]
      simp only [adj₂, Fin.lastCases_castSucc]
      refine ⟨hadj_old i j hij hnot, ?_⟩
      rintro ⟨hi_eq, hj_eq⟩
      apply hnot
      refine ⟨?_, Fin.castLE_injective _ hj_eq⟩
      by_cases hn0 : n = 0
      · rw [hew1_0 hn0] at hi_eq; exact Fin.castLE_injective _ hi_eq
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [hew1_pos hpos] at hi_eq
        have hval := congrArg Fin.val hi_eq; dsimp at hval; have := i.isLt; omega
    · intro m hm
      by_cases hmn : m = n
      · subst hmn
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + m + 1)) = Fin.last (nb + m) := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + m + 1)) = Fin.last (nc + m) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last]
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_diag m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro m hm
      by_cases hmn : m + 1 = n
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.last (nc + n) := Fin.ext (by dsimp; omega)
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hew1_pos (by omega)]; exact Fin.ext (by dsimp; omega)
      · have hm_lt : m + 1 < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m + 1, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_next m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro _
      refine ⟨?_, ?_⟩
      · by_cases hn0 : n = 0
        · subst hn0
          have hi : (Fin.castLE (Nat.le_add_right nb 1) (ew k₀) : Fin (nb + 0 + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb 0) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + 0 + 1)) = Fin.last (nc + 0) := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact (hew1_0 rfl).symm
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
          have hi : (Fin.castLE (Nat.le_add_right nb (n + 1)) (ew k₀) : Fin (nb + n + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc, by omega⟩ := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
          refine ⟨(hadj_ends hpos).1, ?_⟩
          rintro ⟨_, hj_eq⟩
          have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
      · have hi : (⟨nb + (n + 1) - 1, by omega⟩ : Fin (nb + n + 1)) = Fin.last (nb + n) := Fin.ext rfl
        have hj : (Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k₀) : Fin (nc + n + 1)) =
            Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k₀)) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last, Fin.lastCases_castSucc]

private lemma thetaWB_facesState_raw {l₁ l₂ l₃ M : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (hM_eq : M = 1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) :
    ∃ adj : Fin M → Fin M → Prop,
      (∀ i : Fin M, 1 ≤ i.val → adj i i) ∧
      ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) → adj ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₁, adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ adj ⟨l₁ - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₂, adj ⟨0, by omega⟩ ⟨l₁, by omega⟩ ∧ adj ⟨l₁ + l₂ - 2, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₃, adj ⟨0, by omega⟩ ⟨l₁ + l₂ - 1, by omega⟩ ∧ adj ⟨M - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₁ - 1), adj ⟨1 + m, by omega⟩ ⟨1 + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₂ - 1), adj ⟨l₁ + m, by omega⟩ ⟨l₁ + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₃ - 1), adj ⟨l₁ + l₂ - 1 + m, by omega⟩ ⟨l₁ + l₂ - 1 + m + 1, by omega⟩) ∧
      HasFacesState 3 (2 * M + 1) 0 M M
        ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
        (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
        (fun i t => i.val = 0 ∨
          (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
        (fun j t => j.val = 0 ∨
          (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
        adj 0 0 := by
  subst hM_eq
  rcases subState_iter (l₁ - 1) subState_ThetaWB111 (0 : Fin 3) with
    ⟨adj1, ew1, _, _, hadj1_diag, hadj1_next, hadj1_ends, hew1_0, _, hew1_ne, hst1⟩
  rcases subState_iter (l₂ - 1) hst1 (1 : Fin 3) with
    ⟨adj2, ew2, hadj2_old, _, hadj2_diag, hadj2_next, hadj2_ends, hew2_0, _, hew2_ne, hst2⟩
  rcases subState_iter (l₃ - 1) hst2 (2 : Fin 3) with
    ⟨adj3, ew3, hadj3_old, _, hadj3_diag, hadj3_next, hadj3_ends, hew3_0, _, hew3_ne, hst3⟩
  have hew1_1 : ew1 1 = Fin.castLE (Nat.le_add_right 1 (l₁ - 1)) 0 := hew1_ne 1 (by decide)
  have hew1_2 : ew1 2 = Fin.castLE (Nat.le_add_right 1 (l₁ - 1)) 0 := hew1_ne 2 (by decide)
  have hew2_2 : ew2 2 = Fin.castLE (Nat.le_add_right _ (l₂ - 1)) (ew1 2) := hew2_ne 2 (by decide)
  have hbw : (fun i : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) =>
      if h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1) then
        if h2 : i.val < 1 + (l₁ - 1) then
          if h1 : i.val < 1 then (![3] : Fin 1 → ℕ) ⟨i.val, h1⟩ else 2
        else 2
      else 2) = fun i => if i.val = 0 then 3 else 2 := by
    funext i; by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]; split_ifs <;> first | rfl | omega
  have h1_to_3 : ∀ (i j : Fin (1 + (l₁ - 1))), adj1 i j → ¬ (i.val = 0 ∧ j.val = 0) →
      adj3 (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) i))
           (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) j)) := by
    intro i j hij hnot
    have h2 : adj2 (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) i)
                   (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) j) :=
      hadj2_old i j hij (fun ⟨hi, hj⟩ => hnot ⟨by rw [hi, hew1_1]; rfl, by rw [hj]; rfl⟩)
    exact hadj3_old _ _ h2 (fun ⟨hi, hj⟩ =>
      hnot ⟨by have h := congrArg Fin.val hi; simpa [hew2_2, hew1_2] using h,
            by have h := congrArg Fin.val hj; simpa using h⟩)
  have h2_to_3 : ∀ (i j : Fin (1 + (l₁ - 1) + (l₂ - 1))), adj2 i j → ¬ (i.val = 0 ∧ j.val = 0) →
      adj3 (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) i)
           (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) j) := by
    intro i j hij hnot
    exact hadj3_old i j hij (fun ⟨hi, hj⟩ =>
      hnot ⟨by rw [hi, hew2_2, hew1_2]; rfl, by rw [hj]; rfl⟩)
  let adj_full : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) →
      Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) → Prop :=
    fun i j => adj3 i j ∨ ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) ∧ i.val = 0 ∧ j.val = 0)
  have hfs_full : HasFacesState 3 (3 + 2 * (l₁ - 1) + 2 * (l₂ - 1) + 2 * (l₃ - 1)) 0
      (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))
      ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
      (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
      (fun i t => i.val = 0 ∨
        (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨
        (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj_full 0 0 := by
    rcases hst3 with ⟨x, y, z, G, W, C, E, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
      hwt, hct, hadj, _, hE_prop⟩
    rw [hbw] at hW hC hfy hfz
    have htouch_imp : ∀ (i : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))) (t : Fin 3),
        (i.val = 0 ∨ (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0))) →
        (if h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1) then
          if h2 : i.val < 1 + (l₁ - 1) then
            if h1 : i.val < 1 then True else (t = 0 ∨ t = 1)
          else (t = 1 ∨ t = 2)
        else (t = 2 ∨ t = 0)) := by
      intro i t ht
      by_cases h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1)
      · rw [dif_pos h3]
        by_cases h2 : i.val < 1 + (l₁ - 1)
        · rw [dif_pos h2]
          by_cases h1 : i.val < 1
          · rw [dif_pos h1]; trivial
          · rw [dif_neg h1]
            rcases ht with h0 | ⟨_, h01⟩ | ⟨hge, _, _⟩ | ⟨hge, _⟩
            · omega
            · fin_cases t <;> simp at h01 ⊢
            · omega
            · omega
        · rw [dif_neg h2]
          rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, _, h12⟩ | ⟨hge, _⟩
          · omega
          · omega
          · fin_cases t <;> simp at h12 ⊢
          · omega
      · rw [dif_neg h3]
        rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h20⟩
        · omega
        · omega
        · omega
        · fin_cases t <;> simp at h20 ⊢
    refine ⟨x, y, z, G, W, C, hxyz, htr,
      by rw [hfx, Multiset.replicate_zero, add_zero]; congr 2; funext t; fin_cases t <;> simp <;> omega,
      fun t => by rw [hG t]; fin_cases t <;> simp <;> omega,
      hGd, hW, hWd, hC, hCd,
      by simpa using hfy, by simpa using hfz,
      fun i t ht => hwt i t (htouch_imp i t ht),
      fun j t ht => hct j t (htouch_imp j t ht), ?_⟩
    intro i j hij
    rcases hij with h3 | ⟨hor, hi0, hj0⟩
    · exact hadj i j h3
    · have h0lt : 0 < 1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1) := by clear * -; omega
      have hi_eq : i = ⟨0, h0lt⟩ := Fin.ext hi0
      have hj_eq : j = ⟨0, h0lt⟩ := Fin.ext hj0
      subst hi_eq hj_eq
      rcases hor with hl1_1 | hl2_1 | hl3_1
      · have h0 : ew3 0 = ⟨0, h0lt⟩ := by
          rw [hew3_ne 0 (by decide), hew2_ne 0 (by decide), hew1_0 (by omega)]; rfl
        have hE0 := hE_prop 0
        rw [h0] at hE0
        exact ⟨E 0, hE0.2.2.2.1, hE0.2.2.2.2⟩
      · have h0 : ew3 1 = ⟨0, h0lt⟩ := by
          rw [hew3_ne 1 (by decide), hew2_0 (by omega), hew1_1]; rfl
        have hE1 := hE_prop 1
        rw [h0] at hE1
        exact ⟨E 1, hE1.2.2.2.1, hE1.2.2.2.2⟩
      · have h0 : ew3 2 = ⟨0, h0lt⟩ := by
          rw [hew3_0 (by omega), hew2_2, hew1_2]; rfl
        have hE2 := hE_prop 2
        rw [h0] at hE2
        exact ⟨E 2, hE2.2.2.2.1, hE2.2.2.2.2⟩
  have hd_eq : 3 + 2 * (l₁ - 1) + 2 * (l₂ - 1) + 2 * (l₃ - 1) =
      2 * (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) + 1 := by omega
  have hfs_cast := facesState_cast hd_eq hfs_full
  refine ⟨adj_full, ?_, fun hor => Or.inr ⟨hor, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, hfs_cast⟩
  · -- Diagonal `(i, i)` for `1 ≤ i.val`
    intro i hi1
    by_cases h1 : i.val < 1 + (l₁ - 1)
    · left
      have hdiag := hadj1_diag (i.val - 1) (by omega)
      have hconv := h1_to_3 ⟨1 + (i.val - 1), by omega⟩ ⟨1 + (i.val - 1), by omega⟩ hdiag (by dsimp; omega)
      have heq : Fin.castLE (Nat.le_add_right _ (l₃ - 1))
          (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) ⟨1 + (i.val - 1), by omega⟩) = i :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at hconv
    · by_cases h2 : i.val < 1 + (l₁ - 1) + (l₂ - 1)
      · left
        have hdiag := hadj2_diag (i.val - (1 + (l₁ - 1))) (by omega)
        have hconv := h2_to_3 ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩
          ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩ hdiag (by dsimp; omega)
        have heq : Fin.castLE (Nat.le_add_right _ (l₃ - 1))
            ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩ = i :=
          Fin.ext (by dsimp; omega)
        rwa [heq] at hconv
      · left
        have hdiag := hadj3_diag (i.val - (1 + (l₁ - 1) + (l₂ - 1))) (by omega)
        have heq : (⟨1 + (l₁ - 1) + (l₂ - 1) + (i.val - (1 + (l₁ - 1) + (l₂ - 1))), by omega⟩ :
            Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))) = i := Fin.ext (by dsimp; omega)
        rwa [heq] at hdiag
  · -- Path 0 endpoints (`2 ≤ l₁`)
    intro hl1_2
    rcases hadj1_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have h := h1_to_3 _ _ hstart (by dsimp; omega)
      convert h using 1 <;> exact Fin.ext (by simp)
    · have h := h1_to_3 _ _ hend (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by simp)
  · -- Path 1 endpoints (`2 ≤ l₂`)
    intro hl2_2
    rcases hadj2_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have h := h2_to_3 _ _ hstart (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by simp [hew1_1])
      · exact Fin.ext (by dsimp; omega)
    · have h := h2_to_3 _ _ hend (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by simp)
  · -- Path 2 endpoints (`2 ≤ l₃`)
    intro hl3_2
    rcases hadj3_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · convert hstart using 1
      · exact Fin.ext (by simp [hew2_2, hew1_2])
      · exact Fin.ext (by dsimp; omega)
    · convert hend using 1
      exact Fin.ext (by simp)
  · -- Path 0 next edges
    intro m hm; left
    have h := h1_to_3 _ _ (hadj1_next m hm) (by dsimp; omega)
    convert h using 1 <;> exact Fin.ext rfl
  · -- Path 1 next edges
    intro m hm; left
    have h := h2_to_3 _ _ (hadj2_next m hm) (by dsimp; omega)
    convert h using 1 <;> exact Fin.ext (by dsimp; omega)
  · -- Path 2 next edges
    intro m hm; left
    have h := hadj3_next m hm
    convert h using 1 <;> exact Fin.ext (by dsimp; omega)

private lemma thetaWB_facesState {l₁ l₂ l₃ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) :
    let M := l₁ + l₂ + l₃ - 2
    ∃ adj : Fin M → Fin M → Prop,
      (∀ i : Fin M, 1 ≤ i.val → adj i i) ∧
      ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) → adj ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₁, adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ adj ⟨l₁ - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₂, adj ⟨0, by omega⟩ ⟨l₁, by omega⟩ ∧ adj ⟨l₁ + l₂ - 2, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₃, adj ⟨0, by omega⟩ ⟨l₁ + l₂ - 1, by omega⟩ ∧ adj ⟨M - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₁ - 1), adj ⟨1 + m, by omega⟩ ⟨1 + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₂ - 1), adj ⟨l₁ + m, by omega⟩ ⟨l₁ + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₃ - 1), adj ⟨l₁ + l₂ - 1 + m, by omega⟩ ⟨l₁ + l₂ - 1 + m + 1, by omega⟩) ∧
      HasFacesState 3 (2 * M + 1) 0 M M
        ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
        (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
        (fun i t => i.val = 0 ∨
          (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
        (fun j t => j.val = 0 ∨
          (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
        adj 0 0 :=
  thetaWB_facesState_raw hl₁ hl₂ hl₃ (by omega)

private lemma hall3_split {P1 P2 P3 S0 D0 D1 D2 : ℕ}
    (hsum : P1 + P2 + P3 + S0 = D0 + D1 + D2)
    (h1 : P1 ≤ D0 + D2) (h2 : P2 ≤ D0 + D1) (h3 : P3 ≤ D1 + D2) :
    ∃ x10 x20 x31 s0 s1 s2 : ℕ,
      x10 ≤ P1 ∧ x20 ≤ P2 ∧ x31 ≤ P3 ∧
      s0 + s1 + s2 = S0 ∧
      x10 + x20 + s0 = D0 ∧
      (P2 - x20) + x31 + s1 = D1 ∧
      (P1 - x10) + (P3 - x31) + s2 = D2 := by
  let x10 := min (min P1 D0) (D0 + D1 - P2)
  have hx10_le1 : x10 ≤ P1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hx10_leD0 : x10 ≤ D0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hx10_leP2 : x10 ≤ D0 + D1 - P2 := min_le_right _ _
  have hx10_ge1 : P1 ≤ D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  have hx10_ge2 : P1 + P3 ≤ D1 + D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  let x20 := min P2 (D0 - x10)
  have hx20_le2 : x20 ≤ P2 := min_le_left _ _
  have hx20_leD0 : x20 ≤ D0 - x10 := min_le_right _ _
  let x31 := P1 + P3 - D2 - x10
  have hx31_le3 : x31 ≤ P3 := by clear * - hx10_ge1; omega
  have hP2_x20 : P2 - x20 + x31 ≤ D1 := by
    have : x20 = P2 ∨ x20 = D0 - x10 := min_choice P2 (D0 - x10)
    clear * - this hsum h1 h2 h3 hx10_le1 hx10_leD0 hx10_leP2 hx10_ge1 hx10_ge2; omega
  refine ⟨x10, x20, x31,
    D0 - (x10 + x20), D1 - ((P2 - x20) + x31), D2 - ((P1 - x10) + (P3 - x31)),
    hx10_le1, hx20_le2, hx31_le3, ?_, ?_, ?_, ?_⟩
  · clear * - hsum hx10_le1 hx10_leD0 hx20_le2 hx20_leD0 hx31_le3 hP2_x20 hx10_ge1; omega
  · clear * - hx10_leD0 hx20_leD0; omega
  · clear * - hP2_x20; omega
  · clear * - hx10_le1 hx31_le3 hx10_ge1; omega

private lemma ofFn_three_add (F : Fin 3 → ℕ) (a b c : ℕ) (M : Multiset ℕ)
    (h0 : F 0 = a) (h1 : F 1 = b) (h2 : F 2 = c) :
    (List.ofFn F : Multiset ℕ) + M = a ::ₘ b ::ₘ c ::ₘ M := by
  have hL : List.ofFn F = [a, b, c] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 rfl))
  rw [hL, multiset_coe_cons_eq, multiset_coe_cons_eq, multiset_coe_cons_eq, Multiset.coe_nil,
    Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

private lemma tail_of_grow_pre {n0 n1 : ℕ} (hn : n0 ≤ n1) {f0 : Fin n0 → ℕ} {f1 : Fin n1 → ℕ}
    {M : Multiset ℕ} (hpre : ∀ i : Fin n0, f1 (Fin.castLE hn i) = f0 i)
    (hms : (List.ofFn f1 : Multiset ℕ) = (List.ofFn f0 : Multiset ℕ) + M) :
    (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) = M := by
  have hsplit : (List.ofFn f1 : Multiset ℕ) =
      (List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) : Multiset ℕ) +
      (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) := by
    have hL : List.ofFn f1 =
        List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) ++
        List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        by_cases hk : k < n0
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1; exact Fin.ext (by simp; omega)
    rw [hL, Multiset.coe_add]
  have hfun : (fun i : Fin n0 => f1 (Fin.castLE hn i)) = f0 := funext hpre
  rw [hfun] at hsplit
  exact add_left_cancel (hsplit.symm.trans hms)

private lemma facesState_add_digons_mat {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (dg : Fin nb → Fin nc → ℕ)
    (hdg : ∀ i j, 0 < dg i j → adj i j) :
    HasFacesState r (d + ∑ i, ∑ j, dg i j) (s + ∑ i, ∑ j, dg i j) nb nc F
      (fun i => bw i + ∑ j, dg i j) (fun j => bc j + ∑ i, dg i j)
      wTouch cTouch adj b_ext c_ext := by
  suffices hgen : ∀ (n : ℕ) (dg : Fin nb → Fin nc → ℕ),
      (∑ i, ∑ j, dg i j) = n → (∀ i j, 0 < dg i j → adj i j) →
      HasFacesState r (d + n) (s + n) nb nc F
        (fun i => bw i + ∑ j, dg i j) (fun j => bc j + ∑ i, dg i j)
        wTouch cTouch adj b_ext c_ext by
    exact hgen (∑ i, ∑ j, dg i j) dg rfl hdg
  intro n
  induction n with
  | zero =>
    intro dg hsum _
    have h0 : ∀ i j, dg i j = 0 := fun i j => by
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
    exact facesState_congr (by omega) rfl (by funext i; simp [h0]) (by funext j; simp [h0])
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h
  | succ n ih =>
    intro dg hsum hdg'
    have hne_i : ∃ i : Fin nb, 0 < ∑ j, dg i j := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, ∑ j, dg i j = 0 :=
        Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hne_i with ⟨i₀, hi₀⟩
    have hne_j : ∃ j : Fin nc, 0 < dg i₀ j := by
      by_contra hall; push Not at hall
      have h0 : ∑ j, dg i₀ j = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
      omega
    rcases hne_j with ⟨j₀, hj₀⟩
    let dg' : Fin nb → Fin nc → ℕ := fun i j => if i = i₀ ∧ j = j₀ then dg i j - 1 else dg i j
    have hdg'_le : ∀ i j, dg' i j ≤ dg i j := fun i j => by dsimp only [dg']; split_ifs <;> omega
    have hrow : ∀ i, (∑ j, dg' i j) + (if i = i₀ then 1 else 0) = ∑ j, dg i j := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have hs1 := Finset.add_sum_erase Finset.univ (fun j => dg' i j) (Finset.mem_univ j₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun j => dg i j) (Finset.mem_univ j₀)
        have her : ∑ j ∈ Finset.univ.erase j₀, dg' i j = ∑ j ∈ Finset.univ.erase j₀, dg i j :=
          Finset.sum_congr rfl (fun j hj => by simp [dg', (Finset.mem_erase.mp hj).1])
        have hv : dg' i j₀ = dg i j₀ - 1 := by simp [dg']
        simp only [↓reduceIte]; omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun j _ => by simp [dg', hi])
    have hcol : ∀ j, (∑ i, dg' i j) + (if j = j₀ then 1 else 0) = ∑ i, dg i j := fun j => by
      by_cases hj : j = j₀
      · subst hj
        have hs1 := Finset.add_sum_erase Finset.univ (fun i => dg' i j) (Finset.mem_univ i₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun i => dg i j) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, dg' i j = ∑ i ∈ Finset.univ.erase i₀, dg i j :=
          Finset.sum_congr rfl (fun i hi => by simp [dg', (Finset.mem_erase.mp hi).1])
        have hv : dg' i₀ j = dg i₀ j - 1 := by simp [dg']
        simp only [↓reduceIte]; omega
      · simp only [hj, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun i _ => by simp [dg', hj])
    have htot : ∑ i, ∑ j, dg' i j = n := by
      have h1 : (∑ i, ∑ j, dg' i j) + ∑ i : Fin nb, (if i = i₀ then 1 else 0) =
          ∑ i, ∑ j, dg i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hrow i)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      omega
    have hprev := ih dg' htot (fun i j hij => hdg' i j (lt_of_lt_of_le hij (hdg'_le i j)))
    have hstep := facesState_add_digon hprev i₀ j₀ (hdg' i₀ j₀ hj₀)
    refine facesState_congr (by omega) rfl ?_ ?_ (fun _ _ ht => ht) (fun _ _ ht => ht)
      (fun _ _ ha => ha) hstep
    · funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]; have := hrow i; simp at this; omega
      · simp only [Function.update_of_ne hi]; have := hrow i; simp [hi] at this; omega
    · funext j
      by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]; have := hcol j; simp at this; omega
      · simp only [Function.update_of_ne hj]; have := hcol j; simp [hj] at this; omega

private lemma hasMultiTree_partial_attach {y k : ℕ} (hk1 : 1 ≤ k) (hky : k + 1 < y) :
    HasMultiTree y ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) {y} := by
  have h1mem : 1 ∈ ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) + ({y} : Multiset ℕ) := by
    apply Multiset.mem_add.mpr; left
    exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hgcd : (((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) + ({y} : Multiset ℕ)).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one h1mem
  refine universal_multiTree _ rfl (by simp) (by simp) ?_ ?_ ?_ (by simp) ?_
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [(Multiset.mem_replicate.mp hx').2]; omega
  · intro x hx; rw [Multiset.mem_singleton.mp hx]; omega
  · simp; omega
  · rw [hgcd]; simp; omega

private lemma facesState_partial_attach_C {r d s nb nc y k : ℕ}
    (hk1 : 1 ≤ k) (hky : k ≤ y - 1) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + y) (s + k) nb nc
      (Function.update F t₀ (F t₀ + (y - k)))
      (Function.update bw i₀ (bw i₀ + (k + 1))) bc
      wTouch cTouch adj
      (b_ext + Multiset.replicate (y - 1 - k) 1) (c_ext + {y}) := by
  by_cases hfull : k = y - 1
  · subst hfull
    have h1 := facesState_attach_digon_C (y := y) (by omega) h i₀ t₀ hit
    have hy1 : y - (y - 1) = 1 := by omega
    have hy2 : y - 1 + 1 = y := by omega
    have hy3 : y - 1 - (y - 1) = 0 := by omega
    rw [hy1, hy2, hy3, Multiset.replicate_zero, add_zero, add_comm c_ext {y}]
    exact h1
  · have hlt : k + 1 < y := by omega
    have hmt := hasMultiTree_partial_attach hk1 hlt
    have hk2 : ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1).card + ({y} : Multiset ℕ).card - 1 =
        y - k := by simp; omega
    have hgl := facesState_glue_multiTree_W hk2 h i₀ t₀ hit hmt
    have hs_eq : s + (y - (y - k)) = s + k := by omega
    rwa [hs_eq] at hgl

private lemma finset_subvec_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    {a : ℕ} (ha : a ≤ ∑ i ∈ S, f i) :
    ∃ g : α → ℕ, (∀ i, g i ≤ f i) ∧ (∀ i, i ∉ S → g i = 0) ∧ (∑ i ∈ S, g i) = a := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp at ha; subst ha
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp⟩
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs] at ha
    let gx := min a (f x)
    have hrem : a - gx ≤ ∑ i ∈ s, f i := by omega
    rcases ih hrem with ⟨g', hle', hsup', hsum'⟩
    refine ⟨Function.update g' x gx, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = x
      · subst hi; simp [gx]
      · rw [Function.update_of_ne hi]; exact hle' i
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1]; exact hsup' i hi.2
    · rw [Finset.sum_insert hxs, Function.update_self]
      have her : ∑ i ∈ s, Function.update g' x gx i = ∑ i ∈ s, g' i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (fun h => hxs (by rwa [← h])) _ _)
      rw [her, hsum']; omega

private lemma box3_pick {L0 L1 L2 U0 U1 U2 c : ℕ}
    (h0 : L0 ≤ U0) (h1 : L1 ≤ U1) (h2 : L2 ≤ U2)
    (hL : L0 + L1 + L2 ≤ c) (hU : c ≤ U0 + U1 + U2) :
    ∃ x0 x1 x2 : ℕ, L0 ≤ x0 ∧ x0 ≤ U0 ∧ L1 ≤ x1 ∧ x1 ≤ U1 ∧
      L2 ≤ x2 ∧ x2 ≤ U2 ∧ x0 + x1 + x2 = c := by
  by_cases hx0 : U0 ≤ c - L1 - L2
  · by_cases hx1 : U1 ≤ c - U0 - L2
    · exact ⟨U0, U1, c - U0 - U1, h0, le_rfl, h1, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨U0, c - U0 - L2, L2, h0, le_rfl, by omega, by omega, le_rfl, h2, by omega⟩
  · exact ⟨c - L1 - L2, L1, L2, by omega, by omega, le_rfl, h1, le_rfl, h2, by omega⟩

private lemma hall3_box_exists {m0 m1 m2 S0 S1 S2 k0 k1 k2 c1 P1b P2b P3b S0b P1c P2c P3c S0c : ℕ}
    (hS0 : S0 ≤ m0) (hS1 : S1 ≤ m1) (hS2 : S2 ≤ m2)
    (hk0 : k0 ≤ S0) (hk1 : k1 ≤ S1) (hk2 : k2 ≤ S2)
    (hsum_b : P1b + P2b + P3b + S0b = k0 + k1 + k2 + c1)
    (hsum_c : P1c + P2c + P3c + S0c + c1 = (m0 - S0) + (m1 - S1) + (m2 - S2))
    (hb1 : P1b + k2 ≤ P1b + P2b + P3b + S0b)
    (hb2 : P2b + k0 ≤ P1b + P2b + P3b + S0b)
    (hb3 : P3b + k1 ≤ P1b + P2b + P3b + S0b)
    (hc1 : P1c ≤ (m0 - S0) + (m1 - S1))
    (hc2 : P2c ≤ (m1 - S1) + (m2 - S2))
    (hc3 : P3c ≤ (m2 - S2) + (m0 - S0))
    (hbc1 : P1b + P1c ≤ (m0 - (S0 - k0)) + (m1 - (S1 - k1)))
    (hbc2 : P2b + P2c ≤ (m1 - (S1 - k1)) + (m2 - (S2 - k2)))
    (hbc3 : P3b + P3c ≤ (m2 - (S2 - k2)) + (m0 - (S0 - k0))) :
    ∃ x0 x1 x2 : ℕ,
      x0 ≤ m0 - S0 ∧ x1 ≤ m1 - S1 ∧ x2 ≤ m2 - S2 ∧
      x0 + x1 + x2 = c1 ∧
      P3b ≤ (k0 + x0) + (k2 + x2) ∧
      P1b ≤ (k0 + x0) + (k1 + x1) ∧
      P2b ≤ (k1 + x1) + (k2 + x2) ∧
      P3c ≤ (m0 - S0 - x0) + (m2 - S2 - x2) ∧
      P1c ≤ (m0 - S0 - x0) + (m1 - S1 - x1) ∧
      P2c ≤ (m1 - S1 - x1) + (m2 - S2 - x2) := by
  let e0 := m0 - S0; let e1 := m1 - S1; let e2 := m2 - S2
  let L0 := e0 - (P1c + P3c + S0c)
  let L1 := e1 - (P1c + P2c + S0c)
  let L2 := e2 - (P2c + P3c + S0c)
  obtain ⟨U0, hU0_e, hU0_b, hU0_ge⟩ :
      ∃ U0, U0 ≤ e0 ∧ U0 ≤ P1b + P3b + S0b - k0 ∧ (U0 = e0 ∨ U0 = P1b + P3b + S0b - k0) :=
    ⟨min e0 (P1b + P3b + S0b - k0), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨U1, hU1_e, hU1_b, hU1_ge⟩ :
      ∃ U1, U1 ≤ e1 ∧ U1 ≤ P1b + P2b + S0b - k1 ∧ (U1 = e1 ∨ U1 = P1b + P2b + S0b - k1) :=
    ⟨min e1 (P1b + P2b + S0b - k1), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨U2, hU2_e, hU2_b, hU2_ge⟩ :
      ∃ U2, U2 ≤ e2 ∧ U2 ≤ P2b + P3b + S0b - k2 ∧ (U2 = e2 ∨ U2 = P2b + P3b + S0b - k2) :=
    ⟨min e2 (P2b + P3b + S0b - k2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  have hLU0 : L0 ≤ U0 := by
    dsimp only [L0, e0] at hU0_ge ⊢
    rcases hU0_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc2; omega
  have hLU1 : L1 ≤ U1 := by
    dsimp only [L1, e1] at hU1_ge ⊢
    rcases hU1_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc3; omega
  have hLU2 : L2 ≤ U2 := by
    dsimp only [L2, e2] at hU2_ge ⊢
    rcases hU2_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc1; omega
  have hLsum : L0 + L1 + L2 ≤ c1 := by
    dsimp only [L0, L1, L2, e0, e1, e2]; clear * - hsum_c hc1 hc2 hc3; omega
  have hUsum : c1 ≤ U0 + U1 + U2 := by
    have h000 : c1 ≤ e0 + e1 + e2 := by
      dsimp only [e0, e1, e2]; clear * - hsum_c; omega
    have h001 : c1 ≤ e0 + e1 + (P2b + P3b + S0b - k2) := by
      dsimp only [e0, e1]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc1 hbc1; omega
    have h010 : c1 ≤ e0 + (P1b + P2b + S0b - k1) + e2 := by
      dsimp only [e0, e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc3 hbc3; omega
    have h011 : c1 ≤ e0 + (P1b + P2b + S0b - k1) + (P2b + P3b + S0b - k2) := by
      dsimp only [e0]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb1 hb3; omega
    have h100 : c1 ≤ (P1b + P3b + S0b - k0) + e1 + e2 := by
      dsimp only [e1, e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc2 hbc2; omega
    have h101 : c1 ≤ (P1b + P3b + S0b - k0) + e1 + (P2b + P3b + S0b - k2) := by
      dsimp only [e1]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb1 hb2; omega
    have h110 : c1 ≤ (P1b + P3b + S0b - k0) + (P1b + P2b + S0b - k1) + e2 := by
      dsimp only [e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb2 hb3; omega
    have h111 : c1 ≤ (P1b + P3b + S0b - k0) + (P1b + P2b + S0b - k1) + (P2b + P3b + S0b - k2) := by
      clear * - hsum_b hb1 hb2 hb3; omega
    rcases hU0_ge with rfl | rfl <;> rcases hU1_ge with rfl | rfl <;> rcases hU2_ge with rfl | rfl
    · exact h000
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact h111
  rcases box3_pick hLU0 hLU1 hLU2 hLsum hUsum with
    ⟨x0, x1, x2, hx0_l, hx0_u, hx1_l, hx1_u, hx2_l, hx2_u, hxsum⟩
  have hx0_e : x0 ≤ m0 - S0 := le_trans hx0_u hU0_e
  have hx1_e : x1 ≤ m1 - S1 := le_trans hx1_u hU1_e
  have hx2_e : x2 ≤ m2 - S2 := le_trans hx2_u hU2_e
  refine ⟨x0, x1, x2, hx0_e, hx1_e, hx2_e, hxsum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hx1_u hU1_b hsum_b hxsum hb3; omega
  · clear * - hx2_u hU2_b hsum_b hxsum hb1; omega
  · clear * - hx0_u hU0_b hsum_b hxsum hb2; omega
  · dsimp only [L1, e1] at hx1_l; clear * - hx1_l hsum_c hc3 hx0_e hx1_e hx2_e hxsum; omega
  · dsimp only [L2, e2] at hx2_l; clear * - hx2_l hsum_c hc1 hx0_e hx1_e hx2_e hxsum; omega
  · dsimp only [L0, e0] at hx0_l; clear * - hx0_l hsum_c hc2 hx0_e hx1_e hx2_e hxsum; omega

private lemma thetaWB_split_vec {l₁ l₂ l₃ M D0 D1 D2 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (f : Fin M → ℕ)
    (htot : (∑ i : Fin M, f i) = D0 + D1 + D2)
    (h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), f i) ≤ D0 + D2)
    (h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i) ≤ D0 + D1)
    (h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), f i) ≤ D1 + D2) :
    ∃ f0 f1 f2 : Fin M → ℕ,
      (∀ i, f0 i + f1 i + f2 i = f i) ∧
      (∑ i, f0 i = D0) ∧ (∑ i, f1 i = D1) ∧ (∑ i, f2 i = D2) ∧
      (∀ i, 0 < f0 i → i.val = 0 ∨ i.val < l₁ ∨ l₁ + l₂ - 1 ≤ i.val) ∧
      (∀ i, 0 < f1 i → i.val = 0 ∨ i.val < l₁ ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)) ∧
      (∀ i, 0 < f2 i → i.val = 0 ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1) ∨ l₁ + l₂ - 1 ≤ i.val) := by
  have hMpos : 0 < M := by omega
  let i0 : Fin M := ⟨0, hMpos⟩
  let S1 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)
  let S2 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)
  let S3 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val)
  have hpart : ∀ g : Fin M → ℕ,
      (∑ i ∈ S1, g i) + (∑ i ∈ S2, g i) + (∑ i ∈ S3, g i) + g i0 = ∑ i : Fin M, g i := fun g => by
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ ha hb => by omega)
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ ha hc => by omega)
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ hb hc => by omega)
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have hi0n : i0 ∉ S1 ∪ S2 ∪ S3 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3, i0]; omega
    have huniv : insert i0 (S1 ∪ S2 ∪ S3) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S1, S2, S3, i0, Fin.ext_iff]; omega
    rw [← huniv, Finset.sum_insert hi0n, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]; omega
  have htot' : (∑ i ∈ S3, f i) + (∑ i ∈ S1, f i) + (∑ i ∈ S2, f i) + f i0 = D0 + D1 + D2 := by
    have := hpart f; omega
  rcases hall3_split htot' h1 h2 h3 with
    ⟨a30, a10, a21, s0, s1, s2, ha30, ha10, ha21, hss, hD0, hD1, hD2⟩
  rcases finset_subvec_sum S3 f ha30 with ⟨g30, hg30_le, _, hg30_sum⟩
  rcases finset_subvec_sum S1 f ha10 with ⟨g10, hg10_le, _, hg10_sum⟩
  rcases finset_subvec_sum S2 f ha21 with ⟨g21, hg21_le, _, hg21_sum⟩
  let f0 : Fin M → ℕ := fun i =>
    if i = i0 then s0 else if i ∈ S1 then g10 i else if i ∈ S3 then g30 i else 0
  let f1 : Fin M → ℕ := fun i =>
    if i = i0 then s1 else if i ∈ S1 then f i - g10 i else if i ∈ S2 then g21 i else 0
  let f2 : Fin M → ℕ := fun i =>
    if i = i0 then s2 else if i ∈ S2 then f i - g21 i else if i ∈ S3 then f i - g30 i else 0
  have hdisj12 : ∀ i, i ∈ S1 → i ∉ S2 := fun i h1' h2' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at h1' h2'; omega
  have hdisj13 : ∀ i, i ∈ S1 → i ∉ S3 := fun i h1' h3' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S3] at h1' h3'; omega
  have hdisj23 : ∀ i, i ∈ S2 → i ∉ S3 := fun i h2' h3' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2, S3] at h2' h3'; omega
  have hne01 : ∀ i, i ∈ S1 → i ≠ i0 := fun i h1' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, i0] at h1'; omega
  have hne02 : ∀ i, i ∈ S2 → i ≠ i0 := fun i h2' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2, i0] at h2'; omega
  have hne03 : ∀ i, i ∈ S3 → i ≠ i0 := fun i h3' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S3, i0] at h3'; omega
  refine ⟨f0, f1, f2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h0' : i = i0
    · subst h0'; simp only [f0, f1, f2, ↓reduceIte]; exact hss
    · by_cases h1' : i ∈ S1
      · have h2' := hdisj12 i h1'; have h3' := hdisj13 i h1'
        simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg10_le i; omega
      · by_cases h2' : i ∈ S2
        · have h3' := hdisj23 i h2'
          simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg21_le i; omega
        · have h3' : i ∈ S3 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3] at h1' h2' ⊢
            have : i.val ≠ 0 := fun hv => h0' (Fin.ext hv); omega
          simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg30_le i; omega
  · rw [← hpart f0]
    have h0_i0 : f0 i0 = s0 := by simp [f0]
    have h0_1 : ∑ i ∈ S1, f0 i = a10 := by
      rw [← hg10_sum]; exact Finset.sum_congr rfl (fun i hi => by simp [f0, hne01 i hi, hi])
    have h0_2 : ∑ i ∈ S2, f0 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h1' : i ∉ S1 := fun h => hdisj12 i h hi
      have h3' := hdisj23 i hi; simp [f0, hne02 i hi, h1', h3'])
    have h0_3 : ∑ i ∈ S3, f0 i = a30 := by
      rw [← hg30_sum]; exact Finset.sum_congr rfl (fun i hi => by
        have h1' : i ∉ S1 := fun h => hdisj13 i h hi; simp [f0, hne03 i hi, h1', hi])
    omega
  · rw [← hpart f1]
    have h1_i0 : f1 i0 = s1 := by simp [f1]
    have h1_1 : ∑ i ∈ S1, f1 i = (∑ i ∈ S1, f i) - a10 := by
      have hadd : (∑ i ∈ S1, f1 i) + ∑ i ∈ S1, g10 i = ∑ i ∈ S1, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [f1, hne01 i hi, hi, ↓reduceIte]; have := hg10_le i; omega
      omega
    have h1_2 : ∑ i ∈ S2, f1 i = a21 := by
      rw [← hg21_sum]; exact Finset.sum_congr rfl (fun i hi => by
        have h1' : i ∉ S1 := fun h => hdisj12 i h hi; simp [f1, hne02 i hi, h1', hi])
    have h1_3 : ∑ i ∈ S3, f1 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h1' : i ∉ S1 := fun h => hdisj13 i h hi
      have h2' : i ∉ S2 := fun h => hdisj23 i h hi
      simp [f1, hne03 i hi, h1', h2'])
    omega
  · rw [← hpart f2]
    have h2_i0 : f2 i0 = s2 := by simp [f2]
    have h2_1 : ∑ i ∈ S1, f2 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h2' := hdisj12 i hi; have h3' := hdisj13 i hi
      simp [f2, hne01 i hi, h2', h3'])
    have h2_2 : ∑ i ∈ S2, f2 i = (∑ i ∈ S2, f i) - a21 := by
      have hadd : (∑ i ∈ S2, f2 i) + ∑ i ∈ S2, g21 i = ∑ i ∈ S2, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [f2, hne02 i hi, hi, ↓reduceIte]; have := hg21_le i; omega
      omega
    have h2_3 : ∑ i ∈ S3, f2 i = (∑ i ∈ S3, f i) - a30 := by
      have hadd : (∑ i ∈ S3, f2 i) + ∑ i ∈ S3, g30 i = ∑ i ∈ S3, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have h2' : i ∉ S2 := fun h => hdisj23 i h hi
        simp only [f2, hne03 i hi, h2', hi, ↓reduceIte]; have := hg30_le i; omega
      omega
    omega
  · intro i hi
    dsimp only [f0] at hi; split_ifs at hi with h0' h1' h3'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h1').2.2
    · right; right; exact (Finset.mem_filter.mp h3').2
    · omega
  · intro i hi
    dsimp only [f1] at hi; split_ifs at hi with h0' h1' h2'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h1').2.2
    · right; right; exact (Finset.mem_filter.mp h2').2
    · omega
  · intro i hi
    dsimp only [f2] at hi; split_ifs at hi with h0' h2' h3'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h2').2
    · right; right; exact (Finset.mem_filter.mp h3').2
    · omega

private lemma fin_sum_extend_zero {M n : ℕ} (hle : M ≤ n) (f : Fin M → ℕ) :
    (∑ i : Fin n, (if hi : i.val < M then f ⟨i.val, hi⟩ else 0)) = ∑ i : Fin M, f i := by
  have hcast : ∀ g : Fin n → ℕ, ∑ i : Fin n, g i =
      ∑ i : Fin (M + (n - M)), g (Fin.cast (by omega) i) := fun g =>
    (Equiv.sum_comp (finCongr (by omega : M + (n - M) = n)) g).symm
  rw [hcast, Fin.sum_univ_add]
  have hL : ∑ i : Fin M,
      (if hi : (Fin.cast (by omega : M + (n - M) = n) (Fin.castAdd (n - M) i)).val < M then
        f ⟨(Fin.cast (by omega) (Fin.castAdd (n - M) i)).val, hi⟩ else 0) =
      ∑ i : Fin M, f i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hR : ∑ i : Fin (n - M),
      (if hi : (Fin.cast (by omega : M + (n - M) = n) (Fin.natAdd M i)).val < M then
        f ⟨(Fin.cast (by omega) (Fin.natAdd M i)).val, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by simp)
  omega

private lemma ofFn_add_extend_zero {M n : ℕ} (hle : M ≤ n) {g0 : Fin M → ℕ} {g1 : Fin n → ℕ}
    {f : Fin M → ℕ} {T : Multiset ℕ}
    (hpre : ∀ i : Fin M, g1 (Fin.castLE hle i) = g0 i)
    (hms : (List.ofFn g1 : Multiset ℕ) = (List.ofFn g0 : Multiset ℕ) + T) :
    (List.ofFn (fun i : Fin n => g1 i + if hi : i.val < M then f ⟨i.val, hi⟩ else 0) : Multiset ℕ) =
    (List.ofFn (fun i : Fin M => g0 i + f i) : Multiset ℕ) + T := by
  have ht := tail_of_grow_pre hle hpre hms
  have hsplit : (List.ofFn (fun i : Fin n => g1 i + if hi : i.val < M then f ⟨i.val, hi⟩ else 0) :
      Multiset ℕ) =
      (List.ofFn (fun i : Fin M =>
        g1 (Fin.castLE hle i) + if hi : (Fin.castLE hle i).val < M then f ⟨_, hi⟩ else 0) :
        Multiset ℕ) +
      (List.ofFn (fun i : Fin (n - M) =>
        g1 ⟨M + i.val, by omega⟩ + if hi : M + i.val < M then f ⟨_, hi⟩ else 0) : Multiset ℕ) := by
    have hlen : n = M + (n - M) := by omega
    have haux : ∀ (k : ℕ) (hk : k = M + (n - M)) (u : Fin k → ℕ),
        (List.ofFn u : Multiset ℕ) =
        (List.ofFn (fun i : Fin M => u ⟨i.val, by omega⟩) : Multiset ℕ) +
        (List.ofFn (fun i : Fin (n - M) => u ⟨M + i.val, by omega⟩) : Multiset ℕ) := by
      rintro _ rfl u; rw [List.ofFn_add, Multiset.coe_add]; rfl
    exact haux n hlen _
  rw [hsplit]
  have hL : (fun i : Fin M => g1 (Fin.castLE hle i) +
      if hi : (Fin.castLE hle i).val < M then f ⟨_, hi⟩ else 0) = fun i : Fin M => g0 i + f i := by
    funext i; rw [hpre i]; simp [i.isLt]
  have hR : (fun i : Fin (n - M) => g1 ⟨M + i.val, by omega⟩ +
      if hi : M + i.val < M then f ⟨_, hi⟩ else 0) =
      fun i : Fin (n - M) => g1 ⟨M + i.val, by omega⟩ := by
    funext i; simp
  rw [hL, hR, ht]

private lemma thetaWB_hall3_collapse {d s l₁ l₂ l₃ M F0 F1 F2 m0 m1 m2 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    {bw bc eb ec : Fin M → ℕ} {adj : Fin M → Fin M → Prop}
    {b_ext c_ext C0 C1 C2 : Multiset ℕ}
    (h : HasFacesState 3 d s M M ![F0, F1, F2] bw bc
      (fun i t => i.val = 0 ∨
        (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨
        (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj b_ext c_ext)
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ m0) (hS1 : C1.sum ≤ m1) (hS2 : C2.sum ≤ m2)
    (hsum_b : (∑ i : Fin M, eb i) = C0.card + C1.card + C2.card + c1)
    (hsum_c : (∑ j : Fin M, ec j) + c1 = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum))
    (hb1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) + C2.card ≤
      ∑ i : Fin M, eb i)
    (hb2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      C0.card ≤ ∑ i : Fin M, eb i)
    (hb3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) + C1.card ≤
      ∑ i : Fin M, eb i)
    (hc1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - C0.sum) + (m1 - C1.sum))
    (hc2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - C1.sum) + (m2 - C2.sum))
    (hc3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - C2.sum) + (m0 - C0.sum))
    (hbc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)))
    (hbc2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - (C1.sum - C1.card)) + (m2 - (C2.sum - C2.card)))
    (hbc3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card))) :
    ∃ x y z : Perm (Fin (d + m0 + m1 + m2)),
      fullCycleType x =
        (F0 + m0) ::ₘ (F1 + m1) ::ₘ (F2 + m2) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y =
        (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
        Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 + b_ext ∧
      fullCycleType z =
        (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hMpos : 0 < M := by omega
  let i0 : Fin M := ⟨0, hMpos⟩
  let S1 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)
  let S2 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)
  let S3 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val)
  have hpart : ∀ f : Fin M → ℕ,
      (∑ i ∈ S1, f i) + (∑ i ∈ S2, f i) + (∑ i ∈ S3, f i) + f i0 = ∑ i : Fin M, f i := fun f => by
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have hi0n : i0 ∉ S1 ∪ S2 ∪ S3 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3, i0]; omega
    have huniv : insert i0 (S1 ∪ S2 ∪ S3) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S1, S2, S3, i0, Fin.ext_iff]; omega
    rw [← huniv, Finset.sum_insert hi0n, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]; omega
  have hkC0 : C0.card ≤ C0.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) (fun y hy => hC0pos y hy)
  have hkC1 : C1.card ≤ C1.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C1) (a := 1) (fun y hy => hC1pos y hy)
  have hkC2 : C2.card ≤ C2.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) (fun y hy => hC2pos y hy)
  have hC0z : C0.card = 0 → C0.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hC1z : C1.card = 0 → C1.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hC2z : C2.card = 0 → C2.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hpart_b := hpart eb
  have hpart_c := hpart ec
  dsimp only [S1, S2, S3] at hpart_b hpart_c
  have hsum_c' :
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) + ec i0 + c1 =
      (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum) := by
    rw [hpart_c]; exact hsum_c
  rcases hall3_box_exists hS0 hS1 hS2 hkC0 hkC1 hkC2
      (hpart_b.trans hsum_b) hsum_c'
      (by clear * - hpart_b hb1; omega) (by clear * - hpart_b hb2; omega)
      (by clear * - hpart_b hb3; omega) hc1 hc2 hc3 hbc1 hbc2 hbc3 with
    ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, hPb3, hPb1, hPb2, hPc3, hPc1, hPc2⟩
  rcases thetaWB_split_vec hl₁ hl₂ hl₃ hM eb
      (by clear * - hsum_b hxsum; omega) hPb3 hPb1 hPb2 with
    ⟨eb0, eb1, eb2, heb_add, heb0_s, heb1_s, heb2_s, heb0_t, heb1_t, heb2_t⟩
  rcases thetaWB_split_vec hl₁ hl₂ hl₃ hM ec
      (by clear * - hsum_c hx0 hx1 hx2 hxsum; omega) hPc3 hPc1 hPc2 with
    ⟨ec0, ec1, ec2, hec_add, hec0_s, hec1_s, hec2_s, hec0_t, hec1_t, hec2_t⟩
  let B0 : Multiset ℕ := Multiset.replicate (m0 - C0.card - x0) 1
  let C0' : Multiset ℕ := C0 + Multiset.replicate x0 1
  rcases facesState_grow_forest_face m0 (0 : Fin 3) eb0 ec0 B0 C0' h
      (fun i hi => by
        rcases heb0_t i hi with h0 | h1 | h3
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩)))
      (fun j hj => by
        rcases hec0_t j hj with h0 | h1 | h3
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩)))
      (by simp only [B0, C0', Multiset.card_add, Multiset.card_replicate]; clear * - hS0 hkC0 hx0; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC0pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by simp only [B0, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb0_s hS0 hkC0 hx0; omega)
      (by simp only [C0', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec0_s hS0 hx0; omega)
      (fun hm => by
        by_cases h0 : C0.card = 0
        · have hs0 := hC0z h0; clear * - hm heb0_s hec0_s hS0 hx0 h0 hs0; omega
        · clear * - heb0_s h0; omega) with
    ⟨nb1, nc1, hnb01, hnc01, bw1, bc1, wT1, cT1, adj1, hbw1_old, hbc1_old, hbw1_ms, hbc1_ms,
      hwT1_old, hcT1_old, _, _, _, hst1⟩
  let eb1_ext : Fin nb1 → ℕ := fun i => if hi : i.val < M then eb1 ⟨i.val, hi⟩ else 0
  let ec1_ext : Fin nc1 → ℕ := fun j => if hj : j.val < M then ec1 ⟨j.val, hj⟩ else 0
  have heb1_ext_s : ∑ i : Fin nb1, eb1_ext i = ∑ i : Fin M, eb1 i := fin_sum_extend_zero hnb01 eb1
  have hec1_ext_s : ∑ j : Fin nc1, ec1_ext j = ∑ j : Fin M, ec1 j := fin_sum_extend_zero hnc01 ec1
  let B1 : Multiset ℕ := Multiset.replicate (m1 - C1.card - x1) 1
  let C1' : Multiset ℕ := C1 + Multiset.replicate x1 1
  rcases facesState_grow_forest_face m1 (1 : Fin 3) eb1_ext ec1_ext B1 C1' hst1
      (fun i hi => by
        dsimp only [eb1_ext] at hi; split_ifs at hi with hlt
        · have htouch := hwT1_old ⟨i.val, hlt⟩ (1 : Fin 3) (by
            rcases heb1_t ⟨i.val, hlt⟩ hi with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)))
          simpa using htouch
        · exact absurd hi (Nat.not_lt_zero _))
      (fun j hj => by
        dsimp only [ec1_ext] at hj; split_ifs at hj with hlt
        · have htouch := hcT1_old ⟨j.val, hlt⟩ (1 : Fin 3) (by
            rcases hec1_t ⟨j.val, hlt⟩ hj with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)))
          simpa using htouch
        · exact absurd hj (Nat.not_lt_zero _))
      (by simp only [B1, C1', Multiset.card_add, Multiset.card_replicate]; clear * - hS1 hkC1 hx1; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC1pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by rw [heb1_ext_s]; simp only [B1, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb1_s hS1 hkC1 hx1; omega)
      (by rw [hec1_ext_s]; simp only [C1', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec1_s hS1 hx1; omega)
      (fun hm => by
        rw [heb1_ext_s, hec1_ext_s]
        by_cases h0 : C1.card = 0
        · have hs0 := hC1z h0; clear * - hm heb1_s hec1_s hS1 hx1 h0 hs0; omega
        · clear * - heb1_s h0; omega) with
    ⟨nb2, nc2, hnb12, hnc12, bw2, bc2, wT2, cT2, adj2, hbw2_old, hbc2_old, hbw2_ms, hbc2_ms,
      hwT2_old, hcT2_old, _, _, _, hst2⟩
  let eb2_ext : Fin nb2 → ℕ := fun i => if hi : i.val < M then eb2 ⟨i.val, hi⟩ else 0
  let ec2_ext : Fin nc2 → ℕ := fun j => if hj : j.val < M then ec2 ⟨j.val, hj⟩ else 0
  have heb2_ext_s : ∑ i : Fin nb2, eb2_ext i = ∑ i : Fin M, eb2 i :=
    fin_sum_extend_zero (le_trans hnb01 hnb12) eb2
  have hec2_ext_s : ∑ j : Fin nc2, ec2_ext j = ∑ j : Fin M, ec2 j :=
    fin_sum_extend_zero (le_trans hnc01 hnc12) ec2
  let B2 : Multiset ℕ := Multiset.replicate (m2 - C2.card - x2) 1
  let C2' : Multiset ℕ := C2 + Multiset.replicate x2 1
  rcases facesState_grow_forest_face m2 (2 : Fin 3) eb2_ext ec2_ext B2 C2' hst2
      (fun i hi => by
        dsimp only [eb2_ext] at hi; split_ifs at hi with hlt
        · have htouch := hwT2_old (Fin.castLE hnb01 ⟨i.val, hlt⟩) (2 : Fin 3)
            (hwT1_old ⟨i.val, hlt⟩ (2 : Fin 3) (by
              rcases heb2_t ⟨i.val, hlt⟩ hi with h0 | h2 | h3
              · exact Or.inl h0
              · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))))
          simpa using htouch
        · exact absurd hi (Nat.not_lt_zero _))
      (fun j hj => by
        dsimp only [ec2_ext] at hj; split_ifs at hj with hlt
        · have htouch := hcT2_old (Fin.castLE hnc01 ⟨j.val, hlt⟩) (2 : Fin 3)
            (hcT1_old ⟨j.val, hlt⟩ (2 : Fin 3) (by
              rcases hec2_t ⟨j.val, hlt⟩ hj with h0 | h2 | h3
              · exact Or.inl h0
              · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))))
          simpa using htouch
        · exact absurd hj (Nat.not_lt_zero _))
      (by simp only [B2, C2', Multiset.card_add, Multiset.card_replicate]; clear * - hS2 hkC2 hx2; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC2pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by rw [heb2_ext_s]; simp only [B2, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb2_s hS2 hkC2 hx2; omega)
      (by rw [hec2_ext_s]; simp only [C2', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec2_s hS2 hx2; omega)
      (fun hm => by
        rw [heb2_ext_s, hec2_ext_s]
        by_cases h0 : C2.card = 0
        · have hs0 := hC2z h0; clear * - hm heb2_s hec2_s hS2 hx2 h0 hs0; omega
        · clear * - heb2_s h0; omega) with
    ⟨nb3, nc3, _, _, bw3, bc3, _, _, _, _, _, hbw3_ms, hbc3_ms, _, _, _, _, _, hst3⟩
  rcases facesState_to_realizable hst3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hbw1_fn := ofFn_add_extend_zero hnb01 (f := eb1) hbw1_old hbw1_ms
  have hbw2_ms' : (List.ofFn bw2 : Multiset ℕ) =
      (List.ofFn (fun i : Fin M => bw i + eb0 i + eb1 i) : Multiset ℕ) + (B0 + B1) := by
    rw [hbw2_ms, hbw1_fn, add_assoc]
  have hbw2_old_M : ∀ i : Fin M, bw2 (Fin.castLE (le_trans hnb01 hnb12) i) =
      bw i + eb0 i + eb1 i := fun i => by
    have h1 := hbw2_old (Fin.castLE hnb01 i); rw [hbw1_old i] at h1; simpa [eb1_ext, i.isLt] using h1
  have hbw2_fn : (List.ofFn (fun i : Fin nb2 => bw2 i + eb2_ext i) : Multiset ℕ) =
      (List.ofFn (fun i : Fin M => bw i + eb i) : Multiset ℕ) + (B0 + B1) := by
    have h1 := ofFn_add_extend_zero (le_trans hnb01 hnb12) (f := eb2) hbw2_old_M hbw2_ms'
    have hfun : (fun i : Fin M => bw i + eb0 i + eb1 i + eb2 i) = fun i : Fin M => bw i + eb i := by
      funext i; have := heb_add i; omega
    rwa [hfun] at h1
  have hbc1_fn := ofFn_add_extend_zero hnc01 (f := ec1) hbc1_old hbc1_ms
  have hbc2_ms' : (List.ofFn bc2 : Multiset ℕ) =
      (List.ofFn (fun j : Fin M => bc j + ec0 j + ec1 j) : Multiset ℕ) + (C0' + C1') := by
    rw [hbc2_ms, hbc1_fn, add_assoc]
  have hbc2_old_M : ∀ j : Fin M, bc2 (Fin.castLE (le_trans hnc01 hnc12) j) =
      bc j + ec0 j + ec1 j := fun j => by
    have h1 := hbc2_old (Fin.castLE hnc01 j); rw [hbc1_old j] at h1; simpa [ec1_ext, j.isLt] using h1
  have hbc2_fn : (List.ofFn (fun j : Fin nc2 => bc2 j + ec2_ext j) : Multiset ℕ) =
      (List.ofFn (fun j : Fin M => bc j + ec j) : Multiset ℕ) + (C0' + C1') := by
    have h1 := ofFn_add_extend_zero (le_trans hnc01 hnc12) (f := ec2) hbc2_old_M hbc2_ms'
    have hfun : (fun j : Fin M => bc j + ec0 j + ec1 j + ec2 j) = fun j : Fin M => bc j + ec j := by
      funext j; have := hec_add j; omega
    rwa [hfun] at h1
  have hBsum : B0 + B1 + B2 =
      Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 := by
    dsimp only [B0, B1, B2]; rw [← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 1; clear * - hS0 hS1 hS2 hkC0 hkC1 hkC2 hx0 hx1 hx2 hxsum; omega
  have hCsum : C0' + C1' + C2' = (C0 + C1 + C2) + Multiset.replicate c1 1 := by
    dsimp only [C0', C1', C2']
    have hrep : Multiset.replicate x0 1 + Multiset.replicate x1 1 + Multiset.replicate x2 1 =
        Multiset.replicate c1 1 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, hxsum]
    calc (C0 + Multiset.replicate x0 1) + (C1 + Multiset.replicate x1 1) +
          (C2 + Multiset.replicate x2 1)
        = (C0 + C1 + C2) + (Multiset.replicate x0 1 + Multiset.replicate x1 1 +
            Multiset.replicate x2 1) := by abel
      _ = (C0 + C1 + C2) + Multiset.replicate c1 1 := by rw [hrep]
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ofFn_three_add _ (F0 + m0) (F1 + m1) (F2 + m2) _ (by simp) (by simp) (by simp)]
  · rw [hfy, hbw3_ms, hbw2_fn]
    calc (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + (B0 + B1) + B2 + b_ext
        = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + (B0 + B1 + B2) + b_ext := by abel
      _ = _ := by rw [hBsum]
  · rw [hfz, hbc3_ms, hbc2_fn]
    calc (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + (C0' + C1') + C2' + c_ext
        = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + (C0' + C1' + C2') + c_ext := by abel
      _ = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + ((C0 + C1 + C2) +
            Multiset.replicate c1 1) + c_ext := by rw [hCsum]
      _ = _ := by abel

private lemma list_alt_split :
    ∀ (L : List ℕ) {X : ℕ}, List.Pairwise (· ≥ ·) L → (∀ x ∈ L, x ≤ X) →
    ∃ L1 L3 : List ℕ,
      L1.length = L.length / 2 ∧ L3.length = (L.length + 1) / 2 ∧
      (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum ≤ L3.sum ∧ L3.sum ≤ L1.sum + X := by
  intro L
  induction L using List.twoStepInduction with
  | nil =>
    intro X _ _; exact ⟨[], [], rfl, rfl, by simp, le_rfl, Nat.zero_le _⟩
  | singleton a =>
    intro X _ hle
    exact ⟨[], [a], by simp, by simp, by simp, Nat.zero_le _, by simpa using hle a (by simp)⟩
  | cons_cons a b rest ih =>
    intro X hpw hle
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hpw_b : List.Pairwise (· ≥ ·) (b :: rest) := (List.pairwise_cons.mp hpw).2
    have hpw_r : List.Pairwise (· ≥ ·) rest := (List.pairwise_cons.mp hpw_b).2
    have hle_r : ∀ x ∈ rest, x ≤ b := (List.pairwise_cons.mp hpw_b).1
    have haX : a ≤ X := hle a (by simp)
    rcases ih hpw_r hle_r with ⟨L1, L3, hlen1, hlen3, hms, h13, h31⟩
    refine ⟨b :: L1, a :: L3, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
      calc ({b} : Multiset ℕ) + L1 + ({a} + L3)
          = {a} + ({b} + ((L1 : Multiset ℕ) + L3)) := by abel
        _ = {a} + ({b} + rest) := by rw [hms]
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; omega

private lemma list_alt_split_opp (L : List ℕ) {X : ℕ}
    (hpw : List.Pairwise (· ≥ ·) L) (hle : ∀ x ∈ L, x ≤ X) :
    ∃ L1 L3 : List ℕ,
      L1.length = L.length / 2 ∧ L3.length = (L.length + 1) / 2 ∧
      (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      2 * L1.sum ≤ L.sum + X ∧
      2 * L3.sum ≤ L.sum + (if L.length % 2 = 0 ∨ L.sum < L.length then 0 else X) := by
  by_cases hev : L.length % 2 = 0
  · rcases list_alt_split L hpw hle with ⟨A, B, hA, hB, hms, hAB, hBA⟩
    have hsum : A.sum + B.sum = L.sum := by
      have := congrArg Multiset.sum hms; simpa using this
    refine ⟨B, A, by omega, by omega, by rw [add_comm]; exact hms, by omega, ?_⟩
    simp only [hev, true_or, ↓reduceIte]; omega
  · have hne : L ≠ [] := by intro h; subst h; simp at hev
    have hL_eq : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
    let init := L.dropLast
    let z := L.getLast hne
    have hpw_i : List.Pairwise (· ≥ ·) init := by
      have h1 := hpw; rw [hL_eq] at h1
      exact (List.pairwise_append.mp h1).1
    have hle_i : ∀ x ∈ init, x ≤ X := fun x hx =>
      hle x (by rw [hL_eq]; exact List.mem_append_left _ hx)
    have hge_z : ∀ x ∈ init, z ≤ x := fun x hx => by
      have h1 := hpw; rw [hL_eq] at h1
      exact (List.pairwise_append.mp h1).2.2 x hx z (by simp [z])
    have hzX : z ≤ X := hle z (by rw [hL_eq]; simp [z])
    have hlen_i : init.length = L.length - 1 := List.length_dropLast
    have hsum_L : L.sum = init.sum + z := by
      conv_lhs => rw [hL_eq]; simp [init, z]
    have hz0 : L.sum < L.length → z = 0 := fun hlt => by
      have hall : ∀ x ∈ L, z ≤ x := fun x hx => by
        rw [hL_eq] at hx; rcases List.mem_append.mp hx with h1 | h2
        · exact hge_z x h1
        · simp at h2; omega
      have hmul : L.length * z ≤ L.sum := by
        have haux : ∀ (M : List ℕ), (∀ x ∈ M, z ≤ x) → M.length * z ≤ M.sum := fun M hM => by
          induction M with
          | nil => simp
          | cons u us ihu => have := hM u (by simp); have := ihu (fun w hw => hM w (by simp [hw])); simp [Nat.add_mul]; omega
        exact haux L hall
      by_contra hnz; have hz1 : 1 ≤ z := Nat.pos_of_ne_zero hnz
      have := Nat.mul_le_mul_left L.length hz1; omega
    rcases list_alt_split init hpw_i hle_i with ⟨I1, I3, hI1, hI3, hIms, h13, h31⟩
    have hIsum : I1.sum + I3.sum = init.sum := by
      have := congrArg Multiset.sum hIms; simpa using this
    refine ⟨I3, z :: I1, by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · have hmsL : (L : Multiset ℕ) = (init : Multiset ℕ) + {z} := by
        conv_lhs => rw [hL_eq]
        rw [← Multiset.coe_add]; rfl
      rw [hmsL, ← hIms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · omega
    · simp only [hev, false_or, List.sum_cons]
      split_ifs with hlt
      · have := hz0 hlt; omega
      · omega

private lemma s3_pack3_greedy (L : List ℕ) {s1 s2 s3 C1 C2 C3 X : ℕ}
    (hpw : List.Pairwise (· ≥ ·) L) (hlen : L.length = s1 + s2 + s3) (hle : ∀ x ∈ L, x ≤ X)
    (h12 : L.sum + X ≤ C1 + C2 + 1) (h23 : L.sum + X ≤ C2 + C3 + 1) (h31 : L.sum + X ≤ C3 + C1 + 1)
    (ho1 : s1 = 0 ∨ L.sum ≤ C1 + s2 + s3)
    (ho2 : s2 = 0 ∨ L.sum ≤ C2 + s1 + s3)
    (ho3 : s3 = 0 ∨ L.sum ≤ C3 + s1 + s2) :
    ∃ L1 L2 L3 : List ℕ,
      L1.length = s1 ∧ L2.length = s2 ∧ L3.length = s3 ∧
      (L1 : Multiset ℕ) + (L2 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum ≤ C1 ∧ L2.sum ≤ C2 ∧ L3.sum ≤ C3 := by
  let T := L.sum
  suffices hloop : ∀ (rem L1 L2 L3 : List ℕ),
      List.Pairwise (· ≥ ·) rem →
      (∀ x ∈ rem, x ≤ X) →
      L1.length ≤ s1 → L2.length ≤ s2 → L3.length ≤ s3 →
      L1.length + L2.length + L3.length + rem.length = s1 + s2 + s3 →
      L1.sum + L2.sum + L3.sum + rem.sum = T →
      (∀ y ∈ rem, ∀ z ∈ L1, y ≤ z) →
      (∀ y ∈ rem, ∀ z ∈ L2, y ≤ z) →
      (∀ y ∈ rem, ∀ z ∈ L3, y ≤ z) →
      L1.sum ≤ C1 → L2.sum ≤ C2 → L3.sum ≤ C3 →
      ∃ R1 R2 R3 : List ℕ,
        R1.length = s1 ∧ R2.length = s2 ∧ R3.length = s3 ∧
        (R1 : Multiset ℕ) + (R2 : Multiset ℕ) + (R3 : Multiset ℕ) =
          (L1 : Multiset ℕ) + (L2 : Multiset ℕ) + (L3 : Multiset ℕ) + (rem : Multiset ℕ) ∧
        R1.sum ≤ C1 ∧ R2.sum ≤ C2 ∧ R3.sum ≤ C3 by
    simpa using hloop L [] [] [] hpw hle (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by simpa using hlen) (by simp [T]) (by simp) (by simp) (by simp)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  intro rem
  induction rem with
  | nil =>
    intro L1 L2 L3 _ _ h1 h2 h3 hlen' _ _ _ _ hc1 hc2 hc3
    exact ⟨L1, L2, L3, by simp at hlen'; omega, by simp at hlen'; omega, by simp at hlen'; omega,
      by simp, hc1, hc2, hc3⟩
  | cons x rest ih =>
    intro L1 L2 L3 hpw' hle' h1 h2 h3 hlen' hsum' hge1 hge2 hge3 hc1 hc2 hc3
    have hpw_r : List.Pairwise (· ≥ ·) rest := (List.pairwise_cons.mp hpw').2
    have hx_ge : ∀ y ∈ rest, y ≤ x := (List.pairwise_cons.mp hpw').1
    have hle_r : ∀ y ∈ rest, y ≤ X := fun y hy => hle' y (List.mem_cons_of_mem x hy)
    have hxX : x ≤ X := hle' x (List.mem_cons_self ..)
    have hge1' : ∀ y ∈ rest, ∀ z ∈ L1, y ≤ z := fun y hy z hz => hge1 y (List.mem_cons_of_mem x hy) z hz
    have hge2' : ∀ y ∈ rest, ∀ z ∈ L2, y ≤ z := fun y hy z hz => hge2 y (List.mem_cons_of_mem x hy) z hz
    have hge3' : ∀ y ∈ rest, ∀ z ∈ L3, y ≤ z := fun y hy z hz => hge3 y (List.mem_cons_of_mem x hy) z hz
    have hsum_lb : ∀ (A : List ℕ), (∀ z ∈ A, 1 ≤ z) → A.length ≤ A.sum := fun A hA => by
      induction A with
      | nil => simp
      | cons a as iha =>
        simp only [List.length_cons, List.sum_cons]
        have ha1 := hA a (List.mem_cons_self ..)
        have htl := iha (fun z hz => hA z (List.mem_cons_of_mem a hz))
        omega
    -- Pick a non-full bin maximizing `C_a - L_a.sum`
    have hfit_1 : L1.length < s1 →
        (L2.length < s2 → C2 - L2.sum ≤ C1 - L1.sum) →
        (L3.length < s3 → C3 - L3.sum ≤ C1 - L1.sum) → L1.sum + x ≤ C1 := by
      intro hs1 hle12 hle13
      by_contra hgt
      have hx1 : 1 ≤ x := by omega
      have hf2 : L2.length = s2 := by
        by_contra hne; have hlt : L2.length < s2 := by omega
        have := hle12 hlt; simp only [List.sum_cons] at hsum'; omega
      have hf3 : L3.length = s3 := by
        by_contra hne; have hlt : L3.length < s3 := by omega
        have := hle13 hlt; simp only [List.sum_cons] at hsum'; omega
      have hL2 : s2 ≤ L2.sum := by
        rw [← hf2]; exact hsum_lb L2 (fun z hz => le_trans hx1 (hge2 x (List.mem_cons_self ..) z hz))
      have hL3 : s3 ≤ L3.sum := by
        rw [← hf3]; exact hsum_lb L3 (fun z hz => le_trans hx1 (hge3 x (List.mem_cons_self ..) z hz))
      simp only [List.sum_cons] at hsum'
      rcases ho1 with h0 | ho1' <;> omega
    have hfit_2 : L2.length < s2 →
        (L1.length < s1 → C1 - L1.sum ≤ C2 - L2.sum) →
        (L3.length < s3 → C3 - L3.sum ≤ C2 - L2.sum) → L2.sum + x ≤ C2 := by
      intro hs2 hle21 hle23
      by_contra hgt
      have hx1 : 1 ≤ x := by omega
      have hf1 : L1.length = s1 := by
        by_contra hne; have hlt : L1.length < s1 := by omega
        have := hle21 hlt; simp only [List.sum_cons] at hsum'; omega
      have hf3 : L3.length = s3 := by
        by_contra hne; have hlt : L3.length < s3 := by omega
        have := hle23 hlt; simp only [List.sum_cons] at hsum'; omega
      have hL1 : s1 ≤ L1.sum := by
        rw [← hf1]; exact hsum_lb L1 (fun z hz => le_trans hx1 (hge1 x (List.mem_cons_self ..) z hz))
      have hL3 : s3 ≤ L3.sum := by
        rw [← hf3]; exact hsum_lb L3 (fun z hz => le_trans hx1 (hge3 x (List.mem_cons_self ..) z hz))
      simp only [List.sum_cons] at hsum'
      rcases ho2 with h0 | ho2' <;> omega
    have hfit_3 : L3.length < s3 →
        (L1.length < s1 → C1 - L1.sum ≤ C3 - L3.sum) →
        (L2.length < s2 → C2 - L2.sum ≤ C3 - L3.sum) → L3.sum + x ≤ C3 := by
      intro hs3 hle31 hle32
      by_contra hgt
      have hx1 : 1 ≤ x := by omega
      have hf1 : L1.length = s1 := by
        by_contra hne; have hlt : L1.length < s1 := by omega
        have := hle31 hlt; simp only [List.sum_cons] at hsum'; omega
      have hf2 : L2.length = s2 := by
        by_contra hne; have hlt : L2.length < s2 := by omega
        have := hle32 hlt; simp only [List.sum_cons] at hsum'; omega
      have hL1 : s1 ≤ L1.sum := by
        rw [← hf1]; exact hsum_lb L1 (fun z hz => le_trans hx1 (hge1 x (List.mem_cons_self ..) z hz))
      have hL2 : s2 ≤ L2.sum := by
        rw [← hf2]; exact hsum_lb L2 (fun z hz => le_trans hx1 (hge2 x (List.mem_cons_self ..) z hz))
      simp only [List.sum_cons] at hsum'
      rcases ho3 with h0 | ho3' <;> omega
    -- Choose the best available bin
    by_cases hp1 : L1.length < s1 ∧ (L2.length < s2 → C2 - L2.sum ≤ C1 - L1.sum) ∧
        (L3.length < s3 → C3 - L3.sum ≤ C1 - L1.sum)
    · have hc1' := hfit_1 hp1.1 hp1.2.1 hp1.2.2
      rcases ih (x :: L1) L2 L3 hpw_r hle_r (by simp; omega) h2 h3 (by simp at hlen' ⊢; omega)
          (by simp at hsum' ⊢; omega)
          (fun y hy z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx_ge y hy
            · exact hge1' y hy z hz')
          hge2' hge3' (by simp; omega) hc2 hc3 with ⟨R1, R2, R3, hr1, hr2, hr3, hrms, hrc1, hrc2, hrc3⟩
      refine ⟨R1, R2, R3, hr1, hr2, hr3, ?_, hrc1, hrc2, hrc3⟩
      rw [hrms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · by_cases hp2 : L2.length < s2 ∧ (L1.length < s1 → C1 - L1.sum ≤ C2 - L2.sum) ∧
          (L3.length < s3 → C3 - L3.sum ≤ C2 - L2.sum)
      · have hc2' := hfit_2 hp2.1 hp2.2.1 hp2.2.2
        rcases ih L1 (x :: L2) L3 hpw_r hle_r h1 (by simp; omega) h3 (by simp at hlen' ⊢; omega)
            (by simp at hsum' ⊢; omega) hge1'
            (fun y hy z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hx_ge y hy
              · exact hge2' y hy z hz')
            hge3' hc1 (by simp; omega) hc3 with ⟨R1, R2, R3, hr1, hr2, hr3, hrms, hrc1, hrc2, hrc3⟩
        refine ⟨R1, R2, R3, hr1, hr2, hr3, ?_, hrc1, hrc2, hrc3⟩
        rw [hrms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · have hp3_1 : L3.length < s3 := by
          by_contra h3f
          have h12_or : L1.length < s1 ∨ L2.length < s2 := by simp at hlen'; omega
          rcases h12_or with h1lt | h2lt
          · by_cases h2lt' : L2.length < s2
            · by_cases hcmp : C2 - L2.sum ≤ C1 - L1.sum
              · exact hp1 ⟨h1lt, fun _ => hcmp, fun h => (h3f h).elim⟩
              · exact hp2 ⟨h2lt', fun _ => by omega, fun h => (h3f h).elim⟩
            · exact hp1 ⟨h1lt, fun h => (h2lt' h).elim, fun h => (h3f h).elim⟩
          · by_cases h1lt' : L1.length < s1
            · by_cases hcmp : C2 - L2.sum ≤ C1 - L1.sum
              · exact hp1 ⟨h1lt', fun _ => hcmp, fun h => (h3f h).elim⟩
              · exact hp2 ⟨h2lt, fun _ => by omega, fun h => (h3f h).elim⟩
            · exact hp2 ⟨h2lt, fun h => (h1lt' h).elim, fun h => (h3f h).elim⟩
        have hp3_2 : L1.length < s1 → C1 - L1.sum ≤ C3 - L3.sum := fun h1lt => by
          by_contra hgt
          by_cases h2lt : L2.length < s2
          · by_cases hcmp : C2 - L2.sum ≤ C1 - L1.sum
            · exact hp1 ⟨h1lt, fun _ => hcmp, fun _ => by omega⟩
            · exact hp2 ⟨h2lt, fun _ => by omega, fun _ => by omega⟩
          · exact hp1 ⟨h1lt, fun h => (h2lt h).elim, fun _ => by omega⟩
        have hp3_3 : L2.length < s2 → C2 - L2.sum ≤ C3 - L3.sum := fun h2lt => by
          by_contra hgt
          by_cases h1lt : L1.length < s1
          · by_cases hcmp : C1 - L1.sum ≤ C2 - L2.sum
            · exact hp2 ⟨h2lt, fun _ => hcmp, fun _ => by omega⟩
            · exact hp1 ⟨h1lt, fun _ => by omega, fun _ => by omega⟩
          · exact hp2 ⟨h2lt, fun h => (h1lt h).elim, fun _ => by omega⟩
        have hc3' := hfit_3 hp3_1 hp3_2 hp3_3
        rcases ih L1 L2 (x :: L3) hpw_r hle_r h1 h2 (by simp; omega) (by simp at hlen' ⊢; omega)
            (by simp at hsum' ⊢; omega) hge1' hge2'
            (fun y hy z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hx_ge y hy
              · exact hge3' y hy z hz')
            hc1 hc2 (by simp; omega) with ⟨R1, R2, R3, hr1, hr2, hr3, hrms, hrc1, hrc2, hrc3⟩
        refine ⟨R1, R2, R3, hr1, hr2, hr3, ?_, hrc1, hrc2, hrc3⟩
        rw [hrms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel

private lemma s3_pack_co_ge2_any :
    ∀ (co : List ℕ) {m0 m1 m2 Y : ℕ},
      (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y) →
      (co.sum + 2 * Y ≤ m0 + m1 + m2 + 2 ∨ (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2)) →
      ∃ C0 C1 C2 : Multiset ℕ,
        C0 + C1 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 := by
  intro co
  induction co with
  | nil =>
    intro m0 m1 m2 Y _ _; exact ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | cons y rest ih =>
    intro m0 m1 m2 Y hbd hcond
    have hy := hbd y (List.mem_cons_self ..)
    have hbd_r : ∀ z ∈ rest, 2 ≤ z ∧ z ≤ Y := fun z hz => hbd z (List.mem_cons_of_mem y hz)
    rcases hcond with hgap | ⟨rfl, h2⟩
    · have hfit : y ≤ m0 ∨ y ≤ m1 ∨ y ≤ m2 := by
        simp only [List.sum_cons] at hgap; omega
      rcases hfit with h0 | h1 | h2'
      · rcases ih (m0 := m0 - y) (m1 := m1) (m2 := m2) hbd_r
            (Or.inl (by simp only [List.sum_cons] at hgap; omega)) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨y ::ₘ C0, C1, C2, ?_, by simp; omega, hs1, hs2⟩
        rw [Multiset.cons_add, Multiset.cons_add, hms]; simp
      · rcases ih (m0 := m0) (m1 := m1 - y) (m2 := m2) hbd_r
            (Or.inl (by simp only [List.sum_cons] at hgap; omega)) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨C0, y ::ₘ C1, C2, ?_, hs0, by simp; omega, hs2⟩
        rw [Multiset.add_cons, Multiset.cons_add, hms]; simp
      · rcases ih (m0 := m0) (m1 := m1) (m2 := m2 - y) hbd_r
            (Or.inl (by simp only [List.sum_cons] at hgap; omega)) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨C0, C1, y ::ₘ C2, ?_, hs0, hs1, by simp; omega⟩
        rw [Multiset.add_cons, hms]; simp
    · have hy2 : y = 2 := by omega
      subst hy2
      have hfit : 2 ≤ m0 ∨ 2 ≤ m1 ∨ 2 ≤ m2 := by simp at h2; omega
      rcases hfit with h0 | h1 | h2'
      · rcases ih (m0 := m0 - 2) (m1 := m1) (m2 := m2) hbd_r
            (Or.inr ⟨rfl, by simp at h2; omega⟩) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨2 ::ₘ C0, C1, C2, ?_, by simp; omega, hs1, hs2⟩
        rw [Multiset.cons_add, Multiset.cons_add, hms]; simp
      · rcases ih (m0 := m0) (m1 := m1 - 2) (m2 := m2) hbd_r
            (Or.inr ⟨rfl, by simp at h2; omega⟩) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨C0, 2 ::ₘ C1, C2, ?_, hs0, by simp; omega, hs2⟩
        rw [Multiset.add_cons, Multiset.cons_add, hms]; simp
      · rcases ih (m0 := m0) (m1 := m1) (m2 := m2 - 2) hbd_r
            (Or.inr ⟨rfl, by simp at h2; omega⟩) with ⟨C0, C1, C2, hms, hs0, hs1, hs2⟩
        refine ⟨C0, C1, 2 ::ₘ C2, ?_, hs0, hs1, by simp; omega⟩
        rw [Multiset.add_cons, hms]; simp

private lemma fin_of_three_lists {l₁ l₂ l₃ M : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (v0 : ℕ) (L1 L2 L3 : List ℕ)
    (hL1 : L1.length = l₁ - 1) (hL2 : L2.length = l₂ - 1) (hL3 : L3.length = l₃ - 1) :
    ∃ f : Fin M → ℕ,
      f ⟨0, by omega⟩ = v0 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i) = L1.sum ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), f i) = L2.sum ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), f i) = L3.sum ∧
      (∑ i : Fin M, f i) = v0 + L1.sum + L2.sum + L3.sum ∧
      (List.ofFn (fun i : Fin M => (if i.val = 0 then 3 else 2) + f i) : Multiset ℕ) =
        (3 + v0) ::ₘ ((L1.map (· + 2) : Multiset ℕ) + (L2.map (· + 2) : Multiset ℕ) +
          (L3.map (· + 2) : Multiset ℕ)) := by
  let L : List ℕ := v0 :: (L1 ++ L2 ++ L3)
  have hLlen : L.length = M := by simp [L, hL1, hL2, hL3]; omega
  let f : Fin M → ℕ := fun i => L[i.val]'(by omega)
  have hf_list : List.ofFn f = L := by
    apply List.ext_getElem (by simp [hLlen])
    intro i hi1 hi2; simp [f]
  have hf0 : f ⟨0, by omega⟩ = v0 := rfl
  have hget_L1 : ∀ k (hk : k < l₁ - 1), f ⟨1 + k, by omega⟩ = L1[k]'(by omega) := fun k hk => by
    dsimp only [f, L]
    have hi : 1 + k = k + 1 := by omega
    simp only [hi, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hL1]; omega),
      List.getElem_append_left (by omega)]
  have hget_L2 : ∀ k (hk : k < l₂ - 1), f ⟨l₁ + k, by omega⟩ = L2[k]'(by omega) := fun k hk => by
    dsimp only [f, L]
    have hi : l₁ + k = (l₁ - 1 + k) + 1 := by omega
    simp only [hi, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hL1, hL2]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hget_L3 : ∀ k (hk : k < l₃ - 1),
      f ⟨l₁ + l₂ - 1 + k, by omega⟩ = L3[k]'(by omega) := fun k hk => by
    dsimp only [f, L]
    have hi : l₁ + l₂ - 1 + k = (l₁ - 1 + (l₂ - 1) + k) + 1 := by omega
    simp only [hi, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp [hL1, hL2])]
    congr 1; simp [hL1, hL2]
  have hsum_L1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i) =
      L1.sum := by
    let e : Fin (l₁ - 1) → Fin M := fun k => ⟨1 + k.val, by omega⟩
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i =
        ∑ k : Fin (l₁ - 1), f (e k) := by
      symm
      refine Finset.sum_nbij e (fun k _ => by simp [e]; omega)
        (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [e] at this; omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp [e]; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have heq : ∑ k : Fin (l₁ - 1), f (e k) = ∑ k : Fin L1.length, L1[k.val] := by
      rw [← Equiv.sum_comp (finCongr hL1.symm)]
      exact Finset.sum_congr rfl (fun k _ => hget_L1 k.val k.isLt)
    rw [heq, Fin.sum_univ_getElem]
  have hsum_L2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), f i) =
      L2.sum := by
    let e : Fin (l₂ - 1) → Fin M := fun k => ⟨l₁ + k.val, by omega⟩
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), f i =
        ∑ k : Fin (l₂ - 1), f (e k) := by
      symm
      refine Finset.sum_nbij e (fun k _ => by simp [e]; omega)
        (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [e] at this; omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - l₁, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp [e]; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have heq : ∑ k : Fin (l₂ - 1), f (e k) = ∑ k : Fin L2.length, L2[k.val] := by
      rw [← Equiv.sum_comp (finCongr hL2.symm)]
      exact Finset.sum_congr rfl (fun k _ => hget_L2 k.val k.isLt)
    rw [heq, Fin.sum_univ_getElem]
  have hsum_L3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), f i) =
      L3.sum := by
    let e : Fin (l₃ - 1) → Fin M := fun k => ⟨l₁ + l₂ - 1 + k.val, by omega⟩
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), f i =
        ∑ k : Fin (l₃ - 1), f (e k) := by
      symm
      refine Finset.sum_nbij e (fun k _ => by simp [e]; omega)
        (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [e] at this; omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - (l₁ + l₂ - 1), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp [e]; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have heq : ∑ k : Fin (l₃ - 1), f (e k) = ∑ k : Fin L3.length, L3[k.val] := by
      rw [← Equiv.sum_comp (finCongr hL3.symm)]
      exact Finset.sum_congr rfl (fun k _ => hget_L3 k.val k.isLt)
    rw [heq, Fin.sum_univ_getElem]
  have htot : ∑ i : Fin M, f i = v0 + L1.sum + L2.sum + L3.sum := by
    have h1 : (List.ofFn f).sum = ∑ i : Fin M, f i := List.sum_ofFn
    rw [← h1, hf_list]; simp [L]; omega
  have hofFn : List.ofFn (fun i : Fin M => (if i.val = 0 then 3 else 2) + f i) =
      (3 + v0) :: ((L1 ++ L2 ++ L3).map (· + 2)) := by
    apply List.ext_getElem (by simp [hL1, hL2, hL3]; omega)
    intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases h0 : i = 0
    · subst h0; simp [f, L]
    · simp only [h0, ↓reduceIte]
      have hpos : ∃ k, i = k + 1 := Nat.exists_eq_succ_of_ne_zero h0
      rcases hpos with ⟨k, rfl⟩
      simp only [List.getElem_cons_succ, List.getElem_map]
      dsimp only [f, L]; simp only [List.getElem_cons_succ]; omega
  refine ⟨f, hf0, hsum_L1, hsum_L2, hsum_L3, htot, ?_⟩
  rw [hofFn, List.map_append, List.map_append]
  simp only [← Multiset.cons_coe, Multiset.coe_add]

private lemma s3_pack_co_le3_mod3 (co : List ℕ) {m0 m1 m2 : ℕ}
    (hbd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3)
    (hgap : co.sum + 3 ≤ m0 + m1 + m2)
    (hmod : ¬ (m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2)) :
    ∃ C0 C1 C2 : Multiset ℕ,
      C0 + C1 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 := by
  let c3 := co.count 3
  let c2 := co.count 2
  have hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.coe_count]
    by_cases hx3 : x = 3
    · subst hx3; simp [c3]
    · by_cases hx2 : x = 2
      · subst hx2; simp [c2]
      · simp [Ne.symm hx3, Ne.symm hx2]
        exact List.count_eq_zero.mpr (fun hx => by have := hbd x hx; omega)
  have hco_sum : co.sum = 3 * c3 + 2 * c2 := by
    have := congrArg Multiset.sum hco_ms; simp at this; omega
  have hc3_le : c3 ≤ m0 / 3 + m1 / 3 + m2 / 3 := by clear * - hco_sum hgap hmod; omega
  obtain ⟨a0, ha0_c, ha0_m, ha0_eq⟩ : ∃ a0, a0 ≤ c3 ∧ a0 ≤ m0 / 3 ∧ (a0 = c3 ∨ a0 = m0 / 3) :=
    ⟨min c3 (m0 / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨a1, ha1_c, ha1_m, ha1_eq⟩ :
      ∃ a1, a1 ≤ c3 - a0 ∧ a1 ≤ m1 / 3 ∧ (a1 = c3 - a0 ∨ a1 = m1 / 3) :=
    ⟨min (c3 - a0) (m1 / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  have ha0 : 3 * a0 ≤ m0 := by clear * - ha0_m; omega
  have ha1 : 3 * a1 ≤ m1 := by clear * - ha1_m; omega
  have ha2 : 3 * (c3 - a0 - a1) ≤ m2 := by
    rcases ha0_eq with rfl | rfl <;> rcases ha1_eq with rfl | rfl <;>
      clear * - ha0_c ha0_m ha1_c ha1_m hc3_le <;> omega
  have ha_sum : a0 + a1 + (c3 - a0 - a1) = c3 := by clear * - ha0_c ha1_c; omega
  have hr_sum : 2 * c2 + 3 ≤ (m0 - 3 * a0) + (m1 - 3 * a1) + (m2 - 3 * (c3 - a0 - a1)) := by
    clear * - hco_sum hgap ha0 ha1 ha2 ha_sum; omega
  have hc2_le : c2 ≤ (m0 - 3 * a0) / 2 + (m1 - 3 * a1) / 2 + (m2 - 3 * (c3 - a0 - a1)) / 2 := by
    clear * - hr_sum; omega
  obtain ⟨b0, hb0_c, hb0_m, hb0_eq⟩ :
      ∃ b0, b0 ≤ c2 ∧ b0 ≤ (m0 - 3 * a0) / 2 ∧ (b0 = c2 ∨ b0 = (m0 - 3 * a0) / 2) :=
    ⟨min c2 ((m0 - 3 * a0) / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨b1, hb1_c, hb1_m, hb1_eq⟩ :
      ∃ b1, b1 ≤ c2 - b0 ∧ b1 ≤ (m1 - 3 * a1) / 2 ∧ (b1 = c2 - b0 ∨ b1 = (m1 - 3 * a1) / 2) :=
    ⟨min (c2 - b0) ((m1 - 3 * a1) / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  have hb2 : 2 * (c2 - b0 - b1) ≤ m2 - 3 * (c3 - a0 - a1) := by
    rcases hb0_eq with rfl | rfl <;> rcases hb1_eq with rfl | rfl <;>
      clear * - hb0_c hb0_m hb1_c hb1_m hc2_le <;> omega
  refine ⟨Multiset.replicate a0 3 + Multiset.replicate b0 2,
          Multiset.replicate a1 3 + Multiset.replicate b1 2,
          Multiset.replicate (c3 - a0 - a1) 3 + Multiset.replicate (c2 - b0 - b1) 2, ?_, ?_, ?_, ?_⟩
  · rw [hco_ms]
    have hr3 : Multiset.replicate a0 3 + Multiset.replicate a1 3 +
        Multiset.replicate (c3 - a0 - a1) 3 = Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ha_sum]
    have hr2 : Multiset.replicate b0 2 + Multiset.replicate b1 2 +
        Multiset.replicate (c2 - b0 - b1) 2 = Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; clear * - hb0_c hb1_c; omega
    calc (Multiset.replicate a0 3 + Multiset.replicate b0 2) +
          (Multiset.replicate a1 3 + Multiset.replicate b1 2) +
          (Multiset.replicate (c3 - a0 - a1) 3 + Multiset.replicate (c2 - b0 - b1) 2)
        = (Multiset.replicate a0 3 + Multiset.replicate a1 3 +
            Multiset.replicate (c3 - a0 - a1) 3) +
          (Multiset.replicate b0 2 + Multiset.replicate b1 2 +
            Multiset.replicate (c2 - b0 - b1) 2) := by abel
      _ = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by rw [hr3, hr2]
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - ha0 hb0_m; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - ha1 hb1_m; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - ha2 hb2; omega

private lemma s3_thetaWB_s0_from_split {d l₁ l₂ l₃ M p q t eb0 ec0 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    {Lb1 Lb2 Lb3 Lc1 Lc2 Lc3 : List ℕ} {C0 C1 C2 : Multiset ℕ}
    (hb1l : Lb1.length = l₁ - 1) (hb2l : Lb2.length = l₂ - 1) (hb3l : Lb3.length = l₃ - 1)
    (hc1l : Lc1.length = l₁ - 1) (hc2l : Lc2.length = l₂ - 1) (hc3l : Lc3.length = l₃ - 1)
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ t - (l₁ + l₃ - 1))
    (hS1 : C1.sum ≤ p - (l₁ + l₂ - 1))
    (hS2 : C2.sum ≤ q - (l₂ + l₃ - 1))
    (hsum_b : eb0 + Lb1.sum + Lb2.sum + Lb3.sum = C0.card + C1.card + C2.card + c1)
    (hsum_c : ec0 + Lc1.sum + Lc2.sum + Lc3.sum + c1 =
      (t - (l₁ + l₃ - 1) - C0.sum) + (p - (l₁ + l₂ - 1) - C1.sum) + (q - (l₂ + l₃ - 1) - C2.sum))
    (hPb1 : Lb1.sum + C2.card ≤ eb0 + Lb1.sum + Lb2.sum + Lb3.sum)
    (hPb2 : Lb2.sum + C0.card ≤ eb0 + Lb1.sum + Lb2.sum + Lb3.sum)
    (hPb3 : Lb3.sum + C1.card ≤ eb0 + Lb1.sum + Lb2.sum + Lb3.sum)
    (hPc1 : Lc1.sum ≤ (t - (l₁ + l₃ - 1) - C0.sum) + (p - (l₁ + l₂ - 1) - C1.sum))
    (hPc2 : Lc2.sum ≤ (p - (l₁ + l₂ - 1) - C1.sum) + (q - (l₂ + l₃ - 1) - C2.sum))
    (hPc3 : Lc3.sum ≤ (q - (l₂ + l₃ - 1) - C2.sum) + (t - (l₁ + l₃ - 1) - C0.sum))
    (hPbc1 : Lb1.sum + Lc1.sum ≤
      (t - (l₁ + l₃ - 1) - (C0.sum - C0.card)) + (p - (l₁ + l₂ - 1) - (C1.sum - C1.card)))
    (hPbc2 : Lb2.sum + Lc2.sum ≤
      (p - (l₁ + l₂ - 1) - (C1.sum - C1.card)) + (q - (l₂ + l₃ - 1) - (C2.sum - C2.card)))
    (hPbc3 : Lb3.sum + Lc3.sum ≤
      (q - (l₂ + l₃ - 1) - (C2.sum - C2.card)) + (t - (l₁ + l₃ - 1) - (C0.sum - C0.card)))
    (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ ((Lb1.map (· + 2) : Multiset ℕ) + (Lb2.map (· + 2) : Multiset ℕ) +
          (Lb3.map (· + 2) : Multiset ℕ)) +
        Multiset.replicate
          ((t - (l₁ + l₃ - 1) - C0.card) + (p - (l₁ + l₂ - 1) - C1.card) +
            (q - (l₂ + l₃ - 1) - C2.card) - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ ((Lc1.map (· + 2) : Multiset ℕ) + (Lc2.map (· + 2) : Multiset ℕ) +
          (Lc3.map (· + 2) : Multiset ℕ)) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases thetaWB_facesState hl₁ hl₂ hl₃ with ⟨adj, _, _, _, _, _, _, _, _, hth⟩
  have hM' : l₁ + l₂ + l₃ - 2 = M := hM.symm
  subst hM'
  rcases fin_of_three_lists hl₁ hl₂ hl₃ rfl eb0 Lb1 Lb2 Lb3 hb1l hb2l hb3l with
    ⟨eb, _, heb1, heb2, heb3, hebtot, hebof⟩
  rcases fin_of_three_lists hl₁ hl₂ hl₃ rfl ec0 Lc1 Lc2 Lc3 hc1l hc2l hc3l with
    ⟨ec, _, hec1, hec2, hec3, hectot, hecof⟩
  let m0 := t - (l₁ + l₃ - 1)
  let m1 := p - (l₁ + l₂ - 1)
  let m2 := q - (l₂ + l₃ - 1)
  have hres := thetaWB_hall3_collapse (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c1) (ec := ec)
    hl₁ hl₂ hl₃ rfl hth hC0pos hC1pos hC2pos hS0 hS1 hS2
    (hebtot.trans hsum_b) (by dsimp only [m0, m1, m2]; rw [hectot]; exact hsum_c)
    (by rw [heb1, hebtot]; exact hPb1) (by rw [heb2, hebtot]; exact hPb2)
    (by rw [heb3, hebtot]; exact hPb3)
    (by rw [hec1]; exact hPc1) (by rw [hec2]; exact hPc2) (by rw [hec3]; exact hPc3)
    (by rw [heb1, hec1]; exact hPbc1) (by rw [heb2, hec2]; exact hPbc2)
    (by rw [heb3, hec3]; exact hPbc3)
  have hdtot : 2 * (l₁ + l₂ + l₃ - 2) + 1 + m0 + m1 + m2 = d := by
    dsimp only [m0, m1, m2]; clear * - hl₁ hl₂ hl₃ hF0 hF1 hF2 hd; omega
  refine realizable_cast hdtot ?_
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have ht0 : l₁ + l₃ - 1 + m0 = t := by dsimp only [m0]; clear * - hF0; omega
    have hp0 : l₁ + l₂ - 1 + m1 = p := by dsimp only [m1]; clear * - hF1; omega
    have hq0 : l₂ + l₃ - 1 + m2 = q := by dsimp only [m2]; clear * - hF2; omega
    rw [hfx, ht0, hp0, hq0]
  · rw [hfy, hebof, add_zero]
  · rw [hfz, hecof, add_zero]

private lemma s3_greedy_b_caps {l₁ l₂ l₃ m0 m1 m2 s0 s1 s2 k0 k1 k2 eb0 ebs ec0 ecs c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (hS0 : s0 ≤ m0) (hS1 : s1 ≤ m1) (hS2 : s2 ≤ m2)
    (hk0 : k0 ≤ s0) (hk1 : k1 ≤ s1) (hk2 : k2 ≤ s2)
    (hsum_b : eb0 + ebs = k0 + k1 + k2 + c1)
    (hsum_c : ec0 + ecs + c1 = (m0 - s0) + (m1 - s1) + (m2 - s2))
    (hM0_lt : l₂ = 1 ∨ m0 - (s0 - k0) ≤ l₁ + l₃ - 2)
    (hM1_lt : l₃ = 1 ∨ m1 - (s1 - k1) ≤ l₁ + l₂ - 2)
    (hM2_lt : l₁ = 1 ∨ m2 - (s2 - k2) ≤ l₂ + l₃ - 2) :
    let sb := eb0 + ebs
    let M0 := m0 - (s0 - k0); let M1 := m1 - (s1 - k1); let M2 := m2 - (s2 - k2)
    let Cb1 := min (sb - k2) (M0 + M1)
    let Cb2 := min (sb - k0) (M1 + M2)
    let Cb3 := min (sb - k1) (M2 + M0)
    ebs + (eb0 + 1) ≤ Cb1 + Cb2 + 1 ∧
    ebs + (eb0 + 1) ≤ Cb2 + Cb3 + 1 ∧
    ebs + (eb0 + 1) ≤ Cb3 + Cb1 + 1 ∧
    (l₁ - 1 = 0 ∨ ebs ≤ Cb1 + (l₂ - 1) + (l₃ - 1)) ∧
    (l₂ - 1 = 0 ∨ ebs ≤ Cb2 + (l₁ - 1) + (l₃ - 1)) ∧
    (l₃ - 1 = 0 ∨ ebs ≤ Cb3 + (l₁ - 1) + (l₂ - 1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c; omega
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c; omega
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c; omega
  · rcases hM2_lt with h1 | hlt
    · left; clear * - h1; omega
    · right; clear * - hl₂ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hlt; omega
  · rcases hM0_lt with h2 | hlt
    · left; clear * - h2; omega
    · right; clear * - hl₁ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hlt; omega
  · rcases hM1_lt with h3 | hlt
    · left; clear * - h3; omega
    · right; clear * - hl₁ hl₂ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hlt; omega

private lemma s3_greedy_c_caps {l₁ l₂ l₃ m0 m1 m2 s0 s1 s2 k0 k1 k2 eb0 ebs ec0 ecs c1 lb1 lb2 lb3 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (hS0 : s0 ≤ m0) (hS1 : s1 ≤ m1) (hS2 : s2 ≤ m2)
    (hk0 : k0 ≤ s0) (hk1 : k1 ≤ s1) (hk2 : k2 ≤ s2)
    (hsum_b : eb0 + ebs = k0 + k1 + k2 + c1)
    (hsum_c : ec0 + ecs + c1 = (m0 - s0) + (m1 - s1) + (m2 - s2))
    (hbsum : lb1 + lb2 + lb3 = ebs)
    (hLb1_l : lb1 ≤ eb0 + ebs - k2) (hLb1_r : lb1 ≤ m0 - (s0 - k0) + (m1 - (s1 - k1)))
    (hLb2_l : lb2 ≤ eb0 + ebs - k0) (hLb2_r : lb2 ≤ m1 - (s1 - k1) + (m2 - (s2 - k2)))
    (hLb3_l : lb3 ≤ eb0 + ebs - k1) (hLb3_r : lb3 ≤ m2 - (s2 - k2) + (m0 - (s0 - k0)))
    (hM0_lt : l₂ = 1 ∨ m0 - (s0 - k0) ≤ l₁ + l₃ - 2)
    (hM1_lt : l₃ = 1 ∨ m1 - (s1 - k1) ≤ l₁ + l₂ - 2)
    (hM2_lt : l₁ = 1 ∨ m2 - (s2 - k2) ≤ l₂ + l₃ - 2) :
    let e0 := m0 - s0; let e1 := m1 - s1; let e2 := m2 - s2
    let M0 := m0 - (s0 - k0); let M1 := m1 - (s1 - k1); let M2 := m2 - (s2 - k2)
    let Cc1 := min (e0 + e1) (M0 + M1 - lb1)
    let Cc2 := min (e1 + e2) (M1 + M2 - lb2)
    let Cc3 := min (e2 + e0) (M2 + M0 - lb3)
    ecs + (ec0 + 1) ≤ Cc1 + Cc2 + 1 ∧
    ecs + (ec0 + 1) ≤ Cc2 + Cc3 + 1 ∧
    ecs + (ec0 + 1) ≤ Cc3 + Cc1 + 1 ∧
    (l₁ - 1 = 0 ∨ ecs ≤ Cc1 + (l₂ - 1) + (l₃ - 1)) ∧
    (l₂ - 1 = 0 ∨ ecs ≤ Cc2 + (l₁ - 1) + (l₃ - 1)) ∧
    (l₃ - 1 = 0 ∨ ecs ≤ Cc3 + (l₁ - 1) + (l₂ - 1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb1_l hLb1_r hLb2_l hLb2_r; omega
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb2_l hLb2_r hLb3_l hLb3_r; omega
  · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb3_l hLb3_r hLb1_l hLb1_r; omega
  · rcases hM2_lt with h1 | hlt
    · left; clear * - h1; omega
    · right; clear * - hl₂ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb1_r hlt; omega
  · rcases hM0_lt with h2 | hlt
    · left; clear * - h2; omega
    · right; clear * - hl₁ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb2_r hlt; omega
  · rcases hM1_lt with h3 | hlt
    · left; clear * - h3; omega
    · right; clear * - hl₁ hl₂ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum hLb3_r hlt; omega

private lemma s3_thetaWB_s0_greedy_core {d l₁ l₂ l₃ M p q t eb0 ec0 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    {eb_int ec_int : List ℕ} {C0 C1 C2 : Multiset ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ t - (l₁ + l₃ - 1))
    (hS1 : C1.sum ≤ p - (l₁ + l₂ - 1))
    (hS2 : C2.sum ≤ q - (l₂ + l₃ - 1))
    (hsum_b : eb0 + eb_int.sum = C0.card + C1.card + C2.card + c1)
    (hsum_c : ec0 + ec_int.sum + c1 =
      (t - (l₁ + l₃ - 1) - C0.sum) + (p - (l₁ + l₂ - 1) - C1.sum) + (q - (l₂ + l₃ - 1) - C2.sum))
    (hM0_lt : l₂ = 1 ∨ t - (l₁ + l₃ - 1) - (C0.sum - C0.card) ≤ l₁ + l₃ - 2)
    (hM1_lt : l₃ = 1 ∨ p - (l₁ + l₂ - 1) - (C1.sum - C1.card) ≤ l₁ + l₂ - 2)
    (hM2_lt : l₁ = 1 ∨ q - (l₂ + l₃ - 1) - (C2.sum - C2.card) ≤ l₂ + l₃ - 2)
    (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate
          ((t - (l₁ + l₃ - 1) - C0.card) + (p - (l₁ + l₂ - 1) - C1.card) +
            (q - (l₂ + l₃ - 1) - C2.card) - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0 : C0.card ≤ C0.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) (fun y hy => hC0pos y hy)
  have hk1 : C1.card ≤ C1.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C1) (a := 1) (fun y hy => hC1pos y hy)
  have hk2 : C2.card ≤ C2.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) (fun y hy => hC2pos y hy)
  rcases s3_greedy_b_caps hl₁ hl₂ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hM0_lt hM1_lt hM2_lt with
    ⟨hCb12, hCb23, hCb31, hob1, hob2, hob3⟩
  rcases s3_pack3_greedy eb_int hbpw (by clear * - hl₁ hl₂ hl₃ hM hblen; omega) hbdom
      hCb12 hCb23 hCb31 hob1 hob2 hob3 with
    ⟨Lb1, Lb2, Lb3, hb1l, hb2l, hb3l, hbms, hLb1, hLb2, hLb3⟩
  have hbsum : Lb1.sum + Lb2.sum + Lb3.sum = eb_int.sum := by
    have := congrArg Multiset.sum hbms; simp at this; omega
  have hLb1_l := le_trans hLb1 (Nat.min_le_left _ _)
  have hLb1_r := le_trans hLb1 (Nat.min_le_right _ _)
  have hLb2_l := le_trans hLb2 (Nat.min_le_left _ _)
  have hLb2_r := le_trans hLb2 (Nat.min_le_right _ _)
  have hLb3_l := le_trans hLb3 (Nat.min_le_left _ _)
  have hLb3_r := le_trans hLb3 (Nat.min_le_right _ _)
  rcases s3_greedy_c_caps hl₁ hl₂ hl₃ hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbsum
      hLb1_l hLb1_r hLb2_l hLb2_r hLb3_l hLb3_r hM0_lt hM1_lt hM2_lt with
    ⟨hCc12, hCc23, hCc31, hoc1, hoc2, hoc3⟩
  rcases s3_pack3_greedy ec_int hcpw (by clear * - hl₁ hl₂ hl₃ hM hclen; omega) hcdom
      hCc12 hCc23 hCc31 hoc1 hoc2 hoc3 with
    ⟨Lc1, Lc2, Lc3, hc1l, hc2l, hc3l, hcms, hLc1, hLc2, hLc3⟩
  have hcsum : Lc1.sum + Lc2.sum + Lc3.sum = ec_int.sum := by
    have := congrArg Multiset.sum hcms; simp at this; omega
  have hLc1_l := le_trans hLc1 (Nat.min_le_left _ _)
  have hLc1_r := le_trans hLc1 (Nat.min_le_right _ _)
  have hLc2_l := le_trans hLc2 (Nat.min_le_left _ _)
  have hLc2_r := le_trans hLc2 (Nat.min_le_right _ _)
  have hLc3_l := le_trans hLc3 (Nat.min_le_left _ _)
  have hLc3_r := le_trans hLc3 (Nat.min_le_right _ _)
  have hres := s3_thetaWB_s0_from_split (eb0 := eb0) (ec0 := ec0) (c1 := c1)
    hl₁ hl₂ hl₃ hM hF0 hF1 hF2
    hb1l hb2l hb3l hc1l hc2l hc3l hC0pos hC1pos hC2pos hS0 hS1 hS2
    (by clear * - hbsum hsum_b; omega) (by clear * - hcsum hsum_c; omega)
    (by clear * - hLb1_l hbsum hsum_b; omega)
    (by clear * - hLb2_l hbsum hsum_b; omega)
    (by clear * - hLb3_l hbsum hsum_b; omega)
    hLc1_l hLc2_l hLc3_l
    (by clear * - hLb1_r hLc1_r; omega)
    (by clear * - hLb2_r hLc2_r; omega)
    (by clear * - hLb3_r hLc3_r; omega) hd
  have hmap_b : (Lb1.map (· + 2) : Multiset ℕ) + (Lb2.map (· + 2) : Multiset ℕ) +
      (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    have h1 := congrArg (Multiset.map (· + 2)) hbms
    simpa [Multiset.map_add] using h1
  have hmap_c : (Lc1.map (· + 2) : Multiset ℕ) + (Lc2.map (· + 2) : Multiset ℕ) +
      (Lc3.map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
    have h1 := congrArg (Multiset.map (· + 2)) hcms
    simpa [Multiset.map_add] using h1
  rwa [hmap_b, hmap_c] at hres

private lemma s3_pack_co_2bin :
    ∀ (co : List ℕ) {rm0 rm1 rm2 k0 k1 k2 Y c1 : ℕ},
      List.Pairwise (· ≥ ·) co → (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y) →
      2 ≤ Y → 1 ≤ c1 → rm1 ≤ Y - 1 →
      rm2 ≤ rm0 + rm1 → rm1 ≤ rm0 + rm2 + c1 →
      k2 ≤ k0 + k1 → k1 ≤ k0 + k2 →
      rm2 + k2 ≤ (rm0 + k0) + (rm1 + k1) →
      rm1 + k1 ≤ (rm0 + k0) + (rm2 + k2) →
      ((3 ≤ Y ∧ co.sum + 2 * Y ≤ rm0 + rm1 + rm2 + 2) ∨
        (Y = 2 ∧ co.length ≤ rm0 / 2 + rm2 / 2)) →
      ∃ C0 C2 : Multiset ℕ,
        C0 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ rm0 ∧ C2.sum ≤ rm2 ∧
        (rm2 - C2.sum) ≤ (rm0 - C0.sum) + rm1 + c1 ∧
        rm1 ≤ (rm0 - C0.sum) + (rm2 - C2.sum) + c1 ∧
        (rm2 - C2.sum) + (k2 + C2.card) ≤ ((rm0 - C0.sum) + (k0 + C0.card)) + (rm1 + k1) ∧
        (co.sum + 2 ≤ rm0 + rm1 + rm2 → rm2 + k2 + 1 ≤ (rm0 + k0) + (rm1 + k1) →
          (rm2 - C2.sum) + (k2 + C2.card) + 1 ≤ ((rm0 - C0.sum) + (k0 + C0.card)) + (rm1 + k1)) ∧
        (rm1 + k1) ≤ ((rm0 - C0.sum) + (k0 + C0.card)) + ((rm2 - C2.sum) + (k2 + C2.card)) ∧
        k2 + C2.card ≤ (k0 + C0.card) + k1 + 1 ∧
        k1 ≤ (k0 + C0.card) + (k2 + C2.card) := by
  intro co
  induction co using List.twoStepInduction with
  | nil =>
    intro rm0 rm1 rm2 k0 k1 k2 Y c1 _ _ _ _ _ hr2 hr1 hk2 hk1 hM2 hM1 _
    exact ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, by simp; omega, by simp; omega,
      by simp; omega, fun _ hs => by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  | singleton y =>
    intro rm0 rm1 rm2 k0 k1 k2 Y c1 _ hbd hY2 hc1 hrm1 hr2 hr1 hk2 hk1 hM2 hM1 hgap
    have hy := hbd y (by simp)
    by_cases h2 : y ≤ rm2
    · refine ⟨0, {y}, by simp, Nat.zero_le _, by simpa using h2, ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, ?_⟩
      · simp; omega
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; omega
      · simp; omega
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; omega
      · simp; omega
    · have h0 : y ≤ rm0 := by
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      refine ⟨{y}, 0, by simp, by simpa using h0, Nat.zero_le _, ?_, ?_, ?_, fun hg2 _ => ?_, ?_, ?_, ?_⟩
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp at hg2 ⊢; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      · simp; omega
      · simp; omega
  | cons_cons a b rest ih =>
    intro rm0 rm1 rm2 k0 k1 k2 Y c1 hpw hbd hY2 hc1 hrm1 hr2 hr1 hk2 hk1 hM2 hM1 hgap
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hpw_r : List.Pairwise (· ≥ ·) rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
    have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    have hbd_r : ∀ z ∈ rest, 2 ≤ z ∧ z ≤ Y := fun z hz => hbd z (by simp [hz])
    by_cases h2a : a ≤ rm2
    · have h0b : b ≤ rm0 := by
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      have hgap' : (3 ≤ Y ∧ rest.sum + 2 * Y ≤ (rm0 - b) + rm1 + (rm2 - a) + 2) ∨
          (Y = 2 ∧ rest.length ≤ (rm0 - b) / 2 + (rm2 - a) / 2) := by
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
        · left; simp at hg; exact ⟨hY3, by omega⟩
        · right; simp at hg; exact ⟨rfl, by omega⟩
      rcases ih (rm0 := rm0 - b) (rm1 := rm1) (rm2 := rm2 - a)
          (k0 := k0 + 1) (k1 := k1) (k2 := k2 + 1) hpw_r hbd_r hY2 hc1 hrm1
          (by omega)
          (by rcases hgap' with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega)
          (by omega) (by omega) (by omega)
          (by rcases hgap' with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega)
          hgap' with ⟨C0, C2, hms, hs0, hs2, h1, h2, h3, h3s, h4, h5, h6⟩
      refine ⟨b ::ₘ C0, a ::ₘ C2, ?_, by simp; omega, by simp; omega, ?_, ?_, ?_, fun hg2 hs => ?_, ?_, ?_, ?_⟩
      · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
        calc ({b} : Multiset ℕ) + C0 + ({a} + C2)
            = {a} + ({b} + (C0 + C2)) := by abel
          _ = {a} + ({b} + rest) := by rw [hms]
      · simp only [Multiset.sum_cons]; clear * - h1 h0b h2a hs0 hs2; omega
      · simp only [Multiset.sum_cons]; clear * - h2 h0b h2a hs0 hs2; omega
      · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3 h0b h2a hs0 hs2; omega
      · have h3s' := h3s (by simp at hg2; omega) (by omega)
        simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3s' h0b h2a hs0 hs2; omega
      · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h4 h0b h2a hs0 hs2; omega
      · simp only [Multiset.card_cons]; clear * - h5; omega
      · simp only [Multiset.card_cons]; clear * - h6; omega
    · -- Dump all of `a :: b :: rest` into Face 0!
      have hC0sum : ((a :: b :: rest : List ℕ) : Multiset ℕ).sum = (a :: b :: rest).sum := by simp
      have hC0card : ((a :: b :: rest : List ℕ) : Multiset ℕ).card = rest.length + 2 := by simp
      have h2sum : Y = 2 → (a :: b :: rest).sum = 2 * (rest.length + 2) := fun hY => by
        subst hY
        have hlen : ∀ (L : List ℕ), (∀ z ∈ L, z = 2) → L.sum = 2 * L.length := fun L hL => by
          induction L with
          | nil => simp
          | cons u us ihu =>
            have hu := hL u (by simp)
            have ht := ihu (fun z hz => hL z (by simp [hz]))
            simp; omega
        simpa using hlen (a :: b :: rest) (fun z hz => by have := hbd z hz; omega)
      have hfit0 : (a :: b :: rest).sum ≤ rm0 := by
        rcases hgap with ⟨hY3, hg⟩ | ⟨hY, hg⟩
        · omega
        · have hs := h2sum hY; simp at hg; omega
      refine ⟨(a :: b :: rest : List ℕ), 0, by simp, by rw [hC0sum]; exact hfit0, Nat.zero_le _,
        ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, ?_⟩
      · rw [hC0sum]; simp only [Multiset.sum_zero, Nat.sub_zero]
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · rw [hC0sum]; simp only [Multiset.sum_zero, Nat.sub_zero]
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
        rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · rw [hC0card]; simp only [Multiset.card_zero, add_zero]; omega
      · rw [hC0card]; simp only [Multiset.card_zero, add_zero]; omega

private lemma s3_pack_co_ge2_bal :
    ∀ (co : List ℕ) {rm0 rm1 rm2 k12 Y c1 : ℕ},
      List.Pairwise (· ≥ ·) co → (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y) →
      2 ≤ Y → 1 ≤ c1 → Y - 1 ≤ rm0 →
      rm1 ≤ rm0 + rm2 → rm2 ≤ rm0 + rm1 →
      ((3 ≤ Y ∧ co.sum + 2 * Y ≤ rm0 + rm1 + rm2 + 2) ∨
        (Y = 2 ∧ co.length ≤ rm0 / 2 + rm1 / 2 + rm2 / 2)) →
      ∃ C0 C1 C2 : Multiset ℕ,
        C0 + C1 + C2 = (co : Multiset ℕ) ∧
        C0.sum ≤ rm0 ∧ C1.sum ≤ rm1 ∧ C2.sum ≤ rm2 ∧
      (rm1 - C1.sum) ≤ (rm0 - C0.sum) + (rm2 - C2.sum) + c1 ∧
      (rm2 - C2.sum) ≤ (rm0 - C0.sum) + (rm1 - C1.sum) + c1 ∧
      (rm1 - C1.sum) + (k12 + C1.card) ≤
        ((rm0 - C0.sum) + C0.card) + ((rm2 - C2.sum) + (k12 + C2.card)) ∧
      (co.sum + 2 ≤ rm0 + rm1 + rm2 → rm1 + 1 ≤ rm0 + rm2 →
        (rm1 - C1.sum) + (k12 + C1.card) + 1 ≤
          ((rm0 - C0.sum) + C0.card) + ((rm2 - C2.sum) + (k12 + C2.card))) ∧
      (rm2 - C2.sum) + (k12 + C2.card) ≤
        ((rm0 - C0.sum) + C0.card) + ((rm1 - C1.sum) + (k12 + C1.card)) ∧
      k12 + C1.card ≤ C0.card + (k12 + C2.card) + c1 ∧
      k12 + C2.card ≤ C0.card + (k12 + C1.card) + c1 + 1 := by
  intro co
  induction co using List.twoStepInduction with
  | nil =>
    intro rm0 rm1 rm2 k12 Y c1 _ _ _ _ _ hr1 hr2 _
    exact ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by simp only [Multiset.sum_zero, Nat.sub_zero]; omega,
      by simp only [Multiset.sum_zero, Nat.sub_zero]; omega,
      by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]; omega,
      fun _ hs => by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]; omega,
      by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]; omega,
      by simp only [Multiset.card_zero, add_zero]; omega,
      by simp only [Multiset.card_zero, add_zero]; omega⟩
  | singleton y =>
    intro rm0 rm1 rm2 k12 Y c1 _ hbd hY2 hc1 hrm0 hr1 hr2 hgap
    have hy := hbd y (by simp)
    by_cases h1 : y ≤ rm1 ∧ rm2 ≤ rm1
    · refine ⟨0, {y}, 0, by simp, Nat.zero_le _, by simpa using h1.1, Nat.zero_le _,
        by simp only [Multiset.sum_zero, Multiset.sum_singleton, Nat.sub_zero]; omega,
        by simp only [Multiset.sum_zero, Multiset.sum_singleton, Nat.sub_zero]; omega,
        by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
        fun _ _ => by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
        by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
        by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega,
        by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega⟩
    · by_cases h2 : y ≤ rm2
      · have h1lt : rm1 < rm2 := by omega
        refine ⟨0, 0, {y}, by simp, Nat.zero_le _, Nat.zero_le _, by simpa using h2,
          by simp only [Multiset.sum_zero, Multiset.sum_singleton, Nat.sub_zero]; omega,
          by simp only [Multiset.sum_zero, Multiset.sum_singleton, Nat.sub_zero]; omega,
          by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
          fun _ _ => by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
          by simp only [Multiset.sum_zero, Multiset.sum_singleton, Multiset.card_zero, Multiset.card_singleton, Nat.sub_zero, add_zero]; omega,
          by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega,
          by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega⟩
      · have h1' : ¬ y ≤ rm1 := fun hy1 => h1 ⟨hy1, by omega⟩
        have h0 : y ≤ rm0 := by
          rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
        refine ⟨{y}, 0, 0, by simp, by simpa using h0, Nat.zero_le _, Nat.zero_le _,
          ?_, ?_, ?_, fun hg2 _ => ?_, ?_,
          by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega,
          by simp only [Multiset.card_zero, Multiset.card_singleton, add_zero]; omega⟩
        · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
        · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
        · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
        · simp at hg2 ⊢; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
        · simp; rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
  | cons_cons a b rest ih =>
    intro rm0 rm1 rm2 k12 Y c1 hpw hbd hY2 hc1 hrm0 hr1 hr2 hgap
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hpw_r : List.Pairwise (· ≥ ·) rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
    have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    have hbd_r : ∀ z ∈ rest, 2 ≤ z ∧ z ≤ Y := fun z hz => hbd z (by simp [hz])
    by_cases hp12 : b ≤ rm1 ∧ b ≤ rm2 ∧ (a ≤ rm1 ∨ a ≤ rm2)
    · by_cases h12 : rm2 ≤ rm1
      · have h1a : a ≤ rm1 := by omega
        have hgap' : (3 ≤ Y ∧ rest.sum + 2 * Y ≤ rm0 + (rm1 - a) + (rm2 - b) + 2) ∨
            (Y = 2 ∧ rest.length ≤ rm0 / 2 + (rm1 - a) / 2 + (rm2 - b) / 2) := by
          rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
          · left; simp at hg; exact ⟨hY3, by omega⟩
          · right; simp at hg; exact ⟨rfl, by omega⟩
        rcases ih (rm0 := rm0) (rm1 := rm1 - a) (rm2 := rm2 - b) (k12 := k12 + 1)
            hpw_r hbd_r hY2 hc1 hrm0 (by omega) (by omega) hgap' with
          ⟨C0, C1, C2, hms, hs0, hs1, hs2, h1, h2, h3, h3s, h4, h5, h6⟩
        refine ⟨C0, a ::ₘ C1, b ::ₘ C2, ?_, hs0, by simp; omega, by simp; omega,
          ?_, ?_, ?_, fun hg2 hs => ?_, ?_, ?_, ?_⟩
        · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
          calc C0 + ({a} + C1) + ({b} + C2)
              = {a} + ({b} + (C0 + C1 + C2)) := by abel
            _ = {a} + ({b} + rest) := by rw [hms]
        · simp only [Multiset.sum_cons]; clear * - h1 hp12 h1a hs1 hs2; omega
        · simp only [Multiset.sum_cons]; clear * - h2 hp12 h1a hs1 hs2; omega
        · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3 hp12 h1a hs1 hs2; omega
        · have h3s' := h3s (by simp at hg2; omega) (by omega)
          simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3s' hp12 h1a hs1 hs2; omega
        · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h4 hp12 h1a hs1 hs2; omega
        · simp only [Multiset.card_cons]; clear * - h5; omega
        · simp only [Multiset.card_cons]; clear * - h6; omega
      · have h2a : a ≤ rm2 := by omega
        have hgap' : (3 ≤ Y ∧ rest.sum + 2 * Y ≤ rm0 + (rm1 - b) + (rm2 - a) + 2) ∨
            (Y = 2 ∧ rest.length ≤ rm0 / 2 + (rm1 - b) / 2 + (rm2 - a) / 2) := by
          rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
          · left; simp at hg; exact ⟨hY3, by omega⟩
          · right; simp at hg; exact ⟨rfl, by omega⟩
        rcases ih (rm0 := rm0) (rm1 := rm1 - b) (rm2 := rm2 - a) (k12 := k12 + 1)
            hpw_r hbd_r hY2 hc1 hrm0 (by omega) (by omega) hgap' with
          ⟨C0, C1, C2, hms, hs0, hs1, hs2, h1, h2, h3, h3s, h4, h5, h6⟩
        refine ⟨C0, b ::ₘ C1, a ::ₘ C2, ?_, hs0, by simp; omega, by simp; omega,
          ?_, ?_, ?_, fun hg2 hs => ?_, ?_, ?_, ?_⟩
        · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
          calc C0 + ({b} + C1) + ({a} + C2)
              = {a} + ({b} + (C0 + C1 + C2)) := by abel
            _ = {a} + ({b} + rest) := by rw [hms]
        · simp only [Multiset.sum_cons]; clear * - h1 hp12 h2a hs1 hs2; omega
        · simp only [Multiset.sum_cons]; clear * - h2 hp12 h2a hs1 hs2; omega
        · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3 hp12 h2a hs1 hs2; omega
        · have h3s' := h3s (by simp at hg2; omega) (by omega)
          simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h3s' hp12 h2a hs1 hs2; omega
        · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - h4 hp12 h2a hs1 hs2; omega
        · simp only [Multiset.card_cons]; clear * - h5; omega
        · simp only [Multiset.card_cons]; clear * - h6; omega
    · by_cases h1lt : rm1 < b
      · have hrm1_le : rm1 ≤ Y - 1 := by omega
        have hgap2 : (3 ≤ Y ∧ (a :: b :: rest).sum + 2 * Y ≤ rm0 + rm1 + rm2 + 2) ∨
            (Y = 2 ∧ (a :: b :: rest).length ≤ rm0 / 2 + rm2 / 2) := by
          rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
          · exact Or.inl ⟨hY3, hg⟩
          · right; exact ⟨rfl, by omega⟩
        rcases s3_pack_co_2bin (a :: b :: rest) (k0 := 0) (k1 := k12) (k2 := k12)
            hpw hbd hY2 hc1 hrm1_le hr2 (by omega) (by omega) (by omega)
            (by omega) (by omega) hgap2 with
          ⟨C0, C2, hms, hs0, hs2, h1, h2, h3, _, h4, h5, h6⟩
        have hcard_pos : 2 ≤ C0.card + C2.card := by
          have := congrArg Multiset.card hms; simp at this; omega
        refine ⟨C0, 0, C2, by simpa using hms, hs0, Nat.zero_le _, hs2,
          by simpa using h2, by simpa using h1, by simpa using h4, fun _ _ => ?_,
          by simpa using h3, by simp at h6 ⊢; omega, by simp at h5 ⊢; omega⟩
        -- Since `rm1 ≤ Y - 1` and `C0.card + C2.card ≥ 2`, `(rm0 - C0.sum) + (rm2 - C2.sum) ≥ rm1` (for Y≥3) or `C0.card+C2.card ≥ 2` (for Y=2)!
        simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
        have hCsum : C0.sum + C2.sum = (a :: b :: rest).sum := by
          have := congrArg Multiset.sum hms; simpa using this
        rcases hgap2 with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
      · by_cases h2lt : rm2 < b
        · have hrm2_le : rm2 ≤ Y - 1 := by omega
          have hgap2 : (3 ≤ Y ∧ (a :: b :: rest).sum + 2 * Y ≤ rm0 + rm2 + rm1 + 2) ∨
              (Y = 2 ∧ (a :: b :: rest).length ≤ rm0 / 2 + rm1 / 2) := by
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
            · left; exact ⟨hY3, by omega⟩
            · right; exact ⟨rfl, by omega⟩
          rcases s3_pack_co_2bin (a :: b :: rest) (rm0 := rm0) (rm1 := rm2) (rm2 := rm1)
              (k0 := 0) (k1 := k12) (k2 := k12)
              hpw hbd hY2 hc1 hrm2_le hr1 (by omega) (by omega) (by omega)
              (by omega) (by omega) hgap2 with
            ⟨C0, C1, hms, hs0, hs1, h1, h2, h3, h3s, h4, h5, h6⟩
          refine ⟨C0, C1, 0, by simpa using hms, hs0, hs1, Nat.zero_le _,
            by simpa using h1, by simpa using h2, by simpa using h3,
            fun hg2 hs => by simpa using h3s (by omega) (by omega),
            by simpa using h4, by simp at h5 ⊢; omega, by simp at h6 ⊢; omega⟩
        · -- Both `rm1 < a` and `rm2 < a`: dump all of `a :: b :: rest` into Face 0!
          have h1a : rm1 < a := by omega
          have h2a : rm2 < a := by omega
          have hC0sum : ((a :: b :: rest : List ℕ) : Multiset ℕ).sum = (a :: b :: rest).sum := by simp
          have hC0card : ((a :: b :: rest : List ℕ) : Multiset ℕ).card = rest.length + 2 := by simp
          have hfit0 : (a :: b :: rest).sum ≤ rm0 := by
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩
            · omega
            · omega
          refine ⟨(a :: b :: rest : List ℕ), 0, 0, by simp, by rw [hC0sum]; exact hfit0,
            Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, ?_⟩
          · rw [hC0sum]; simp only [Multiset.sum_zero, Nat.sub_zero]
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
          · rw [hC0sum]; simp only [Multiset.sum_zero, Nat.sub_zero]
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
          · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
          · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
          · rw [hC0sum, hC0card]; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, add_zero]
            rcases hgap with ⟨hY3, hg⟩ | ⟨rfl, hg⟩ <;> omega
          · rw [hC0card]; simp only [Multiset.card_zero, add_zero]; omega
          · rw [hC0card]; simp only [Multiset.card_zero, add_zero]; omega

private lemma s3_pack_co_02_pairs :
    ∀ (co : List ℕ) {r0 r2 Y : ℕ},
      List.Pairwise (· ≥ ·) co → (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y) → 2 ≤ Y →
      r0 ≤ r2 + max 1 (Y - 2) → r2 ≤ r0 + max 1 (Y - 2) →
      ((Y = 3 ∧ co.sum + 3 ≤ r0 + r2) ∨
        (4 ≤ Y ∧ co.sum + 2 * Y ≤ r0 + r2 + 2) ∨
        (Y = 2 ∧ co.length ≤ r0 / 2 + r2 / 2)) →
      ∃ C0 C2 : Multiset ℕ,
        C0 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ r0 ∧ C2.sum ≤ r2 ∧
        C0.card ≤ C2.card + 1 ∧ C2.card ≤ C0.card + 1 ∧
        (r0 - C0.sum) ≤ (r2 - C2.sum) + max 1 (Y - 1) ∧
        (r0 - C0.sum) + C0.card ≤ (r2 - C2.sum) + C2.card + max 1 (Y - 2) ∧
        (((r2 - C2.sum) ≤ (r0 - C0.sum) + max 1 (Y - 1) ∧
          (r2 - C2.sum) + C2.card ≤ (r0 - C0.sum) + C0.card + max 1 (Y - 2)) ∨
          (r0 = r2 ∧ (∀ z ∈ co, z = Y) ∧
            (r2 - C2.sum) ≤ (r0 - C0.sum) + Y ∧
            (r2 - C2.sum) + C2.card ≤ (r0 - C0.sum) + C0.card + (Y - 1))) := by
  intro co
  induction co using List.twoStepInduction with
  | nil =>
    intro r0 r2 Y _ _ hY2 h02 h20 _
    exact ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
      by simp; omega, by simp; omega, Or.inl ⟨by simp; omega, by simp; omega⟩⟩
  | singleton y =>
    intro r0 r2 Y _ hbd hY2 h02 h20 hgap
    have hy := hbd y (by simp)
    by_cases h0g2 : r2 ≤ r0
    · have hy0 : y ≤ r0 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      refine ⟨{y}, 0, by simp, by simpa using hy0, Nat.zero_le _, by simp, by simp,
        by simp; omega, by simp; omega, ?_⟩
      by_cases heq : r0 = r2 ∧ y = Y
      · right; refine ⟨heq.1, fun z hz => by simp at hz; omega, by simp; omega, by simp; omega⟩
      · left; exact ⟨by simp; omega, by simp; omega⟩
    · have hy2 : y ≤ r2 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      refine ⟨0, {y}, by simp, Nat.zero_le _, by simpa using hy2, by simp, by simp,
        by simp; omega, by simp; omega, Or.inl ⟨by simp; omega, by simp; omega⟩⟩
  | cons_cons a b rest ih =>
    intro r0 r2 Y hpw hbd hY2 h02 h20 hgap
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hpw_b : List.Pairwise (· ≥ ·) (b :: rest) := (List.pairwise_cons.mp hpw).2
    have hpw_r : List.Pairwise (· ≥ ·) rest := (List.pairwise_cons.mp hpw_b).2
    have hle_b : ∀ z ∈ rest, z ≤ b := (List.pairwise_cons.mp hpw_b).1
    have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    have hbd_r : ∀ z ∈ rest, 2 ≤ z ∧ z ≤ Y := fun z hz => hbd z (by simp [hz])
    by_cases h0g2 : r2 ≤ r0
    · have hfit0 : a ≤ r0 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      have hfit2 : b ≤ r2 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      have hgap' : (Y = 3 ∧ rest.sum + 3 ≤ (r0 - a) + (r2 - b)) ∨
          (4 ≤ Y ∧ rest.sum + 2 * Y ≤ (r0 - a) + (r2 - b) + 2) ∨
          (Y = 2 ∧ rest.length ≤ (r0 - a) / 2 + (r2 - b) / 2) := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩
        · left; simp at hg; exact ⟨rfl, by omega⟩
        · right; left; simp at hg; exact ⟨hY4, by omega⟩
        · right; right; simp at hg; exact ⟨rfl, by omega⟩
      rcases ih (r0 := r0 - a) (r2 := r2 - b) hpw_r hbd_r hY2 (by omega) (by omega) hgap' with
        ⟨C0, C2, hms, hs0, hs2, hc0, hc2, he0, hM0, hside⟩
      refine ⟨a ::ₘ C0, b ::ₘ C2, ?_, by simp; omega, by simp; omega,
        by simp; omega, by simp; omega,
        by simp only [Multiset.sum_cons]; clear * - he0 hfit0 hfit2 hs0 hs2; omega,
        by simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - hM0 hfit0 hfit2 hs0 hs2; omega, ?_⟩
      · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
        calc ({a} : Multiset ℕ) + C0 + ({b} + C2)
            = {a} + ({b} + (C0 + C2)) := by abel
          _ = {a} + ({b} + rest) := by rw [hms]
      · rcases hside with ⟨he2, hM2⟩ | ⟨hr_eq, hallY, he2, hM2⟩
        · left; exact ⟨by simp only [Multiset.sum_cons]; clear * - he2 hfit0 hfit2 hs0 hs2; omega,
            by simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - hM2 hfit0 hfit2 hs0 hs2; omega⟩
        · by_cases hrest_nil : rest = []
          · subst hrest_nil
            have hC00 : C0 = 0 := by simp at hms; exact hms.1
            have hC20 : C2 = 0 := by simp at hms; exact hms.2
            subst hC00; subst hC20
            left; exact ⟨by simp; omega, by simp; omega⟩
          · rcases List.exists_cons_of_ne_nil hrest_nil with ⟨z0, zs, hreq⟩
            have hz0Y : z0 = Y := hallY z0 (by rw [hreq]; simp)
            have hz0b : z0 ≤ b := hle_b z0 (by rw [hreq]; simp)
            have haY : a = Y := by omega
            have hbY : b = Y := by omega
            right
            refine ⟨by omega, fun z hz => ?_,
              by simp only [Multiset.sum_cons]; clear * - he2 hfit0 hfit2 hs0 hs2; omega,
              by simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - hM2 hfit0 hfit2 hs0 hs2; omega⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact haY
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact hbY
              · exact hallY z hz''
    · have hfit2 : a ≤ r2 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      have hfit0 : b ≤ r0 := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩ <;> (simp at hg; omega)
      have hgap' : (Y = 3 ∧ rest.sum + 3 ≤ (r0 - b) + (r2 - a)) ∨
          (4 ≤ Y ∧ rest.sum + 2 * Y ≤ (r0 - b) + (r2 - a) + 2) ∨
          (Y = 2 ∧ rest.length ≤ (r0 - b) / 2 + (r2 - a) / 2) := by
        rcases hgap with ⟨rfl, hg⟩ | ⟨hY4, hg⟩ | ⟨rfl, hg⟩
        · left; simp at hg; exact ⟨rfl, by omega⟩
        · right; left; simp at hg; exact ⟨hY4, by omega⟩
        · right; right; simp at hg; exact ⟨rfl, by omega⟩
      rcases ih (r0 := r0 - b) (r2 := r2 - a) hpw_r hbd_r hY2 (by omega) (by omega) hgap' with
        ⟨C0, C2, hms, hs0, hs2, hc0, hc2, he0, hM0, hside⟩
      refine ⟨b ::ₘ C0, a ::ₘ C2, ?_, by simp; omega, by simp; omega,
        by simp; omega, by simp; omega,
        by simp only [Multiset.sum_cons]; clear * - he0 hfit0 hfit2 hs0 hs2; omega,
        by simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - hM0 hfit0 hfit2 hs0 hs2; omega, ?_⟩
      · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
        calc ({b} : Multiset ℕ) + C0 + ({a} + C2)
            = {a} + ({b} + (C0 + C2)) := by abel
          _ = {a} + ({b} + rest) := by rw [hms]
      · rcases hside with ⟨he2, hM2⟩ | ⟨hr_eq, hallY, he2, hM2⟩
        · left; exact ⟨by simp only [Multiset.sum_cons]; clear * - he2 hfit0 hfit2 hs0 hs2; omega,
            by simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - hM2 hfit0 hfit2 hs0 hs2; omega⟩
        · by_cases hrest_nil : rest = []
          · subst hrest_nil
            have hC00 : C0 = 0 := by simp at hms; exact hms.1
            have hC20 : C2 = 0 := by simp at hms; exact hms.2
            subst hC00; subst hC20
            left; exact ⟨by simp; omega, by simp; omega⟩
          · rcases List.exists_cons_of_ne_nil hrest_nil with ⟨z0, zs, hreq⟩
            have hz0Y : z0 = Y := hallY z0 (by rw [hreq]; simp)
            have hz0b : z0 ≤ b := hle_b z0 (by rw [hreq]; simp)
            have haY : a = Y := by omega
            have hbY : b = Y := by omega
            -- Impossible since `r0 < r2` and `a = b = Y` contradicts `r0 - b = r2 - a`!
            omega

private lemma list_desc_tail_le_head {P Q : List ℕ}
    (hge : ∀ x ∈ P, ∀ y ∈ Q, y ≤ x) (hlen : Q.length ≤ P.length) :
    Q.sum ≤ P.sum := by
  induction Q generalizing P with
  | nil => simp
  | cons q qs ih =>
    cases P with
    | nil => simp at hlen
    | cons p ps =>
      have hqp : q ≤ p := hge p (by simp) q (by simp)
      have hsub := ih (P := ps) (fun x hx y hy => hge x (by simp [hx]) y (by simp [hy])) (by simp at hlen; omega)
      simp; omega

private lemma list_desc_tail_add_le_head {P Q : List ℕ} {c : ℕ}
    (hge : ∀ x ∈ P, ∀ y ∈ Q, y ≤ x) (hc : ∀ x ∈ P, c ≤ x) (hlen : Q.length + 1 ≤ P.length) :
    Q.sum + c ≤ P.sum := by
  cases P with
  | nil => simp at hlen
  | cons p ps =>
    have hpc : c ≤ p := hc p (by simp)
    have hsub := list_desc_tail_le_head (P := ps) (Q := Q)
      (fun x hx y hy => hge x (by simp [hx]) y hy) (by simp at hlen; omega)
    simp; omega

private lemma s3_s0_rep_eq {M p q t c1 l₁ l₂ l₃ : ℕ} {co : List ℕ} {C0 C1 C2 : Multiset ℕ}
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMl : M = l₁ + l₂ + l₃ - 2)
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    (hms : C0 + C1 + C2 = (co : Multiset ℕ))
    (hS0 : C0.sum ≤ t - (l₁ + l₃ - 1)) (hS1 : C1.sum ≤ p - (l₁ + l₂ - 1))
    (hS2 : C2.sum ≤ q - (l₂ + l₃ - 1)) :
    (t - (l₁ + l₃ - 1) - C0.card) + (p - (l₁ + l₂ - 1) - C1.card) +
      (q - (l₂ + l₃ - 1) - C2.card) - c1 =
    (t + p + q) - (2 * M + 1) - co.length - c1 := by
  have hpos : ∀ C : Multiset ℕ, (∀ y ∈ C, 1 ≤ y) → C.card ≤ C.sum := fun C hC => by
    simpa using Multiset.card_nsmul_le_sum (s := C) (a := 1) hC
  have hmem0 : ∀ y ∈ C0, 1 ≤ y := fun y hy => by
    have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
    have := hco_ge2 y (Multiset.mem_coe.mp this); omega
  have hmem1 : ∀ y ∈ C1, 1 ≤ y := fun y hy => by
    have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
    have := hco_ge2 y (Multiset.mem_coe.mp this); omega
  have hmem2 : ∀ y ∈ C2, 1 ≤ y := fun y hy => by
    have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
    have := hco_ge2 y (Multiset.mem_coe.mp this); omega
  have hk0 := hpos C0 hmem0; have hk1 := hpos C1 hmem1; have hk2 := hpos C2 hmem2
  have hcard : C0.card + C1.card + C2.card = co.length := by
    have := congrArg Multiset.card hms; simpa using this
  clear * - hl₁ hl₂ hl₃ hMl hF0 hF1 hF2 hS0 hS1 hS2 hk0 hk1 hk2 hcard; omega

private lemma s3_s0_Cpos_of {co : List ℕ} {C0 C1 C2 : Multiset ℕ}
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hms : C0 + C1 + C2 = (co : Multiset ℕ)) :
    (∀ y ∈ C0, 1 ≤ y) ∧ (∀ y ∈ C1, 1 ≤ y) ∧ (∀ y ∈ C2, 1 ≤ y) :=
  ⟨fun y hy => by have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
                  have := hco_ge2 y (Multiset.mem_coe.mp this); omega,
   fun y hy => by have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
                  have := hco_ge2 y (Multiset.mem_coe.mp this); omega,
   fun y hy => by have : y ∈ (co : Multiset ℕ) := by rw [← hms]; simp [hy]
                  have := hco_ge2 y (Multiset.mem_coe.mp this); omega⟩

private lemma s3_s0_co_ne_gap {M p q t Y : ℕ} {co : List ℕ}
    (hM3 : 3 ≤ M) (hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1))
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (hne : co ≠ []) (hY3 : 3 ≤ Y) (h4 : 4 ≤ Y ∨ 4 ≤ M) :
    co.sum + 2 * Y ≤ (t + p + q) - (2 * M + 1) + 2 := by
  have hg := hYgap hne
  have hmul : 2 * Y - 2 ≤ M * (Y - 2) := by
    rcases h4 with hY4 | hM4
    · have h1 := Nat.mul_le_mul_right (Y - 2) hM3; clear * - h1 hY4; omega
    · have h1 := Nat.mul_le_mul_right (Y - 2) hM4; clear * - h1 hY3; omega
  clear * - hg hmul hco_sum_le hY3; omega

private lemma s3_regIIb_par2_small_z {d M p q t eb0 ec0 c1 l1_b l3_b z : ℕ}
    {eb_int ec_int co : List ℕ}
    (hM3 : 3 ≤ M) (hl1_b : l1_b = (M + 1) / 2) (hl3_b : l3_b = M + 1 - l1_b)
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_ms2 : (co : Multiset ℕ) = Multiset.replicate co.length 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1) (hd : d = t + p + q)
    (hec0_0 : ec0 = 0 ∧ ec_int.sum = 0 ∧ c1 = 1)
    (heb_split : eb_int = eb_int.dropLast ++ [z])
    (hRegIIb : l1_b ≤ p ∧ l3_b ≤ q ∧ q - l3_b ≤ (t - M) + (p - l1_b))
    (hm1_le : p - l1_b ≤ (t - M) + (q - l3_b))
    (ht_gt_M : M + 1 ≤ t)
    (hpar2 : (t - M) % 2 = 1 ∧ (p - l1_b) % 2 = 1 ∧ (q - l3_b) % 2 = 1 ∧
      (t - M) + (p - l1_b) + (q - l3_b) = 2 * co.length + 1)
    (h2z : 2 * z ≤ (p - l1_b) + (q - l3_b)) :
    ∃ x y z' : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z' = (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z' = 1 ∧ Transitive x y z' := by
  have hpw_dl : List.Pairwise (· ≥ ·) eb_int.dropLast := by
    have h1 := hbpw; rw [heb_split] at h1; exact (List.pairwise_append.mp h1).1
  have hdom_dl : ∀ x ∈ eb_int.dropLast, x ≤ eb0 + 1 := fun x hx =>
    hbdom x (by rw [heb_split]; exact List.mem_append_left _ hx)
  rcases list_alt_split eb_int.dropLast hpw_dl hdom_dl with ⟨A1, A3, hA1l, hA3l, hAms, h13, h31⟩
  have hdl_len : eb_int.dropLast.length = M - 2 := by rw [List.length_dropLast, hblen]; clear * - hM3; omega
  have hAsum : A1.sum + A3.sum + z = eb_int.sum := by
    have h1 := congrArg Multiset.sum hAms; simp at h1
    have h2 := congrArg List.sum heb_split; simp at h2; omega
  let Lb1 := if M % 2 = 0 then A1 else A3
  let Lb3 := if M % 2 = 0 then A3 else A1
  have hLb1l : Lb1.length = l1_b - 1 := by
    dsimp only [Lb1]; split_ifs with hM2 <;> (clear * - hM2 hM3 hl1_b hdl_len hA1l hA3l; omega)
  have hLb3l : Lb3.length = l3_b - 1 - 1 := by
    dsimp only [Lb3]; split_ifs with hM2 <;> (clear * - hM2 hM3 hl1_b hl3_b hdl_len hA1l hA3l; omega)
  have hLbsum : Lb1.sum + z + Lb3.sum = eb_int.sum := by
    dsimp only [Lb1, Lb3]; split_ifs <;> (clear * - hAsum; omega)
  have hLb1_le : Lb1.sum ≤ Lb3.sum + eb0 + 1 ∧ Lb3.sum ≤ Lb1.sum + eb0 + 1 := by
    dsimp only [Lb1, Lb3]; split_ifs <;> (clear * - h13 h31; omega)
  have hLbms : (Lb1 : Multiset ℕ) + ([z] : List ℕ) + Lb3 = (eb_int : Multiset ℕ) := by
    have h1 : (eb_int : Multiset ℕ) = (eb_int.dropLast : Multiset ℕ) + {z} := by
      conv_lhs => rw [heb_split]
      rw [← Multiset.coe_add, Multiset.coe_singleton]
    rw [h1, ← hAms]; dsimp only [Lb1, Lb3]; split_ifs <;> (simp only [Multiset.coe_singleton]; abel)
  let c0 := (t - M + 1) / 2; let c1' := (p - l1_b - 1) / 2; let c2 := (q - l3_b) / 2
  have hc012 : c0 + c1' + c2 = co.length := by
    dsimp only [c0, c1', c2]; clear * - hpar2; omega
  have hC012 : Multiset.replicate c0 2 + Multiset.replicate c1' 2 + Multiset.replicate c2 2 = (co : Multiset ℕ) := by
    rw [hco_ms2, ← hc012, ← Multiset.replicate_add, ← Multiset.replicate_add]
  have hCpos := s3_s0_Cpos_of hco_ge2 hC012
  have hc0_eq : 2 * c0 = t - M + 1 := by dsimp only [c0]; clear * - hpar2; omega
  have hc1_eq : 2 * c1' = p - l1_b - 1 := by dsimp only [c1']; clear * - hpar2; omega
  have hc2_eq : 2 * c2 + 1 = q - l3_b := by dsimp only [c2]; clear * - hpar2; omega
  have hS0 : (Multiset.replicate c0 2).sum ≤ t - (l1_b + (l3_b - 1) - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc0_eq hM3 hl1_b hl3_b ht_gt_M; omega
  have hS1 : (Multiset.replicate c1' 2).sum ≤ p - (l1_b + 2 - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc1_eq hRegIIb hpar2; omega
  have hS2 : (Multiset.replicate c2 2).sum ≤ q - (2 + (l3_b - 1) - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_eq hM3 hl1_b hl3_b hRegIIb; omega
  have hres := s3_thetaWB_s0_from_split (l₁ := l1_b) (l₂ := 2) (l₃ := l3_b - 1)
    (M := M) (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := 0) (c1 := 1)
    (Lb1 := Lb1) (Lb2 := [z]) (Lb3 := Lb3)
    (Lc1 := List.replicate (l1_b - 1) 0) (Lc2 := [0]) (Lc3 := List.replicate (l3_b - 1 - 1) 0)
    (by clear * - hM3 hl1_b; omega) (by omega) (by clear * - hM3 hl1_b hl3_b; omega)
    (by clear * - hM3 hl1_b hl3_b; omega)
    (by clear * - hM3 hl1_b hl3_b ht_gt_M; omega)
    (by clear * - hRegIIb hpar2; omega)
    (by clear * - hM3 hl1_b hl3_b hRegIIb; omega)
    hLb1l rfl hLb3l (by simp) rfl (by simp)
    hCpos.1 hCpos.2.1 hCpos.2.2 hS0 hS1 hS2
    (by simp only [List.sum_cons, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hLbsum hsum_b hec0_0 hc012; omega)
    (by simp only [List.sum_replicate, List.sum_cons, List.sum_nil, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero, zero_add]
        clear * - hc0_eq hc1_eq hc2_eq hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega)
    (by simp only [List.sum_cons, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hLb1_le hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hRegIIb; omega)
    (by simp only [List.sum_cons, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq h2z; omega)
    (by simp only [List.sum_cons, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hLb1_le hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hm1_le; omega)
    (by simp only [List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_le])
    (by simp only [List.sum_cons, List.sum_nil, add_zero, Nat.zero_le])
    (by simp only [List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_le])
    (by simp only [List.sum_replicate, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_zero, add_zero]
        clear * - hLb1_le hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega)
    (by simp only [List.sum_cons, List.sum_nil, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, add_zero]
        clear * - hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq h2z hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega)
    (by simp only [List.sum_replicate, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_zero, add_zero]
        clear * - hLb1_le hLbsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hm1_le hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega) hd
  have hmap_b : (Lb1.map (· + 2) : Multiset ℕ) + (([z] : List ℕ).map (· + 2) : Multiset ℕ) +
      (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    have := congrArg (Multiset.map (· + 2)) hLbms; simpa [Multiset.map_add] using this
  have hmap_c : ((List.replicate (l1_b - 1) 0).map (· + 2) : Multiset ℕ) +
      (([0] : List ℕ).map (· + 2) : Multiset ℕ) +
      ((List.replicate (l3_b - 1 - 1) 0).map (· + 2) : Multiset ℕ) =
      (ec_int.map (· + 2) : Multiset ℕ) := by
    have hec_all0 : ∀ v ∈ ec_int, v = 0 := fun v hv => by
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) v hv; clear * - this hec0_0; omega
    have hec_rep : ec_int = List.replicate (M - 1) 0 := by
      rw [← hclen]; exact List.eq_replicate_iff.mpr ⟨rfl, hec_all0⟩
    rw [hec_rep, List.map_replicate, List.map_replicate, List.map_replicate]
    change Multiset.replicate (l1_b - 1) 2 + {2} + Multiset.replicate (l3_b - 1 - 1) 2 =
      Multiset.replicate (M - 1) 2
    rw [← Multiset.replicate_one 2, ← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 1; clear * - hM3 hl1_b hl3_b; omega
  rw [hec0_0.1, hec0_0.2.2]
  rw [hC012, hmap_b, hmap_c,
    s3_s0_rep_eq (M := M) hco_ge2 (by clear * - hM3 hl1_b; omega) (by omega) (by clear * - hM3 hl1_b hl3_b; omega)
      (by clear * - hM3 hl1_b hl3_b; omega)
      (by clear * - hM3 hl1_b hl3_b ht_gt_M; omega)
      (by clear * - hRegIIb hpar2; omega)
      (by clear * - hM3 hl1_b hl3_b hRegIIb; omega) hC012 hS0 hS1 hS2] at hres
  exact hres

private lemma s3_regIIb_par2_large_z {d M p q t eb0 ec0 c1 l1_b l3_b z : ℕ}
    {eb_int ec_int co : List ℕ}
    (hM3 : 3 ≤ M) (hl1_b : l1_b = (M + 1) / 2) (hl3_b : l3_b = M + 1 - l1_b)
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_ms2 : (co : Multiset ℕ) = Multiset.replicate co.length 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1) (hd : d = t + p + q)
    (hec0_0 : ec0 = 0 ∧ ec_int.sum = 0 ∧ c1 = 1)
    (heb_split : eb_int = eb_int.dropLast ++ [z])
    (hz_le : ∀ x ∈ eb_int, z ≤ x)
    (hRegIIb : l1_b ≤ p ∧ l3_b ≤ q ∧ q - l3_b ≤ (t - M) + (p - l1_b))
    (hm1_le : p - l1_b ≤ (t - M) + (q - l3_b))
    (ht_gt_M : M + 1 ≤ t)
    (hpar2 : (t - M) % 2 = 1 ∧ (p - l1_b) % 2 = 1 ∧ (q - l3_b) % 2 = 1 ∧
      (t - M) + (p - l1_b) + (q - l3_b) = 2 * co.length + 1)
    (h2z : ¬ 2 * z ≤ (p - l1_b) + (q - l3_b)) :
    ∃ x y z' : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z' = (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z' = 1 ∧ Transitive x y z' := by
  let _ := hz_le
  let s3' := l3_b - 2
  let A := eb_int.take (2 * s3')
  let B := eb_int.drop (2 * s3')
  have hAB_eq : eb_int = A ++ B := (List.take_append_drop (2 * s3') eb_int).symm
  have hpwA : List.Pairwise (· ≥ ·) A := by
    have h1 := hbpw; rw [hAB_eq] at h1; exact (List.pairwise_append.mp h1).1
  have hdomA : ∀ x ∈ A, x ≤ eb0 + 1 := fun x hx =>
    hbdom x (by rw [hAB_eq]; exact List.mem_append_left _ hx)
  rcases list_alt_split A hpwA hdomA with ⟨A1, A2, hA1l, hA2l, hAms, h12, h21⟩
  have hAlen : A.length = 2 * s3' := by
    dsimp only [A]; rw [List.length_take, hblen]; dsimp only [s3']; clear * - hM3 hl1_b hl3_b; omega
  have hBlen : B.length = l1_b - s3' := by
    dsimp only [B]; rw [List.length_drop, hblen]; dsimp only [s3']; clear * - hM3 hl1_b hl3_b; omega
  have hAsum : A1.sum + A2.sum + B.sum = eb_int.sum := by
    have h1 := congrArg Multiset.sum hAms; simp at h1
    have h2 := congrArg List.sum hAB_eq; simp at h2; omega
  let c0 := (t - M) / 2; let c1' := (p - l1_b - 1) / 2; let c2 := (q - l3_b + 1) / 2
  have hc012 : c0 + c1' + c2 = co.length := by
    dsimp only [c0, c1', c2]; clear * - hpar2; omega
  have hC012 : Multiset.replicate c0 2 + Multiset.replicate c1' 2 + Multiset.replicate c2 2 = (co : Multiset ℕ) := by
    rw [hco_ms2, ← hc012, ← Multiset.replicate_add, ← Multiset.replicate_add]
  have hCpos := s3_s0_Cpos_of hco_ge2 hC012
  have hc0_eq : 2 * c0 + 1 = t - M := by dsimp only [c0]; clear * - hpar2; omega
  have hc1_eq : 2 * c1' = p - l1_b - 1 := by dsimp only [c1']; clear * - hpar2; omega
  have hc2_eq : 2 * c2 = q - l3_b + 1 := by dsimp only [c2]; clear * - hpar2; omega
  have hLb1ms : ((A1 ++ B : List ℕ) : Multiset ℕ) + ([] : List ℕ) + A2 = (eb_int : Multiset ℕ) := by
    have h1 : (eb_int : Multiset ℕ) = (A : Multiset ℕ) + (B : Multiset ℕ) := by
      conv_lhs => rw [hAB_eq]
      exact (Multiset.coe_add A B).symm
    rw [h1, ← hAms, ← Multiset.coe_add, Multiset.coe_nil, add_zero]; abel
  have hz_eb0 : c2 ≤ eb0 + A2.sum := by
    have hz0 : z ≤ eb0 + 1 := hbdom z (by rw [heb_split]; simp)
    clear * - h2z hz0 hpar2 hc1_eq hc2_eq; omega
  have hS0 : (Multiset.replicate c0 2).sum ≤ t - (l1_b + 1 + (l3_b - 1) - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc0_eq hM3 hl1_b hl3_b ht_gt_M; omega
  have hS1 : (Multiset.replicate c1' 2).sum ≤ p - (l1_b + 1 + 1 - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc1_eq hRegIIb hpar2; omega
  have hS2 : (Multiset.replicate c2 2).sum ≤ q - (1 + (l3_b - 1) - 1) := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_eq hM3 hl1_b hl3_b hRegIIb; omega
  have hres := s3_thetaWB_s0_from_split (l₁ := l1_b + 1) (l₂ := 1) (l₃ := l3_b - 1)
    (M := M) (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := 0) (c1 := 1)
    (Lb1 := A1 ++ B) (Lb2 := []) (Lb3 := A2)
    (Lc1 := List.replicate l1_b 0) (Lc2 := []) (Lc3 := List.replicate (l3_b - 1 - 1) 0)
    (by omega) le_rfl (by clear * - hM3 hl1_b hl3_b; omega) (by clear * - hM3 hl1_b hl3_b; omega)
    (by clear * - hM3 hl1_b hl3_b ht_gt_M; omega)
    (by clear * - hRegIIb hpar2; omega)
    (by clear * - hM3 hl1_b hl3_b hRegIIb; omega)
    (by simp only [List.length_append]; clear * - hA1l hAlen hBlen hM3 hl1_b hl3_b; omega)
    rfl (by dsimp only [s3'] at hA2l hAlen; clear * - hA2l hAlen; omega)
    (by simp) rfl (by simp)
    hCpos.1 hCpos.2.1 hCpos.2.2 hS0 hS1 hS2
    (by simp only [List.sum_append, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hAsum hsum_b hec0_0 hc012; omega)
    (by simp only [List.sum_replicate, List.sum_nil, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero, zero_add]
        clear * - hc0_eq hc1_eq hc2_eq hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega)
    (by simp only [List.sum_append, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hAsum hz_eb0 hsum_b hec0_0 hc012; omega)
    (by simp only [List.sum_append, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - hAsum hsum_b hec0_0 hc012; omega)
    (by simp only [List.sum_append, List.sum_nil, add_zero, Multiset.card_replicate]
        clear * - h12 h21 hAsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hm1_le; omega)
    (by simp only [List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_le])
    (by simp only [List.sum_nil, Nat.zero_le])
    (by simp only [List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_le])
    (by simp only [List.sum_append, List.sum_replicate, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_zero, add_zero]
        clear * - hAsum hz_eb0 hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega)
    (by simp only [List.sum_nil, add_zero, Nat.zero_le])
    (by simp only [List.sum_replicate, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_zero, add_zero]
        clear * - h12 h21 hAsum hsum_b hec0_0 hc012 hc0_eq hc1_eq hc2_eq hm1_le hM3 hl1_b hl3_b ht_gt_M hRegIIb hpar2; omega) hd
  have hmap_b : ((A1 ++ B).map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (A2.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    have := congrArg (Multiset.map (· + 2)) hLb1ms; simpa [Multiset.map_add] using this
  have hmap_c : ((List.replicate l1_b 0).map (· + 2) : Multiset ℕ) +
      (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      ((List.replicate (l3_b - 1 - 1) 0).map (· + 2) : Multiset ℕ) =
      (ec_int.map (· + 2) : Multiset ℕ) := by
    have hec_all0 : ∀ v ∈ ec_int, v = 0 := fun v hv => by
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) v hv; clear * - this hec0_0; omega
    have hec_rep : ec_int = List.replicate (M - 1) 0 := by
      rw [← hclen]; exact List.eq_replicate_iff.mpr ⟨rfl, hec_all0⟩
    rw [hec_rep, List.map_replicate, List.map_replicate, List.map_replicate]
    change Multiset.replicate l1_b 2 + 0 + Multiset.replicate (l3_b - 1 - 1) 2 =
      Multiset.replicate (M - 1) 2
    rw [add_zero, ← Multiset.replicate_add]; congr 1; clear * - hM3 hl1_b hl3_b; omega
  rw [hec0_0.1, hec0_0.2.2]
  rw [hC012, hmap_b, hmap_c,
    s3_s0_rep_eq (M := M) hco_ge2 (by omega) le_rfl (by clear * - hM3 hl1_b hl3_b; omega)
      (by clear * - hM3 hl1_b hl3_b; omega)
      (by clear * - hM3 hl1_b hl3_b ht_gt_M; omega)
      (by clear * - hRegIIb hpar2; omega)
      (by clear * - hM3 hl1_b hl3_b hRegIIb; omega) hC012 hS0 hS1 hS2] at hres
  exact hres

private lemma s3_regI_shift_exec {d M p q t eb0 ec0 c1 : ℕ}
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_sum2 : co.sum = 2 * co.length)
    (hco_ms2 : (co : Multiset ℕ) = Multiset.replicate co.length 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd : d = t + p + q)
    (a1 a2 a3 : ℕ)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hMa : M = a1 + a2 + a3 - 2)
    (hFa0 : a1 + a3 - 1 ≤ t) (hFa1 : a1 + a2 - 1 ≤ p) (hFa2 : a2 + a3 - 1 ≤ q)
    (hcl : co.length = (t - (a1 + a3 - 1)) / 2 + (p - (a1 + a2 - 1)) / 2 + (q - (a2 + a3 - 1)) / 2)
    (hM0' : a2 = 1 ∨ t - (a1 + a3 - 1) - (t - (a1 + a3 - 1)) / 2 ≤ a1 + a3 - 2)
    (hM1' : a3 = 1 ∨ p - (a1 + a2 - 1) - (p - (a1 + a2 - 1)) / 2 ≤ a1 + a2 - 2)
    (hM2' : a1 = 1 ∨ q - (a2 + a3 - 1) - (q - (a2 + a3 - 1)) / 2 ≤ a2 + a3 - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z = (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let C0 := Multiset.replicate ((t - (a1 + a3 - 1)) / 2) 2
  let C1 := Multiset.replicate ((p - (a1 + a2 - 1)) / 2) 2
  let C2 := Multiset.replicate ((q - (a2 + a3 - 1)) / 2) 2
  have hCms : C0 + C1 + C2 = (co : Multiset ℕ) := by
    rw [hco_ms2, hcl]; dsimp only [C0, C1, C2]
    rw [← Multiset.replicate_add, ← Multiset.replicate_add]
  have hCpos := s3_s0_Cpos_of hco_ge2 hCms
  have hS0 : C0.sum ≤ t - (a1 + a3 - 1) := by
    simp only [C0, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hS1 : C1.sum ≤ p - (a1 + a2 - 1) := by
    simp only [C1, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hS2 : C2.sum ≤ q - (a2 + a3 - 1) := by
    simp only [C2, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hres := s3_thetaWB_s0_greedy_core (eb0 := eb0) (ec0 := ec0) (c1 := c1)
    ha1 ha2 ha3 hMa hFa0 hFa1 hFa2
    hblen hclen hbpw hcpw hbdom hcdom hCpos.1 hCpos.2.1 hCpos.2.2 hS0 hS1 hS2
    (by simp only [C0, C1, C2, Multiset.card_replicate]; clear * - hsum_b hcl; omega)
    (by simp only [C0, C1, C2, Multiset.sum_replicate, smul_eq_mul]
        clear * - hsum_c hco_sum2 hcl ha1 ha2 ha3 hMa hFa0 hFa1 hFa2; omega)
    (by simp only [C0, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
        rcases hM0' with h | h
        · exact Or.inl h
        · exact Or.inr (by clear * - h; omega))
    (by simp only [C1, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
        rcases hM1' with h | h
        · exact Or.inl h
        · exact Or.inr (by clear * - h; omega))
    (by simp only [C2, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
        rcases hM2' with h | h
        · exact Or.inl h
        · exact Or.inr (by clear * - h; omega)) hd
  rw [hCms, s3_s0_rep_eq (M := M) hco_ge2 ha1 ha2 ha3 hMa hFa0 hFa1 hFa2 hCms hS0 hS1 hS2] at hres
  exact hres

private lemma s3_regI_par2_deg {M p q t l1 l2 l3 : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t)
    (hl₁ : 1 ≤ l1) (hl₂ : 1 ≤ l2) (hl₃ : 1 ≤ l3) (hlsum : l1 + l2 + l3 = M + 2)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hm0_lt : l2 = 1 ∨ t - (l1 + l3 - 1) ≤ l1 + l3 - 2)
    (hm1_lt : l3 = 1 ∨ p - (l1 + l2 - 1) ≤ l1 + l2 - 2)
    (hm2_lt : l1 = 1 ∨ q - (l2 + l3 - 1) ≤ l2 + l3 - 2)
    (hp0 : (t - (l1 + l3 - 1)) % 2 = 1) (hp1 : (p - (l1 + l2 - 1)) % 2 = 1)
    (hp2 : (q - (l2 + l3 - 1)) % 2 = 1)
    (hF0_3 : ¬ (3 ≤ l1 + l3 - 1 ∧ 2 ≤ l2)) (hF1_3 : ¬ (3 ≤ l1 + l2 - 1 ∧ 2 ≤ l3))
    (hF2_3 : ¬ (3 ≤ l2 + l3 - 1 ∧ 2 ≤ l1)) :
    M = 3 ∧ l1 = 2 ∧ l2 = 1 ∧ l3 = 2 ∧ p = 3 ∧ q = 3 ∧ 4 ≤ t := by
  by_cases hl1_1 : l1 = 1
  · by_cases hl2_1 : l2 = 1
    · rcases hm1_lt with h | h <;> (clear * - h hl1_1 hl2_1 hl₃ hlsum hM3 hF1 hp1; omega)
    · by_cases hl3_1 : l3 = 1
      · rcases hm0_lt with h | h <;> (clear * - h hl1_1 hl2_1 hl3_1 hl₂ hlsum hM3 hF0 hp0; omega)
      · have hl2_2 : l2 = 2 := by clear * - hF1_3 hl1_1 hl2_1 hl3_1 hl₂ hl₃; omega
        have hl3_2 : l3 = 2 := by clear * - hF0_3 hl1_1 hl2_1 hl3_1 hl₂ hl₃; omega
        rcases hm0_lt with h | h <;> (clear * - h hl1_1 hl2_2 hl3_2 hF0 hF2 hp2 hqt; omega)
  · by_cases hl3_1 : l3 = 1
    · by_cases hl2_1 : l2 = 1
      · rcases hm2_lt with h | h <;> (clear * - h hl1_1 hl2_1 hl3_1 hl₁ hlsum hM3 hF2 hp2; omega)
      · have hl1_2 : l1 = 2 := by clear * - hF0_3 hl1_1 hl2_1 hl3_1 hl₁ hl₂; omega
        have hl2_2 : l2 = 2 := by clear * - hF2_3 hl1_1 hl2_1 hl3_1 hl₁ hl₂; omega
        rcases hm0_lt with h | h <;> (clear * - h hl1_2 hl2_2 hl3_1 hF0 hF1 hp1 hpq hqt; omega)
    · have hl2_1 : l2 = 1 := by clear * - hF0_3 hl1_1 hl3_1 hl₁ hl₂ hl₃; omega
      have hl1_2 : l1 = 2 := by clear * - hF1_3 hl1_1 hl2_1 hl3_1 hl₁ hl₃; omega
      have hl3_2 : l3 = 2 := by clear * - hF2_3 hl1_1 hl2_1 hl3_1 hl₁ hl₃; omega
      rcases hm1_lt with h1 | h1
      · exact (by clear * - h1 hl3_2; omega)
      · rcases hm2_lt with h2 | h2
        · exact (by clear * - h2 hl1_2; omega)
        · clear * - h1 h2 hl1_2 hl2_1 hl3_2 hlsum hF0 hF1 hF2 hp0 hp1 hp2; omega

private lemma s3_regI_par2 {d M p q t eb0 ec0 c1 l1 l2 l3 : ℕ}
    {eb_int ec_int co : List ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (hc1 : 1 ≤ c1)
    (hl₁ : 1 ≤ l1) (hl₂ : 1 ≤ l2) (hl₃ : 1 ≤ l3)
    (hlsum : l1 + l2 + l3 = M + 2)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hm0_lt : l2 = 1 ∨ t - (l1 + l3 - 1) ≤ l1 + l3 - 2)
    (hm1_lt : l3 = 1 ∨ p - (l1 + l2 - 1) ≤ l1 + l2 - 2)
    (hm2_lt : l1 = 1 ∨ q - (l2 + l3 - 1) ≤ l2 + l3 - 2)
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_all2 : ∀ y ∈ co, y = 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd : d = t + p + q)
    (hpar2 : (t - (l1 + l3 - 1)) % 2 = 1 ∧ (p - (l1 + l2 - 1)) % 2 = 1 ∧
      (q - (l2 + l3 - 1)) % 2 = 1 ∧
      (t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) = 2 * co.length + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z = (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hco_sum2 : co.sum = 2 * co.length := by
    have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
      induction L with
      | nil => simp
      | cons u us ihu => have := hL u (by simp); have := ihu (fun z hz => hL z (by simp [hz])); simp; omega
    exact haux co hco_all2
  have hco_ms2 : (co : Multiset ℕ) = Multiset.replicate co.length 2 := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.coe_count, Multiset.count_replicate]
    by_cases hx : x = 2
    · subst hx; simp [List.count_eq_length.mpr (fun y hy => (hco_all2 y hy).symm)]
    · simp [Ne.symm hx]; exact List.count_eq_zero.mpr (fun h => hx (hco_all2 x h))
  have hgo := s3_regI_shift_exec hblen hclen hbpw hcpw hbdom hcdom hco_ge2 hco_sum2 hco_ms2 hsum_b hsum_c hd
  have hp0 : (t - (l1 + l3 - 1)) % 2 = 1 := hpar2.1
  have hp1 : (p - (l1 + l2 - 1)) % 2 = 1 := hpar2.2.1
  have hp2 : (q - (l2 + l3 - 1)) % 2 = 1 := hpar2.2.2.1
  have hp_s : (t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) = 2 * co.length + 1 := hpar2.2.2.2
  have hpos0 : 1 ≤ t - (l1 + l3 - 1) := by clear * - hp0; omega
  have hpos1 : 1 ≤ p - (l1 + l2 - 1) := by clear * - hp1; omega
  have hpos2 : 1 ≤ q - (l2 + l3 - 1) := by clear * - hp2; omega
  by_cases hF0_3 : 3 ≤ l1 + l3 - 1 ∧ 2 ≤ l2
  · have hm0_bd : t - (l1 + l3 - 1) ≤ l1 + l3 - 2 := by
      rcases hm0_lt with h | h; exact (by clear * - h hF0_3; omega); exact h
    by_cases hl1_2 : 2 ≤ l1
    · exact hgo (l1 - 1) (l2 + 1) l3 (by clear * - hl1_2; omega) (by clear * -; omega) hl₃
        (by clear * - hl1_2 hlsum; omega)
        (by clear * - hF0 hl1_2; omega) (by clear * - hF1 hl1_2 hpos1; omega) (by clear * - hF2 hpos2; omega)
        (by clear * - hl1_2 hl₂ hl₃ hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
        (by right; clear * - hm0_bd hl1_2 hF0_3 hF0 hp0; omega)
        (by rcases hm1_lt with h | h; exact Or.inl h; right; clear * - h hl1_2 hF1 hpos1; omega)
        (by by_cases h1 : l1 - 1 = 1; exact Or.inl h1; right; rcases hm2_lt with h | h <;> (clear * - h h1 hl1_2 hF2 hpos2; omega))
    · exact hgo l1 (l2 + 1) (l3 - 1) hl₁ (by clear * -; omega) (by clear * - hl1_2 hF0_3; omega)
        (by clear * - hl1_2 hF0_3 hlsum; omega)
        (by clear * - hF0 hl1_2 hF0_3; omega) (by clear * - hF1 hpos1; omega) (by clear * - hF2 hl1_2 hF0_3 hpos2; omega)
        (by clear * - hl₁ hl₂ hl1_2 hF0_3 hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
        (by right; clear * - hm0_bd hl1_2 hF0_3 hF0 hp0; omega)
        (by by_cases h3 : l3 - 1 = 1; exact Or.inl h3; right; rcases hm1_lt with h | h <;> (clear * - h h3 hl1_2 hF0_3 hF1 hpos1; omega))
        (by rcases hm2_lt with h | h; exact Or.inl h; right; clear * - h hl1_2 hF0_3 hF2 hpos2; omega)
  · by_cases hF1_3 : 3 ≤ l1 + l2 - 1 ∧ 2 ≤ l3
    · have hm1_bd : p - (l1 + l2 - 1) ≤ l1 + l2 - 2 := by
        rcases hm1_lt with h | h; exact (by clear * - h hF1_3; omega); exact h
      by_cases hl1_2 : 2 ≤ l1
      · exact hgo (l1 - 1) l2 (l3 + 1) (by clear * - hl1_2; omega) hl₂ (by clear * -; omega)
          (by clear * - hl1_2 hlsum; omega)
          (by clear * - hF0 hl1_2 hpos0; omega) (by clear * - hF1 hl1_2; omega) (by clear * - hF2 hpos2; omega)
          (by clear * - hl1_2 hl₂ hl₃ hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
          (by rcases hm0_lt with h | h; exact Or.inl h; right; clear * - h hl1_2 hF0 hpos0; omega)
          (by right; clear * - hm1_bd hl1_2 hF1_3 hF1 hp1; omega)
          (by by_cases h1 : l1 - 1 = 1; exact Or.inl h1; right; rcases hm2_lt with h | h <;> (clear * - h h1 hl1_2 hF2 hpos2; omega))
      · exact hgo l1 (l2 - 1) (l3 + 1) hl₁ (by clear * - hl1_2 hF1_3; omega) (by clear * -; omega)
          (by clear * - hl1_2 hF1_3 hlsum; omega)
          (by clear * - hF0 hpos0; omega) (by clear * - hF1 hl1_2 hF1_3; omega) (by clear * - hF2 hl1_2 hF1_3 hpos2; omega)
          (by clear * - hl₁ hl₃ hl1_2 hF1_3 hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
          (by by_cases h2 : l2 - 1 = 1; exact Or.inl h2; right; rcases hm0_lt with h | h <;> (clear * - h h2 hl1_2 hF1_3 hF0 hpos0; omega))
          (by right; clear * - hm1_bd hl1_2 hF1_3 hF1 hp1; omega)
          (by rcases hm2_lt with h | h; exact Or.inl h; right; clear * - h hl1_2 hF1_3 hF2 hpos2; omega)
    · by_cases hF2_3 : 3 ≤ l2 + l3 - 1 ∧ 2 ≤ l1
      · have hm2_bd : q - (l2 + l3 - 1) ≤ l2 + l3 - 2 := by
          rcases hm2_lt with h | h; exact (by clear * - h hF2_3; omega); exact h
        by_cases hl2_2 : 2 ≤ l2
        · exact hgo (l1 + 1) (l2 - 1) l3 (by clear * -; omega) (by clear * - hl2_2; omega) hl₃
            (by clear * - hl2_2 hlsum; omega)
            (by clear * - hF0 hpos0; omega) (by clear * - hF1 hl2_2 hpos1; omega) (by clear * - hF2 hl2_2; omega)
            (by clear * - hl₁ hl2_2 hl₃ hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
            (by by_cases h2 : l2 - 1 = 1; exact Or.inl h2; right; rcases hm0_lt with h | h <;> (clear * - h h2 hl2_2 hF0 hpos0; omega))
            (by rcases hm1_lt with h | h; exact Or.inl h; right; clear * - h hl2_2 hF1 hpos1; omega)
            (by right; clear * - hm2_bd hl2_2 hF2_3 hF2 hp2; omega)
        · exact hgo (l1 + 1) l2 (l3 - 1) (by clear * -; omega) hl₂ (by clear * - hl2_2 hF2_3; omega)
            (by clear * - hl2_2 hF2_3 hlsum; omega)
            (by clear * - hF0 hl2_2 hF2_3 hpos0; omega) (by clear * - hF1 hpos1; omega) (by clear * - hF2 hl2_2 hF2_3; omega)
            (by clear * - hl₁ hl₂ hl2_2 hF2_3 hF0 hF1 hF2 hp0 hp1 hp2 hp_s; omega)
            (by rcases hm0_lt with h | h; exact Or.inl h; right; clear * - h hl2_2 hF2_3 hF0 hpos0; omega)
            (by by_cases h3 : l3 - 1 = 1; exact Or.inl h3; right; rcases hm1_lt with h | h <;> (clear * - h h3 hl2_2 hF2_3 hF1 hpos1; omega))
            (by right; clear * - hm2_bd hl2_2 hF2_3 hF2 hp2; omega)
      · have hdeg := s3_regI_par2_deg hM3 hpq hqt hl₁ hl₂ hl₃ hlsum hF0 hF1 hF2 hm0_lt hm1_lt hm2_lt hp0 hp1 hp2 hF0_3 hF1_3 hF2_3
        have hec0_0 : ec0 = 0 ∧ ec_int.sum = 0 ∧ c1 = 1 := by
          clear * - hsum_c hco_sum2 hp_s hdeg hc1; omega
        have hne_eb : eb_int ≠ [] := by intro h; rw [h] at hblen; simp at hblen; clear * - hblen hM3; omega
        let z := eb_int.getLast hne_eb
        have heb_split : eb_int = eb_int.dropLast ++ [z] := (List.dropLast_append_getLast hne_eb).symm
        have hz_le : ∀ x ∈ eb_int, z ≤ x := fun x hx => by
          rw [heb_split] at hx hbpw
          rcases List.mem_append.mp hx with h1 | h2
          · exact (List.pairwise_append.mp hbpw).2.2 x h1 z (by simp)
          · simp at h2; omega
        have hpar2' : (t - M) % 2 = 1 ∧ (p - 2) % 2 = 1 ∧ (q - 2) % 2 = 1 ∧
            (t - M) + (p - 2) + (q - 2) = 2 * co.length + 1 := by
          clear * - hdeg hpar2; omega
        by_cases h2z : 2 * z ≤ (p - 2) + (q - 2)
        · exact s3_regIIb_par2_small_z hM3 (by clear * - hdeg; omega) (by clear * - hdeg; omega)
            hblen hclen hbpw hbdom hco_ge2 hco_ms2 hsum_b hd hec0_0 heb_split
            (by clear * - hdeg; omega) (by clear * - hdeg; omega) (by clear * - hdeg; omega) hpar2' h2z
        · exact s3_regIIb_par2_large_z hM3 (by clear * - hdeg; omega) (by clear * - hdeg; omega)
            hblen hclen hbpw hbdom hco_ge2 hco_ms2 hsum_b hd hec0_0 heb_split hz_le
            (by clear * - hdeg; omega) (by clear * - hdeg; omega) (by clear * - hdeg; omega) hpar2' h2z

private lemma s3_thetaWB_s0_regI
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (hRegI : M + 2 ≤ max 1 (M - q / 2) + max 1 (M - t / 2) + max 1 (M - p / 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  have hco_ne_gap : co ≠ [] → 3 ≤ Y → (4 ≤ Y ∨ 4 ≤ M) →
      co.sum + 2 * Y ≤ (t + p + q) - (2 * M + 1) + 2 := fun hne hY3 h4 => by
    have hg := hYgap hne
    have hmul : 2 * Y - 2 ≤ M * (Y - 2) := by
      rcases h4 with hY4 | hM4
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM3; omega
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM4; omega
    omega
  have hrep_eq := fun (l₁ l₂ l₃ : ℕ) (C0 C1 C2 : Multiset ℕ) => s3_s0_rep_eq (M := M) (p := p) (q := q) (t := t) (c1 := c1) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  have hCpos_of := fun (C0 C1 C2 : Multiset ℕ) => s3_s0_Cpos_of (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  let l1_lo := max 1 (M + 1 - q)
  let l2_lo := max 1 (M + 1 - t)
  let l3_lo := max 1 (M + 1 - p)
  have hsl : l1_lo + l2_lo + l3_lo ≤ M + 2 := by
    dsimp only [l1_lo, l2_lo, l3_lo]; clear * - hM3 hp2 hpq hqt hnot3A hd_ge; omega
  let u1 := max 1 (M - q / 2)
  let u2 := max 1 (M - t / 2)
  let u3 := max 1 (M - p / 2)
  have hlo_u1 : l1_lo ≤ u1 := by dsimp only [l1_lo, u1]; clear * - hM3 hq3; omega
  have hlo_u2 : l2_lo ≤ u2 := by dsimp only [l2_lo, u2]; clear * - hM3 hq3 hqt; omega
  have hlo_u3 : l3_lo ≤ u3 := by dsimp only [l3_lo, u3]; clear * - hM3 hp2; omega
  rcases box3_pick hlo_u1 hlo_u2 hlo_u3 hsl hRegI with
    ⟨l1, l2, l3, hl1_lo, hl1_u, hl2_lo, hl2_u, hl3_lo, hl3_u, hlsum⟩
  have hl₁ : 1 ≤ l1 := by dsimp only [l1_lo] at hl1_lo; clear * - hl1_lo; omega
  have hl₂ : 1 ≤ l2 := by dsimp only [l2_lo] at hl2_lo; clear * - hl2_lo; omega
  have hl₃ : 1 ≤ l3 := by dsimp only [l3_lo] at hl3_lo; clear * - hl3_lo; omega
  have hF0 : l1 + l3 - 1 ≤ t := by dsimp only [l2_lo] at hl2_lo; clear * - hl2_lo hlsum; omega
  have hF1 : l1 + l2 - 1 ≤ p := by dsimp only [l3_lo] at hl3_lo; clear * - hl3_lo hlsum; omega
  have hF2 : l2 + l3 - 1 ≤ q := by dsimp only [l1_lo] at hl1_lo; clear * - hl1_lo hlsum; omega
  let m0 := t - (l1 + l3 - 1); let m1 := p - (l1 + l2 - 1); let m2 := q - (l2 + l3 - 1)
  have hmsum : m0 + m1 + m2 = (t + p + q) - (2 * M + 1) := by
    dsimp only [m0, m1, m2]; clear * - hl₁ hl₂ hl₃ hlsum hF0 hF1 hF2 hd_ge; omega
  have hm0_lt : l2 = 1 ∨ m0 ≤ l1 + l3 - 2 := by
    dsimp only [m0, u2] at hl2_u ⊢; clear * - hl₁ hl₂ hl₃ hlsum hl2_u hF0; omega
  have hm1_lt : l3 = 1 ∨ m1 ≤ l1 + l2 - 2 := by
    dsimp only [m1, u3] at hl3_u ⊢; clear * - hl₁ hl₂ hl₃ hlsum hl3_u hF1; omega
  have hm2_lt : l1 = 1 ∨ m2 ≤ l2 + l3 - 2 := by
    dsimp only [m2, u1] at hl1_u ⊢; clear * - hl₁ hl₂ hl₃ hlsum hl1_u hF2; omega
  -- Check if `co` packs into `(m0, m1, m2)` directly; the ONLY exception is `Y = 2`, all 3 odd, `gap = 1`
  by_cases hpar2 : Y = 2 ∧ m0 % 2 = 1 ∧ m1 % 2 = 1 ∧ m2 % 2 = 1 ∧ m0 + m1 + m2 = 2 * co.length + 1
  · have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; clear * - this hpar2; omega
    exact s3_regI_par2 hM3 hpq hqt hc1 hl₁ hl₂ hl₃ hlsum hF0 hF1 hF2 hm0_lt hm1_lt hm2_lt
      hblen hclen hbpw hcpw hbdom hcdom hco_ge2 hco_all2 hsum_b hsum_c hd hpar2.2
  · -- Normal Regime I: pack `co` into `(m0, m1, m2)` directly!
    have hpack : ∃ C0 C1 C2 : Multiset ℕ,
        C0 + C1 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 := by
      by_cases hnil : co = []
      · subst hnil; exact ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · by_cases hY2' : Y = 2
        · have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; clear * - this hY2'; omega
          have hco_sum2 : co.sum = 2 * co.length := by
            have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
              induction L with
              | nil => simp
              | cons u us ihu => have := hL u (by simp); have := ihu (fun z hz => hL z (by simp [hz])); simp; omega
            exact haux co hco_all2
          exact s3_pack_co_ge2_any co hco_bd (Or.inr ⟨hY2', by
            clear * - hpar2 hY2' hmsum hsum_c hc1 hco_sum2; omega⟩)
        · by_cases h4 : 4 ≤ Y ∨ 4 ≤ M
          · exact s3_pack_co_ge2_any co hco_bd
              (Or.inl (by have := hco_ne_gap hnil (by omega) h4; clear * - this hmsum; omega))
          · -- `Y = 3, M = 3`: in Regime I at `M = 3`, NOT all three `m0, m1, m2` are `≡ 2 mod 3`!
            have hM3eq : M = 3 := by clear * - hM3 h4; omega
            have hY3eq : Y = 3 := by clear * - hY2 hY2' h4; omega
            have hmod : ¬ (m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2) := fun hm => by
              -- At `M = 3`, `l1 + l2 + l3 = 5`, so at least two `l_r` are `≥ 2`, forcing one `F_a = 2` with `m_a ≤ 1`!
              clear * - hM3eq hl₁ hl₂ hl₃ hlsum hm0_lt hm1_lt hm2_lt hm; omega
            have hg3 : co.sum + 3 ≤ m0 + m1 + m2 := by
              have hg := hYgap hnil; rw [hM3eq, hY3eq] at hg; clear * - hg hM3eq hmsum hco_sum_le; omega
            exact s3_pack_co_le3_mod3 co (fun y hy => by have := hco_bd y hy; clear * - this hY3eq; omega) hg3 hmod
    rcases hpack with ⟨C0, C1, C2, hCms, hS0, hS1, hS2⟩
    have hCpos := hCpos_of C0 C1 C2 hCms
    have hCcard : C0.card + C1.card + C2.card = co.length := by
      have := congrArg Multiset.card hCms; simp at this; omega
    have hCsum : C0.sum + C1.sum + C2.sum = co.sum := by
      have := congrArg Multiset.sum hCms; simp at this; omega
    have hres := s3_thetaWB_s0_greedy_core (eb0 := eb0) (ec0 := ec0) (c1 := c1)
      hl₁ hl₂ hl₃ (by clear * - hlsum; omega) hF0 hF1 hF2
      hblen hclen hbpw hcpw hbdom hcdom hCpos.1 hCpos.2.1 hCpos.2.2 hS0 hS1 hS2
      (by clear * - hsum_b hCcard; omega)
      (by dsimp only [m0, m1, m2] at hmsum hS0 hS1 hS2; clear * - hsum_c hmsum hS0 hS1 hS2 hCsum; omega)
      (by rcases hm0_lt with h | h; exact Or.inl h; right; dsimp only [m0] at h; clear * - h; omega)
      (by rcases hm1_lt with h | h; exact Or.inl h; right; dsimp only [m1] at h; clear * - h; omega)
      (by rcases hm2_lt with h | h; exact Or.inl h; right; dsimp only [m2] at h; clear * - h; omega) hd
    rw [hCms, hrep_eq l1 l2 l3 C0 C1 C2 hl₁ hl₂ hl₃ (by clear * - hlsum; omega) hF0 hF1 hF2 hCms hS0 hS1 hS2] at hres
    exact hres

private lemma s3_thetaWB_s0_regIIb_par2
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (ht_gt_M : M + 1 ≤ t)
    (hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))
    (hpar2 : Y = 2 ∧ (t - M) % 2 = 1 ∧ (p - (M + 1) / 2) % 2 = 1 ∧
      (q - ((M + 1) - (M + 1) / 2)) % 2 = 1 ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = 2 * co.length + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let _ := hp2; let _ := hq3; let _ := hqt; let _ := hnot3A
  let _ := hcpw; let _ := hcopw; let _ := hcdom; let _ := hco_le_c0
  let _ := hco_le_cint; let _ := hY2; let _ := hYmem; let _ := hYgap
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  have hco_ne_gap : co ≠ [] → 3 ≤ Y → (4 ≤ Y ∨ 4 ≤ M) →
      co.sum + 2 * Y ≤ (t + p + q) - (2 * M + 1) + 2 := fun hne hY3 h4 => by
    have hg := hYgap hne
    have hmul : 2 * Y - 2 ≤ M * (Y - 2) := by
      rcases h4 with hY4 | hM4
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM3; omega
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM4; omega
    omega
  have hrep_eq := fun (l₁ l₂ l₃ : ℕ) (C0 C1 C2 : Multiset ℕ) => s3_s0_rep_eq (M := M) (p := p) (q := q) (t := t) (c1 := c1) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  have hCpos_of := fun (C0 C1 C2 : Multiset ℕ) => s3_s0_Cpos_of (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  let l1_b := (M + 1) / 2
  let l3_b := (M + 1) - l1_b
  have hl1_b : 1 ≤ l1_b := by dsimp only [l1_b]; omega
  have hl3_b : 1 ≤ l3_b := by dsimp only [l1_b, l3_b]; omega
  let m0 := t - M; let m1 := p - l1_b; let m2 := q - l3_b
  have hm1_le : m1 ≤ m0 + m2 := by
    dsimp only [m0, m1, m2, l1_b, l3_b]; clear * - hM3 hpq hqt ht_gt_M hRegIIb; omega
  have hm2_le : m2 ≤ m0 + m1 := hRegIIb.2.2
  have hmsum : m0 + m1 + m2 = (t + p + q) - (2 * M + 1) := by
    dsimp only [m0, m1, m2, l1_b, l3_b]; clear * - hM3 ht_gt_M hRegIIb hd_ge; omega
  have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; omega
  have hco_sum2 : co.sum = 2 * co.length := by
    have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
      induction L with
      | nil => simp
      | cons u us ihu => have := hL u (by simp); have := ihu (fun z hz => hL z (by simp [hz])); simp; omega
    exact haux co hco_all2
  have hco_ms2 : (co : Multiset ℕ) = Multiset.replicate co.length 2 := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.coe_count, Multiset.count_replicate]
    by_cases hx : x = 2
    · subst hx; simp [List.count_eq_length.mpr (fun y hy => (hco_all2 y hy).symm)]
    · simp [Ne.symm hx]; exact List.count_eq_zero.mpr (fun h => hx (hco_all2 x h))
  have hec0_0 : ec0 = 0 ∧ ec_int.sum = 0 ∧ c1 = 1 := by
    clear * - hsum_c hmsum hpar2 hco_sum2 hc1; omega
  have hne_eb : eb_int ≠ [] := by intro h; rw [h] at hblen; simp at hblen; omega
  let z := eb_int.getLast hne_eb
  have heb_split : eb_int = eb_int.dropLast ++ [z] := (List.dropLast_append_getLast hne_eb).symm
  have hz_le : ∀ x ∈ eb_int, z ≤ x := fun x hx => by
    rw [heb_split] at hx hbpw
    rcases List.mem_append.mp hx with h1 | h2
    · exact (List.pairwise_append.mp hbpw).2.2 x h1 z (by simp)
    · simp at h2; omega
  have hM_z : M * z ≤ eb0 + eb_int.sum + 1 := by
    have hz0 : z ≤ eb0 + 1 := hbdom z (by rw [heb_split]; simp)
    have haux : ∀ (L : List ℕ), (∀ x ∈ L, z ≤ x) → L.length * z ≤ L.sum := fun L hL => by
      induction L with
      | nil => simp
      | cons u us ihu => have := hL u (by simp); have := ihu (fun w hw => hL w (by simp [hw])); simp [Nat.add_mul]; omega
    have h1 := haux eb_int hz_le
    rw [hblen] at h1
    have hMm : M * z = (M - 1) * z + z := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.add_mul, one_mul]
    omega
  by_cases h2z : 2 * z ≤ m1 + m2
  · exact s3_regIIb_par2_small_z hM3 rfl rfl hblen hclen hbpw hbdom hco_ge2 hco_ms2 hsum_b hd
      hec0_0 heb_split hRegIIb hm1_le ht_gt_M hpar2.2 h2z
  · exact s3_regIIb_par2_large_z hM3 rfl rfl hblen hclen hbpw hbdom hco_ge2 hco_ms2 hsum_b hd
      hec0_0 heb_split hz_le hRegIIb hm1_le ht_gt_M hpar2.2 h2z

private lemma s3_par3_build_311 {d p q t eb0 b1 b2 c3 c2 u0 u1 u2 v0 v1 v2 : ℕ}
    {eb_int ec_int co : List ℕ}
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hco_s : co.sum = 3 * c3 + 2 * c2) (heb_eq : eb_int = [b1, b2]) (hec_eq : ec_int = [1, 1])
    (hsum_b_eq : eb0 + b1 + b2 = c3 + c2 + 1)
    (hpar3 : (t - 3) + (p - 2) + (q - 2) = co.sum + 3)
    (hmod2 : (t - 3) % 3 = 2 ∧ (p - 2) % 3 = 2 ∧ (q - 2) % 3 = 2)
    (hu0 : u0 = c3 - u2 - u1) (hu2c : u2 ≤ c3) (hu2m : u2 ≤ (q - 2 + 1) / 3)
    (hu1c : u1 ≤ c3 - u2) (hu1m : u1 ≤ (p - 2 - 1) / 3) (hu0m : u0 ≤ (t - 3) / 3)
    (hv0 : v0 = c2 - v2 - v1) (hv2c : v2 ≤ c2) (hv2q : v2 ≤ (q - 2 + 1 - 3 * u2) / 2)
    (hv1c : v1 ≤ c2 - v2) (hv1q : v1 ≤ (p - 2 - 1 - 3 * u1) / 2)
    (hv0q : 2 * v0 ≤ (t - 3) - 3 * u0 ∧ (q - 2 + 1 - 3 * u2) - 2 * v2 ≤ 1)
    (hek2_le : u2 + v2 + ((q - 2 + 1 - 3 * u2) - 2 * v2) ≤ eb0) (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * 3 + 1) - co.length - 1) 1 ∧
      fullCycleType z =
        (3 + 0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let E0 := Multiset.replicate u0 3 + Multiset.replicate v0 2
  let E1 := Multiset.replicate u1 3 + Multiset.replicate v1 2
  let E2 := Multiset.replicate u2 3 + Multiset.replicate v2 2
  have hEms : E0 + E1 + E2 = (co : Multiset ℕ) := by
    rw [hco_ms]; dsimp only [E0, E1, E2]
    have h3 : Multiset.replicate u0 3 + Multiset.replicate u1 3 + Multiset.replicate u2 3 =
        Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hu0 hu2c hu1c; omega
    have h2 : Multiset.replicate v0 2 + Multiset.replicate v1 2 + Multiset.replicate v2 2 =
        Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hv0 hv2c hv1c; omega
    calc (Multiset.replicate u0 3 + Multiset.replicate v0 2) +
          (Multiset.replicate u1 3 + Multiset.replicate v1 2) +
          (Multiset.replicate u2 3 + Multiset.replicate v2 2)
        = (Multiset.replicate u0 3 + Multiset.replicate u1 3 + Multiset.replicate u2 3) +
          (Multiset.replicate v0 2 + Multiset.replicate v1 2 + Multiset.replicate v2 2) := by abel
      _ = _ := by rw [h3, h2]
  have hEpos := s3_s0_Cpos_of hco_ge2 hEms
  have htpq : 5 ≤ t ∧ 4 ≤ p ∧ 4 ≤ q := by clear * - hmod2; omega
  have h3u0 : 3 * u0 ≤ t - 3 := by clear * - hu0m; omega
  have h3u1 : 3 * u1 ≤ p - 3 := by clear * - hu1m htpq; omega
  have h3u2 : 3 * u2 ≤ q - 1 := by clear * - hu2m htpq; omega
  have hE0_le : 3 * u0 + 2 * v0 ≤ t - 3 := by clear * - h3u0 hv0q; omega
  have hE1_le : 3 * u1 + 2 * v1 ≤ p - 3 := by clear * - h3u1 hv1q htpq; omega
  have hE2_le : 3 * u2 + 2 * v2 ≤ q - 1 := by clear * - h3u2 hv2q htpq; omega
  have hrem2 : q - 1 - (3 * u2 + 2 * v2) ≤ 1 := by clear * - h3u2 hv0q htpq; omega
  have hE0s : E0.sum = 3 * u0 + 2 * v0 := by simp [E0]; omega
  have hE1s : E1.sum = 3 * u1 + 2 * v1 := by simp [E1]; omega
  have hE2s : E2.sum = 3 * u2 + 2 * v2 := by simp [E2]; omega
  have hE0c : E0.card = u0 + v0 := by simp [E0]
  have hE1c : E1.card = u1 + v1 := by simp [E1]
  have hE2c : E2.card = u2 + v2 := by simp [E2]
  have hres := s3_thetaWB_s0_from_split (l₁ := 3) (l₂ := 1) (l₃ := 1) (M := 3)
    (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := 0) (c1 := 1)
    (Lb1 := eb_int) (Lb2 := []) (Lb3 := []) (Lc1 := ec_int) (Lc2 := []) (Lc3 := [])
    (by omega) le_rfl le_rfl rfl
    (by clear * - htpq; omega) (by clear * - htpq; omega) (by clear * - htpq; omega)
    (by rw [heb_eq]; rfl) rfl rfl (by rw [hec_eq]; rfl) rfl rfl
    hEpos.1 hEpos.2.1 hEpos.2.2
    (by rw [hE0s]; exact hE0_le)
    (by rw [hE1s]; exact hE1_le)
    (by rw [hE2s]; exact hE2_le)
    (by rw [heb_eq, hE0c, hE1c, hE2c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hsum_b_eq hu0 hu2c hu1c hv0 hv2c hv1c; omega)
    (by rw [hec_eq, hE0s, hE1s, hE2s]; simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
        clear * - hu0 hu2c hu1c hv0 hv2c hv1c hE0_le hE1_le hE2_le htpq hpar3 hco_s; omega)
    (by rw [heb_eq, hE2c]; simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hek2_le; omega)
    (by rw [heb_eq, hE0c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hsum_b_eq hu0 hu2c hu1c hv0 hv2c hv1c; omega)
    (by rw [heb_eq, hE1c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hsum_b_eq hu0 hu2c hu1c hv0 hv2c hv1c; omega)
    (by rw [hec_eq, hE0s, hE1s]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hu0 hu2c hu1c hv0 hv2c hv1c hE0_le hE1_le hE2_le hrem2 htpq hpar3 hco_s; omega)
    (by simp) (by simp)
    (by rw [heb_eq, hec_eq, hE0s, hE1s, hE0c, hE1c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hek2_le hsum_b_eq hu0 hu2c hu1c hv0 hv2c hv1c hE0_le hE1_le hE2_le hrem2 htpq hpar3 hco_s; omega)
    (by simp) (by simp) hd
  have hmb : (eb_int.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (([] : List ℕ).map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by simp
  have hmc : (ec_int.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (([] : List ℕ).map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by simp
  rw [hEms, hmb, hmc,
    s3_s0_rep_eq hco_ge2 (by omega) le_rfl le_rfl rfl
      (by clear * - htpq; omega) (by clear * - htpq; omega) (by clear * - htpq; omega) hEms
      (by rw [hE0s]; exact hE0_le) (by rw [hE1s]; exact hE1_le) (by rw [hE2s]; exact hE2_le)] at hres
  exact hres

private lemma s3_par3_build_221 {d p q t eb0 b1 b2 c3 c2 a0 a1 a2 bb0 bb1 bb2 : ℕ}
    {eb_int ec_int co : List ℕ}
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hco_s : co.sum = 3 * c3 + 2 * c2) (heb_eq : eb_int = [b1, b2]) (hec_eq : ec_int = [1, 1])
    (hb12 : b2 ≤ b1) (hb1_dom : b1 ≤ eb0 + 1) (hsum_b_eq : eb0 + b1 + b2 = c3 + c2 + 1)
    (hpar3 : (t - 3) + (p - 2) + (q - 2) = co.sum + 3)
    (hmod2 : (t - 3) % 3 = 2 ∧ (p - 2) % 3 = 2 ∧ (q - 2) % 3 = 2)
    (ha2 : a2 = c3 - a0 - a1) (ha0c : a0 ≤ c3) (ha0m : a0 ≤ (t - 3 + 1) / 3)
    (ha1c : a1 ≤ c3 - a0) (ha1m : a1 ≤ (p - 2 - 1) / 3) (ha2m : a2 ≤ (q - 2) / 3)
    (hbb2 : bb2 = c2 - bb0 - bb1) (hbb0c : bb0 ≤ c2) (hbb0r : bb0 ≤ (t - 3 + 1 - 3 * a0) / 2)
    (hbb1c : bb1 ≤ c2 - bb0) (hbb1r : bb1 ≤ (p - 2 - 1 - 3 * a1) / 2)
    (hrem : 2 * bb2 ≤ (q - 2) - 3 * a2 ∧ (t - 3 + 1 - 3 * a0) - 2 * bb0 ≤ 2 ∧
      (p - 2 - 1 - 3 * a1) - 2 * bb1 ≤ 2 ∧ ((q - 2) - 3 * a2) - 2 * bb2 ≤ 2)
    (hcap1_lb : b2 ≤ min (eb0 + b1 + b2 - (a2 + bb2))
      (((t - 3 + 1 - 3 * a0 - 2 * bb0) + (a0 + bb0)) + ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) - 1))
    (hcap2_ok : b2 ≤ min (eb0 + b1 + b2 - (a0 + bb0))
      (((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) + ((q - 2 - 3 * a2 - 2 * bb2) + (a2 + bb2)) - 1))
    (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * 3 + 1) - co.length - 1) 1 ∧
      fullCycleType z =
        (3 + 0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let _ := hb12
  let D0 := Multiset.replicate a0 3 + Multiset.replicate bb0 2
  let D1 := Multiset.replicate a1 3 + Multiset.replicate bb1 2
  let D2 := Multiset.replicate a2 3 + Multiset.replicate bb2 2
  have hDms : D0 + D1 + D2 = (co : Multiset ℕ) := by
    rw [hco_ms]; dsimp only [D0, D1, D2]
    have h3 : Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3 =
        Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - ha2 ha0c ha1c; omega
    have h2 : Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2 =
        Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hbb2 hbb0c hbb1c; omega
    calc (Multiset.replicate a0 3 + Multiset.replicate bb0 2) +
          (Multiset.replicate a1 3 + Multiset.replicate bb1 2) +
          (Multiset.replicate a2 3 + Multiset.replicate bb2 2)
        = (Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3) +
          (Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2) := by abel
      _ = _ := by rw [h3, h2]
  have hDpos := s3_s0_Cpos_of hco_ge2 hDms
  have htpq : 5 ≤ t ∧ 4 ≤ p ∧ 4 ≤ q := by clear * - hmod2; omega
  have h3a0 : 3 * a0 ≤ t - 2 := by clear * - ha0m htpq; omega
  have h3a1 : 3 * a1 ≤ p - 3 := by clear * - ha1m htpq; omega
  have h3a2 : 3 * a2 ≤ q - 2 := by clear * - ha2m htpq; omega
  have hD0_le : 3 * a0 + 2 * bb0 ≤ t - 2 := by clear * - h3a0 hbb0r htpq; omega
  have hD1_le : 3 * a1 + 2 * bb1 ≤ p - 3 := by clear * - h3a1 hbb1r htpq; omega
  have hD2_le : 3 * a2 + 2 * bb2 ≤ q - 2 := by clear * - h3a2 hrem htpq; omega
  have hD0s : D0.sum = 3 * a0 + 2 * bb0 := by simp [D0]; omega
  have hD1s : D1.sum = 3 * a1 + 2 * bb1 := by simp [D1]; omega
  have hD2s : D2.sum = 3 * a2 + 2 * bb2 := by simp [D2]; omega
  have hD0c : D0.card = a0 + bb0 := by simp [D0]
  have hD1c : D1.card = a1 + bb1 := by simp [D1]
  have hD2c : D2.card = a2 + bb2 := by simp [D2]
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = min (eb0 + b1 + b2 - (a2 + bb2))
    (((t - 3 + 1 - 3 * a0 - 2 * bb0) + (a0 + bb0)) + ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) - 1) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = min (eb0 + b1 + b2 - (a0 + bb0))
    (((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) + ((q - 2 - 3 * a2 - 2 * bb2) + (a2 + bb2)) - 1) := ⟨_, rfl⟩
  have hK1_l : K1 ≤ eb0 + b1 + b2 - (a2 + bb2) := hK1 ▸ Nat.min_le_left _ _
  have hK1_r : K1 ≤ ((t - 3 + 1 - 3 * a0 - 2 * bb0) + (a0 + bb0)) + ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) - 1 :=
    hK1 ▸ Nat.min_le_right _ _
  have hK2_l : K2 ≤ eb0 + b1 + b2 - (a0 + bb0) := hK2 ▸ Nat.min_le_left _ _
  have hK2_r : K2 ≤ ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) + ((q - 2 - 3 * a2 - 2 * bb2) + (a2 + bb2)) - 1 :=
    hK2 ▸ Nat.min_le_right _ _
  have hK1_ch : K1 = eb0 + b1 + b2 - (a2 + bb2) ∨
      K1 = ((t - 3 + 1 - 3 * a0 - 2 * bb0) + (a0 + bb0)) + ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) - 1 :=
    hK1 ▸ min_choice _ _
  have hK2_ch : K2 = eb0 + b1 + b2 - (a0 + bb0) ∨
      K2 = ((p - 2 - 1 - 3 * a1 - 2 * bb1) + (a1 + bb1)) + ((q - 2 - 3 * a2 - 2 * bb2) + (a2 + bb2)) - 1 :=
    hK2 ▸ min_choice _ _
  have hcap_sum : eb0 + b1 + b2 ≤ K1 + K2 := by
    rcases hK1_ch with h1 | h1 <;> rcases hK2_ch with h2 | h2 <;>
      (rw [h1, h2]; clear * - ha2 ha0c ha1c hbb2 hbb0c hbb1c hD0_le hD1_le hD2_le hrem hco_s hpar3 htpq hsum_b_eq; omega)
  have hK1_lb : b2 ≤ K1 := hK1 ▸ hcap1_lb
  have hK2_lb : b2 ≤ K2 := hK2 ▸ hcap2_ok
  let Lb1 := if K2 ≤ K1 then [b1] else [b2]
  let Lb2 := if K2 ≤ K1 then [b2] else [b1]
  have hLb_sum : Lb1.sum + Lb2.sum = b1 + b2 := by
    dsimp only [Lb1, Lb2]; split_ifs
    · simp only [List.sum_cons, List.sum_nil, add_zero]
    · simp only [List.sum_cons, List.sum_nil, add_zero, add_comm]
  have hLb_caps : Lb1.sum ≤ K1 ∧ Lb2.sum ≤ K2 := by
    dsimp only [Lb1, Lb2]; split_ifs with hle <;>
      (simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hle hK1_lb hK2_lb hcap_sum hb12 hb1_dom; omega)
  have hres := s3_thetaWB_s0_from_split (l₁ := 2) (l₂ := 2) (l₃ := 1) (M := 3)
    (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := 0) (c1 := 1)
    (Lb1 := Lb1) (Lb2 := Lb2) (Lb3 := []) (Lc1 := [1]) (Lc2 := [1]) (Lc3 := [])
    (by omega) (by omega) le_rfl rfl
    (by clear * - htpq; omega) (by clear * - htpq; omega) (by clear * - htpq; omega)
    (by dsimp only [Lb1]; split_ifs <;> rfl) (by dsimp only [Lb2]; split_ifs <;> rfl) rfl
    rfl rfl rfl hDpos.1 hDpos.2.1 hDpos.2.2
    (by rw [hD0s]; exact hD0_le)
    (by rw [hD1s]; exact hD1_le)
    (by rw [hD2s]; exact hD2_le)
    (by rw [hD0c, hD1c, hD2c]; simp only [List.sum_nil, add_zero]; clear * - hLb_sum hsum_b_eq ha2 ha0c ha1c hbb2 hbb0c hbb1c; omega)
    (by rw [hD0s, hD1s, hD2s]; simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
        clear * - ha2 ha0c ha1c hbb2 hbb0c hbb1c hD0_le hD1_le hD2_le hpar3 htpq hco_s; omega)
    (by rw [hD2c]; simp only [List.sum_nil, add_zero]; clear * - hLb_caps hLb_sum hK1_l hsum_b_eq ha2 ha0c ha1c hbb2 hbb0c hbb1c; omega)
    (by rw [hD0c]; simp only [List.sum_nil, add_zero]; clear * - hLb_caps hLb_sum hK2_l hsum_b_eq ha2 ha0c ha1c hbb2 hbb0c hbb1c; omega)
    (by rw [hD1c]; simp only [List.sum_nil, add_zero, zero_add]; clear * - hLb_sum hsum_b_eq ha2 ha0c ha1c hbb2 hbb0c hbb1c; omega)
    (by rw [hD0s, hD1s]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - ha2 ha0c ha1c hbb2 hbb0c hbb1c hD0_le hD1_le hD2_le hrem hpar3 htpq hco_s; omega)
    (by rw [hD1s, hD2s]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - ha2 ha0c ha1c hbb2 hbb0c hbb1c hD0_le hD1_le hD2_le hrem hpar3 htpq hco_s; omega)
    (by simp)
    (by rw [hD0s, hD1s, hD0c, hD1c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hLb_caps hK1_r hD0_le hD1_le htpq; omega)
    (by rw [hD1s, hD2s, hD1c, hD2c]; simp only [List.sum_cons, List.sum_nil, add_zero]
        clear * - hLb_caps hK2_r hD1_le hD2_le htpq; omega)
    (by simp) hd
  have hmb : (Lb1.map (· + 2) : Multiset ℕ) + (Lb2.map (· + 2) : Multiset ℕ) +
      (([] : List ℕ).map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    rw [heb_eq]; dsimp only [Lb1, Lb2]; split_ifs
    · simp [← Multiset.cons_coe, ← Multiset.singleton_add]
    · simp [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
  have hmc : (([1] : List ℕ).map (· + 2) : Multiset ℕ) + (([1] : List ℕ).map (· + 2) : Multiset ℕ) +
      (([] : List ℕ).map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
    rw [hec_eq]; simp [← Multiset.cons_coe, ← Multiset.singleton_add]
  rw [hDms, hmb, hmc,
    s3_s0_rep_eq hco_ge2 (by omega) (by omega) le_rfl rfl
      (by clear * - htpq; omega) (by clear * - htpq; omega) (by clear * - htpq; omega) hDms
      (by rw [hD0s]; exact hD0_le) (by rw [hD1s]; exact hD1_le) (by rw [hD2s]; exact hD2_le)] at hres
  exact hres

private lemma s3_par3_mod2_hek2_aux
    {m0 m1 m2 eb0 b1 b2 c3 c2 a0 a1 a2 bb0 bb1 bb2 u2 v2 : ℕ}
    (ha : a0 + a1 + a2 = c3) (hbb : bb0 + bb1 + bb2 = c2)
    (hm_sum : m0 + m1 + m2 = 3 * c3 + 2 * c2 + 3)
    (hm012 : 2 ≤ m0 ∧ 2 ≤ m1 ∧ 2 ≤ m2) (hm20 : m2 ≤ m0)
    (h3a2 : 3 * a2 + 2 ≤ m2)
    (he1 : (m1 - 1 - 3 * a1) - 2 * bb1 ≤ 2)
    (he2 : (m2 - 3 * a2) - 2 * bb2 ≤ 2)
    (hsum_b : eb0 + b1 + b2 = c3 + c2 + 1) (hb12 : b2 ≤ b1) (hb1_dom : b1 ≤ eb0 + 1)
    (hc3_pos : 1 ≤ c3) (hu2_pos : 1 ≤ u2) (hu2c : u2 ≤ c3)
    (h3u2 : 3 * u2 ≤ m2 + 1) (hv2c : v2 ≤ c2) (h2v2 : 2 * v2 ≤ m2 + 1 - 3 * u2)
    (hrem2 : (m2 + 1 - 3 * u2) - 2 * v2 ≤ 1)
    (ha0_or : a0 = c3 ∨ 3 * a0 = m0 + 1) (hu2_or : u2 = c3 ∨ 3 * u2 = m2 + 1)
    (hcap2_lt : eb0 + b1 + b2 - (a0 + bb0) < b2 ∨
      ((m1 - 1 - 3 * a1) - 2 * bb1 + (a1 + bb1)) + ((m2 - 3 * a2) - 2 * bb2 + (a2 + bb2)) - 1 < b2) :
    u2 + v2 + ((m2 + 1 - 3 * u2) - 2 * v2) ≤ eb0 := by
  rcases ha0_or with ha0 | ha0 <;> rcases hu2_or with hu2 | hu2 <;>
    rcases hcap2_lt with hlt | hlt <;> omega

private lemma s3_thetaWB_s0_regIIb_par3_mod2
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (ht_gt_M : M + 1 ≤ t) (hm0_ge_Y : co ≠ [] → Y - 1 ≤ t - M)
    (hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))
    (hpar3 : Y = 3 ∧ M = 3 ∧ co ≠ [] ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = co.sum + 3)
    (hmod2 : (t - M) % 3 = 2 ∧ (p - (M + 1) / 2) % 3 = 2 ∧ (q - ((M + 1) - (M + 1) / 2)) % 3 = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let _ := hp2; let _ := hnot3A; let _ := hcpw; let _ := hcopw
  let _ := hcdom; let _ := hco_le_c0; let _ := hY2; let _ := hm0_ge_Y
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  have hco_ne_gap : co ≠ [] → 3 ≤ Y → (4 ≤ Y ∨ 4 ≤ M) →
      co.sum + 2 * Y ≤ (t + p + q) - (2 * M + 1) + 2 := fun hne hY3 h4 => by
    have hg := hYgap hne
    have hmul : 2 * Y - 2 ≤ M * (Y - 2) := by
      rcases h4 with hY4 | hM4
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM3; omega
      · have h1 := Nat.mul_le_mul_right (Y - 2) hM4; omega
    omega
  have hrep_eq := fun (l₁ l₂ l₃ : ℕ) (C0 C1 C2 : Multiset ℕ) => s3_s0_rep_eq (M := M) (p := p) (q := q) (t := t) (c1 := c1) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  have hCpos_of := fun (C0 C1 C2 : Multiset ℕ) => s3_s0_Cpos_of (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  let l1_b := (M + 1) / 2
  let l3_b := (M + 1) - l1_b
  let m0 := t - M; let m1 := p - l1_b; let m2 := q - l3_b
  have hm1_le : m1 ≤ m0 + m2 := by
    dsimp only [m0, m1, m2, l1_b, l3_b]; clear * - hM3 hpq hqt ht_gt_M hRegIIb; omega
  have hm2_le : m2 ≤ m0 + m1 := hRegIIb.2.2
  have hmsum : m0 + m1 + m2 = (t + p + q) - (2 * M + 1) := by
    dsimp only [m0, m1, m2, l1_b, l3_b]; clear * - hM3 ht_gt_M hRegIIb hd_ge; omega
  have hM3e : M = 3 := hpar3.2.1
  have hY3e : Y = 3 := hpar3.1
  rcases List.exists_cons_of_ne_nil (show eb_int ≠ [] by intro h; rw [h] at hblen; simp at hblen; omega)
    with ⟨b1, eb_tl, heb_e1⟩
  rcases List.exists_cons_of_ne_nil (show eb_tl ≠ [] by intro h; rw [heb_e1, h] at hblen; simp at hblen; omega)
    with ⟨b2, eb_tl2, heb_e2⟩
  have heb_nil : eb_tl2 = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [heb_e1, heb_e2] at hblen; simp at hblen; omega
  have heb_eq : eb_int = [b1, b2] := by rw [heb_e1, heb_e2, heb_nil]
  have hb12 : b2 ≤ b1 := by rw [heb_eq] at hbpw; exact (List.pairwise_cons.mp hbpw).1 b2 (by simp)
  have hb1_dom : b1 ≤ eb0 + 1 := hbdom b1 (by rw [heb_eq]; simp)
  have hec_eq : ec_int = [1, 1] ∧ ec0 = 0 ∧ c1 = 1 := by
    rcases List.exists_cons_of_ne_nil (show ec_int ≠ [] by intro h; rw [h] at hclen; simp at hclen; omega)
      with ⟨v1, ec_tl, hec_e1⟩
    rcases List.exists_cons_of_ne_nil (show ec_tl ≠ [] by intro h; rw [hec_e1, h] at hclen; simp at hclen; omega)
      with ⟨v2, ec_tl2, hec_e2⟩
    have hec_nil : ec_tl2 = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hec_e1, hec_e2] at hclen; simp at hclen; omega
    have hec2 : ec_int = [v1, v2] := by rw [hec_e1, hec_e2, hec_nil]
    have h3m : 3 ∈ co := by rcases hYmem with h | h; exact (hpar3.2.2.1 h).elim; rwa [hY3e] at h
    have hv1 : 1 ≤ v1 := by have := hco_le_cint 3 h3m v1 (by rw [hec2]; simp); omega
    have hv2 : 1 ≤ v2 := by have := hco_le_cint 3 h3m v2 (by rw [hec2]; simp); omega
    rw [hec2] at hsum_c; simp at hsum_c
    have : v1 = 1 ∧ v2 = 1 ∧ ec0 = 0 ∧ c1 = 1 := by
      clear * - hv1 hv2 hsum_c hmsum hpar3 hc1; omega
    exact ⟨by rw [hec2, this.1, this.2.1], this.2.2.1, this.2.2.2⟩
  let c3 := co.count 3; let c2 := co.count 2
  have hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.coe_count]
    by_cases hx3 : x = 3
    · subst hx3; simp [c3]
    · by_cases hx2 : x = 2
      · subst hx2; simp [c2]
      · simp [Ne.symm hx3, Ne.symm hx2]
        exact List.count_eq_zero.mpr (fun hx => by have := hco_bd x hx; omega)
  have hco_s : co.sum = 3 * c3 + 2 * c2 := by
    have := congrArg Multiset.sum hco_ms; simp at this; omega
  have hco_len : co.length = c3 + c2 := by
    have := congrArg Multiset.card hco_ms; simp at this; omega
  have hc3_pos : 1 ≤ c3 := by
    have h3m : 3 ∈ co := by rcases hYmem with h | h; exact (hpar3.2.2.1 h).elim; rwa [hY3e] at h
    exact List.count_pos_iff.mpr h3m
  have hsum_b' : eb0 + b1 + b2 = c3 + c2 + 1 := by
    rw [heb_eq] at hsum_b; simp at hsum_b; clear * - hsum_b hco_len hec_eq; omega
  -- ALL three `m0, m1, m2 ≡ 2 mod 3`: try `(2, 2, 1)` first (packing into `m0+1, m1-1, m2`), else `(3, 1, 1)`!
  have hm_sum_c : m0 + m1 + m2 = 3 * c3 + 2 * c2 + 3 := by
    dsimp only [m0, m1, m2, l1_b, l3_b]; clear * - hpar3 hco_s; omega
  have hc2_mod : c2 % 3 = 0 := by clear * - hm_sum_c hmod2; omega
  have htot3 : c3 + 2 * (c2 / 3) = (m0 + 1) / 3 + (m1 - 1) / 3 + m2 / 3 := by
    clear * - hm_sum_c hmod2 hc2_mod; omega
  obtain ⟨a0, ha0c, ha0m, ha0e⟩ : ∃ a0, a0 ≤ c3 ∧ a0 ≤ (m0 + 1) / 3 ∧ (a0 = c3 ∨ a0 = (m0 + 1) / 3) :=
    ⟨min c3 ((m0 + 1) / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨a1, ha1c, ha1m, ha1e⟩ : ∃ a1, a1 ≤ c3 - a0 ∧ a1 ≤ (m1 - 1) / 3 ∧ (a1 = c3 - a0 ∨ a1 = (m1 - 1) / 3) :=
    ⟨min (c3 - a0) ((m1 - 1) / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  let a2 := c3 - a0 - a1
  have ha2m : a2 ≤ m2 / 3 := by
    dsimp only [a2]; rcases ha0e with rfl | rfl <;> rcases ha1e with rfl | rfl <;>
      clear * - ha0c ha0m ha1c ha1m htot3 <;> omega
  let r0 := m0 + 1 - 3 * a0; let r1 := m1 - 1 - 3 * a1; let r2 := m2 - 3 * a2
  have h3a0_le : 3 * a0 ≤ m0 + 1 := by clear * - ha0m; omega
  have h3a1_le : 3 * a1 + 1 ≤ m1 - 1 := by clear * - ha1m hmod2; omega
  have h3a2_le : 3 * a2 + 2 ≤ m2 := by clear * - ha2m hmod2; omega
  have hm012_ge : 2 ≤ m0 ∧ 2 ≤ m1 ∧ 2 ≤ m2 := by clear * - hmod2; omega
  have hr_tot : r0 + r1 + r2 = 2 * c2 + 3 := by
    dsimp only [r0, r1, r2, a2]; clear * - hm_sum_c ha0c ha1c h3a0_le h3a1_le h3a2_le hm012_ge; omega
  have hr1_ge1 : 1 ≤ r1 := by dsimp only [r1]; clear * - h3a1_le; omega
  have hr2_ge2 : 2 ≤ r2 := by dsimp only [r2]; clear * - h3a2_le; omega
  obtain ⟨bb0, hbb0c, hbb0r, hbb0e⟩ : ∃ bb0, bb0 ≤ c2 ∧ bb0 ≤ r0 / 2 ∧ (bb0 = c2 ∨ bb0 = r0 / 2) :=
    ⟨min c2 (r0 / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨bb1, hbb1c, hbb1r, hbb1e⟩ : ∃ bb1, bb1 ≤ c2 - bb0 ∧ bb1 ≤ (r1 - 1) / 2 ∧ (bb1 = c2 - bb0 ∨ bb1 = (r1 - 1) / 2) :=
    ⟨min (c2 - bb0) ((r1 - 1) / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  let bb2 := c2 - bb0 - bb1
  have h2bb0_le : 2 * bb0 ≤ r0 := by clear * - hbb0r; omega
  have h2bb1_le : 2 * bb1 + 1 ≤ r1 := by clear * - hbb1r hr1_ge1; omega
  have hbb0_m : bb0 = c2 ∨ r0 - 2 * bb0 ≤ 1 := by
    rcases hbb0e with h | h; exact Or.inl h; right; clear * - h; omega
  have hbb1_m : bb1 = c2 - bb0 ∨ r1 - 2 * bb1 ≤ 2 := by
    rcases hbb1e with h | h; exact Or.inl h; right; clear * - h hr1_ge1; omega
  have hrem : 2 * bb2 ≤ r2 ∧ r0 - 2 * bb0 ≤ 2 ∧ r1 - 2 * bb1 ≤ 2 ∧ r2 - 2 * bb2 ≤ 2 := by
    dsimp only [bb2]
    clear * - hbb0c h2bb0_le hbb1c h2bb1_le hbb0_m hbb1_m hr_tot hr1_ge1 hr2_ge2
    omega
  let k0 := a0 + bb0; let k1 := a1 + bb1; let k2 := a2 + bb2
  let e0 := r0 - 2 * bb0; let e1 := r1 - 2 * bb1; let e2 := r2 - 2 * bb2
  let M0 := e0 + k0; let M1 := e1 + k1; let M2 := e2 + k2
  let cap1 := min (eb0 + b1 + b2 - k2) (M0 + M1 - 1)
  let cap2 := min (eb0 + b1 + b2 - k0) (M1 + M2 - 1)
  have hcap1_lb : b2 ≤ cap1 := by
    apply le_min
    · dsimp only [k2, a2, bb2]
      dsimp only [r0, r1, r2, a2, bb2] at h2bb0_le h2bb1_le hrem
      clear * - ha0c ha1c h3a0_le h3a1_le h3a2_le hbb0c hbb1c h2bb0_le h2bb1_le hrem hm_sum_c hm012_ge hm2_le hsum_b' hb12 hb1_dom
      omega
    · dsimp only [M0, M1, e0, e1, k0, k1, r0, r1, r2, a2, bb2]
      dsimp only [r0, r1, r2, a2, bb2] at h2bb0_le h2bb1_le hrem
      clear * - ha0c ha1c h3a0_le h3a1_le h3a2_le hbb0c hbb1c h2bb0_le h2bb1_le hrem hm_sum_c hm012_ge hm2_le hsum_b' hb12 hb1_dom
      omega
  by_cases hcap2_ok : b2 ≤ cap2
  · rw [hec_eq.2.1, hec_eq.2.2, hM3e]
    exact s3_par3_build_221 hco_ge2 hco_ms hco_s heb_eq hec_eq.1 hb12 hb1_dom hsum_b'
      (by clear * - hpar3 hM3e; subst hM3e; exact hpar3.2.2.2)
      (by clear * - hmod2 hM3e; subst hM3e; exact hmod2)
      rfl ha0c (by dsimp only [m0] at ha0m; clear * - ha0m hM3e; subst hM3e; exact ha0m)
      ha1c (by dsimp only [m1, l1_b] at ha1m; clear * - ha1m hM3e; subst hM3e; exact ha1m)
      (by dsimp only [m2, l1_b, l3_b] at ha2m; clear * - ha2m hM3e; subst hM3e; exact ha2m)
      rfl hbb0c (by dsimp only [r0, m0] at hbb0r; clear * - hbb0r hM3e; subst hM3e; exact hbb0r)
      hbb1c (by have h1 : bb1 ≤ r1 / 2 := le_trans hbb1r (Nat.div_le_div_right (Nat.sub_le _ _))
                dsimp only [r1, m1, l1_b] at h1; clear * - h1 hM3e; subst hM3e; exact h1)
      (by dsimp only [r0, r1, r2, m0, m1, m2, l1_b, l3_b] at hrem; clear * - hrem hM3e; subst hM3e; exact hrem)
      (by dsimp only [cap1, M0, M1, e0, e1, k0, k1, k2, r0, r1, m0, m1, l1_b] at hcap1_lb; clear * - hcap1_lb hM3e; subst hM3e; exact hcap1_lb)
      (by dsimp only [cap2, M1, M2, e1, e2, k0, k1, k2, r1, r2, m1, m2, l1_b, l3_b] at hcap2_ok; clear * - hcap2_ok hM3e; subst hM3e; exact hcap2_ok)
      hd
  · -- `cap2 < b2`: shift to `(3, 1, 1)` on `(m0, m1 - 1, m2 + 1)`, filling Face 2 FIRST with 3s then 2s!
    obtain ⟨u2, hu2c, hu2m, hu2e⟩ : ∃ u2, u2 ≤ c3 ∧ u2 ≤ (m2 + 1) / 3 ∧ (u2 = c3 ∨ u2 = (m2 + 1) / 3) :=
      ⟨min c3 ((m2 + 1) / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
    obtain ⟨u1, hu1c, hu1m, hu1e⟩ : ∃ u1, u1 ≤ c3 - u2 ∧ u1 ≤ (m1 - 1) / 3 ∧ (u1 = c3 - u2 ∨ u1 = (m1 - 1) / 3) :=
      ⟨min (c3 - u2) ((m1 - 1) / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
    let u0 := c3 - u2 - u1
    have hu0m : u0 ≤ m0 / 3 := by
      dsimp only [u0]; rcases hu2e with rfl | rfl <;> rcases hu1e with rfl | rfl <;>
        clear * - hu2c hu2m hu1c hu1m htot3 hmod2 <;> omega
    let q0 := m0 - 3 * u0; let q1 := m1 - 1 - 3 * u1; let q2 := m2 + 1 - 3 * u2
    have h3u0_le : 3 * u0 + 2 ≤ m0 := by clear * - hu0m hmod2; omega
    have h3u1_le : 3 * u1 + 1 ≤ m1 - 1 := by clear * - hu1m hmod2; omega
    have h3u2_le : 3 * u2 ≤ m2 + 1 := by clear * - hu2m; omega
    have hqt_s : q0 + q1 + q2 = 2 * c2 + 3 := by
      dsimp only [q0, q1, q2, u0]; clear * - hm_sum_c hu2c hu1c h3u0_le h3u1_le h3u2_le hm012_ge; omega
    obtain ⟨v2, hv2c, hv2q, hv2e⟩ : ∃ v2, v2 ≤ c2 ∧ v2 ≤ q2 / 2 ∧ (v2 = c2 ∨ v2 = q2 / 2) :=
      ⟨min c2 (q2 / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
    obtain ⟨v1, hv1c, hv1q, hv1e⟩ : ∃ v1, v1 ≤ c2 - v2 ∧ v1 ≤ q1 / 2 ∧ (v1 = c2 - v2 ∨ v1 = q1 / 2) :=
      ⟨min (c2 - v2) (q1 / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
    let v0 := c2 - v2 - v1
    have h2v2_le : 2 * v2 ≤ q2 := by clear * - hv2q; omega
    have h2v1_le : 2 * v1 ≤ q1 := by clear * - hv1q; omega
    have hv2_m : v2 = c2 ∨ q2 - 2 * v2 ≤ 1 := by
      rcases hv2e with h | h; exact Or.inl h; right; clear * - h; omega
    have hv1_m : v1 = c2 - v2 ∨ q1 - 2 * v1 ≤ 1 := by
      rcases hv1e with h | h; exact Or.inl h; right; clear * - h; omega
    have hv0q : 2 * v0 ≤ q0 ∧ q2 - 2 * v2 ≤ 1 := by
      have hq0_ge2 : 2 ≤ q0 := by dsimp only [q0]; clear * - h3u0_le; omega
      have hq1_ge1 : 1 ≤ q1 := by dsimp only [q1]; clear * - h3u1_le; omega
      dsimp only [v0]
      clear * - hv2c h2v2_le hv1c h2v1_le hv2_m hv1_m hqt_s hq0_ge2 hq1_ge1
      omega
    have hek2_le : u2 + v2 + (q2 - 2 * v2) ≤ eb0 := by
      have hcap2_lt : eb0 + b1 + b2 - (a0 + bb0) < b2 ∨
          ((m1 - 1 - 3 * a1) - 2 * bb1 + (a1 + bb1)) + ((m2 - 3 * a2) - 2 * bb2 + (a2 + bb2)) - 1 < b2 := by
        by_contra h; rw [not_or, not_lt, not_lt] at h; exact hcap2_ok (le_min h.1 h.2)
      exact s3_par3_mod2_hek2_aux
        (by dsimp only [a2]; clear * - ha0c ha1c; omega)
        (by dsimp only [bb2]; clear * - hbb0c hbb1c; omega)
        hm_sum_c hm012_ge (by dsimp only [m0, m2, l1_b, l3_b]; clear * - hqt hM3e hmod2; omega)
        h3a2_le hrem.2.2.1 hrem.2.2.2
        hsum_b' hb12 hb1_dom hc3_pos
        (by rcases hu2e with rfl | rfl; exact hc3_pos; clear * - hm012_ge; omega)
        hu2c h3u2_le hv2c h2v2_le hv0q.2
        (by rcases ha0e with h | h; exact Or.inl h; right; clear * - h hmod2; omega)
        (by rcases hu2e with h | h; exact Or.inl h; right; clear * - h hmod2; omega)
        hcap2_lt
    rw [hec_eq.2.1, hec_eq.2.2, hM3e]
    exact s3_par3_build_311 hco_ge2 hco_ms hco_s heb_eq hec_eq.1 hsum_b'
      (by clear * - hpar3 hM3e; subst hM3e; exact hpar3.2.2.2)
      (by clear * - hmod2 hM3e; subst hM3e; exact hmod2)
      rfl hu2c (by dsimp only [m2, l1_b, l3_b] at hu2m; clear * - hu2m hM3e; subst hM3e; exact hu2m)
      hu1c (by dsimp only [m1, l1_b] at hu1m; clear * - hu1m hM3e; subst hM3e; exact hu1m)
      (by dsimp only [m0] at hu0m; clear * - hu0m hM3e; subst hM3e; exact hu0m)
      rfl hv2c (by dsimp only [q2, m2, l1_b, l3_b] at hv2q; clear * - hv2q hM3e; subst hM3e; exact hv2q)
      hv1c (by dsimp only [q1, m1, l1_b] at hv1q; clear * - hv1q hM3e; subst hM3e; exact hv1q)
      (by dsimp only [q0, q2, m0, m2, l1_b, l3_b] at hv0q; clear * - hv0q hM3e; subst hM3e; exact hv0q)
      (by dsimp only [q2, m2, l1_b, l3_b] at hek2_le; clear * - hek2_le hM3e; subst hM3e; exact hek2_le) hd

private lemma s3_par3_nmod2_K_aux
    {m0 m1 m2 eb0 b1 b2 c3 c2 a0 a1 a2 bb0 bb1 bb2 : ℕ}
    (ha : a0 + a1 + a2 = c3) (hbb : bb0 + bb1 + bb2 = c2)
    (hm_sum : m0 + m1 + m2 = 3 * c3 + 2 * c2 + 3)
    (hm1 : m1 ≤ m0 + m2) (hm2 : m2 ≤ m0 + m1)
    (h3a0 : 3 * a0 ≤ m0) (h3a1 : 3 * a1 ≤ m1) (h3a2 : 3 * a2 ≤ m2)
    (h2bb0 : 2 * bb0 ≤ m0 - 3 * a0) (h2bb1 : 2 * bb1 ≤ m1 - 3 * a1) (h2bb2 : 2 * bb2 ≤ m2 - 3 * a2)
    (he1 : (m1 - 3 * a1) - 2 * bb1 ≤ 2) (he2 : (m2 - 3 * a2) - 2 * bb2 ≤ 2)
    (hsum_b : eb0 + b1 + b2 = c3 + c2 + 1) (hb12 : b2 ≤ b1) (hb1_dom : b1 ≤ eb0 + 1) :
    let k0 := a0 + bb0; let k1 := a1 + bb1; let k2 := a2 + bb2
    let M0 := (m0 - 3 * a0 - 2 * bb0) + k0
    let M1 := (m1 - 3 * a1 - 2 * bb1) + k1
    let M2 := (m2 - 3 * a2 - 2 * bb2) + k2
    b2 ≤ min (eb0 + b1 + b2 - k2) (M0 + M1 - 1) ∧
    b2 ≤ min (eb0 + b1 + b2 - k1) (M0 + M2 - 1) ∧
    eb0 + b1 + b2 ≤ min (eb0 + b1 + b2 - k2) (M0 + M1 - 1) + min (eb0 + b1 + b2 - k1) (M0 + M2 - 1) := by
  obtain ⟨e0, he0_eq⟩ : ∃ e0, e0 = m0 - 3 * a0 - 2 * bb0 := ⟨_, rfl⟩
  obtain ⟨e1, he1_eq⟩ : ∃ e1, e1 = m1 - 3 * a1 - 2 * bb1 := ⟨_, rfl⟩
  obtain ⟨e2, he2_eq⟩ : ∃ e2, e2 = m2 - 3 * a2 - 2 * bb2 := ⟨_, rfl⟩
  have he0_add : e0 + 3 * a0 + 2 * bb0 = m0 := by clear * - he0_eq h3a0 h2bb0; omega
  have he1_add : e1 + 3 * a1 + 2 * bb1 = m1 := by clear * - he1_eq h3a1 h2bb1; omega
  have he2_add : e2 + 3 * a2 + 2 * bb2 = m2 := by clear * - he2_eq h3a2 h2bb2; omega
  have he1_le : e1 ≤ 2 := by rw [he1_eq]; exact he1
  have he2_le : e2 ≤ 2 := by rw [he2_eq]; exact he2
  dsimp only
  rw [← he0_eq, ← he1_eq, ← he2_eq]
  clear he0_eq he1_eq he2_eq h3a0 h3a1 h3a2 h2bb0 h2bb1 h2bb2 he1 he2
  have hK1_1 : b2 ≤ eb0 + b1 + b2 - (a2 + bb2) := by omega
  have hK1_2 : b2 ≤ (e0 + (a0 + bb0)) + (e1 + (a1 + bb1)) - 1 := by omega
  have hK3_1 : b2 ≤ eb0 + b1 + b2 - (a1 + bb1) := by omega
  have hK3_2 : b2 ≤ (e0 + (a0 + bb0)) + (e2 + (a2 + bb2)) - 1 := by omega
  refine ⟨le_min hK1_1 hK1_2, le_min hK3_1 hK3_2, ?_⟩
  rcases min_choice (eb0 + b1 + b2 - (a2 + bb2)) ((e0 + (a0 + bb0)) + (e1 + (a1 + bb1)) - 1) with h1 | h1 <;>
  rcases min_choice (eb0 + b1 + b2 - (a1 + bb1)) ((e0 + (a0 + bb0)) + (e2 + (a2 + bb2)) - 1) with h3 | h3 <;>
  · rw [h1, h3]; omega

private lemma s3_par3_build_nmod2
    {d p q t eb0 b1 b2 c3 c2 a0 a1 a2 bb0 bb1 bb2 : ℕ}
    {eb_int ec_int co : List ℕ}
    (ht4 : 4 ≤ t) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (heb_eq : eb_int = [b1, b2]) (hec_eq : ec_int = [1, 1])
    (hb12 : b2 ≤ b1) (hb1_dom : b1 ≤ eb0 + 1) (hsum_b' : eb0 + b1 + b2 = c3 + c2 + 1)
    (ha : a0 + a1 + a2 = c3) (hbb : bb0 + bb1 + bb2 = c2)
    (hm_sum_c : (t - 3) + (p - 2) + (q - 2) = 3 * c3 + 2 * c2 + 3)
    (hm1 : p - 2 ≤ (t - 3) + (q - 2)) (hm2 : q - 2 ≤ (t - 3) + (p - 2))
    (h3a0 : 3 * a0 ≤ t - 3) (h3a1 : 3 * a1 ≤ p - 2) (h3a2 : 3 * a2 ≤ q - 2)
    (h2bb0 : 2 * bb0 ≤ t - 3 - 3 * a0) (h2bb1 : 2 * bb1 ≤ p - 2 - 3 * a1) (h2bb2 : 2 * bb2 ≤ q - 2 - 3 * a2)
    (he1_le : (p - 2 - 3 * a1) - 2 * bb1 ≤ 2) (he2_le : (q - 2 - 3 * a2) - 2 * bb2 ≤ 2)
    (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * 3 + 1) - co.length - 1) 1 ∧
      fullCycleType z =
        (3 + 0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let D0 := Multiset.replicate a0 3 + Multiset.replicate bb0 2
  let D1 := Multiset.replicate a1 3 + Multiset.replicate bb1 2
  let D2 := Multiset.replicate a2 3 + Multiset.replicate bb2 2
  have hDms : D0 + D1 + D2 = (co : Multiset ℕ) := by
    rw [hco_ms]; dsimp only [D0, D1, D2]
    have h3 : Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3 =
        Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
    have h2 : Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2 =
        Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
    calc (Multiset.replicate a0 3 + Multiset.replicate bb0 2) +
          (Multiset.replicate a1 3 + Multiset.replicate bb1 2) +
          (Multiset.replicate a2 3 + Multiset.replicate bb2 2)
        = (Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3) +
          (Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2) := by abel
      _ = _ := by rw [h3, h2]
  have hDpos := s3_s0_Cpos_of hco_ge2 hDms
  have hD0s : D0.sum = 3 * a0 + 2 * bb0 := by simp [D0]; omega
  have hD1s : D1.sum = 3 * a1 + 2 * bb1 := by simp [D1]; omega
  have hD2s : D2.sum = 3 * a2 + 2 * bb2 := by simp [D2]; omega
  have hD0c : D0.card = a0 + bb0 := by simp [D0]
  have hD1c : D1.card = a1 + bb1 := by simp [D1]
  have hD2c : D2.card = a2 + bb2 := by simp [D2]
  obtain ⟨e0, he0_eq⟩ : ∃ x, x = (t - 3 - 3 * a0) - 2 * bb0 := ⟨_, rfl⟩
  obtain ⟨e1, he1_eq⟩ : ∃ x, x = (p - 2 - 3 * a1) - 2 * bb1 := ⟨_, rfl⟩
  obtain ⟨e2, he2_eq⟩ : ∃ x, x = (q - 2 - 3 * a2) - 2 * bb2 := ⟨_, rfl⟩
  have he0_add : e0 + 3 * a0 + 2 * bb0 = t - 3 := by clear * - he0_eq h3a0 h2bb0; omega
  have he1_add : e1 + 3 * a1 + 2 * bb1 = p - 2 := by clear * - he1_eq h3a1 h2bb1; omega
  have he2_add : e2 + 3 * a2 + 2 * bb2 = q - 2 := by clear * - he2_eq h3a2 h2bb2; omega
  have he_sum : e0 + e1 + e2 = 3 := by clear * - he0_add he1_add he2_add ha hbb hm_sum_c; omega
  have he1_b : e1 ≤ 2 := he1_eq ▸ he1_le
  have he2_b : e2 ≤ 2 := he2_eq ▸ he2_le
  have hK_all := s3_par3_nmod2_K_aux ha hbb hm_sum_c hm1 hm2 h3a0 h3a1 h3a2 h2bb0 h2bb1 h2bb2 he1_le he2_le hsum_b' hb12 hb1_dom
  dsimp only at hK_all
  rw [← he0_eq, ← he1_eq, ← he2_eq] at hK_all
  obtain ⟨K1, hK1⟩ : ∃ x, x = min (eb0 + b1 + b2 - (a2 + bb2)) ((e0 + (a0 + bb0)) + (e1 + (a1 + bb1)) - 1) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ x, x = min (eb0 + b1 + b2 - (a1 + bb1)) ((e0 + (a0 + bb0)) + (e2 + (a2 + bb2)) - 1) := ⟨_, rfl⟩
  have hK1_l : K1 ≤ eb0 + b1 + b2 - (a2 + bb2) := hK1 ▸ Nat.min_le_left _ _
  have hK1_r : K1 ≤ (e0 + (a0 + bb0)) + (e1 + (a1 + bb1)) - 1 := hK1 ▸ Nat.min_le_right _ _
  have hK3_l : K3 ≤ eb0 + b1 + b2 - (a1 + bb1) := hK3 ▸ Nat.min_le_left _ _
  have hK3_r : K3 ≤ (e0 + (a0 + bb0)) + (e2 + (a2 + bb2)) - 1 := hK3 ▸ Nat.min_le_right _ _
  have hK1_lb : b2 ≤ K1 := hK1 ▸ hK_all.1
  have hK3_lb : b2 ≤ K3 := hK3 ▸ hK_all.2.1
  have hK_sum : eb0 + b1 + b2 ≤ K1 + K3 := hK1 ▸ hK3 ▸ hK_all.2.2
  let Lb1 := if K3 ≤ K1 then [b1] else [b2]
  let Lb3 := if K3 ≤ K1 then [b2] else [b1]
  have hLb_sum : Lb1.sum + Lb3.sum = b1 + b2 := by
    dsimp only [Lb1, Lb3]; split_ifs
    · simp only [List.sum_cons, List.sum_nil, add_zero]
    · simp only [List.sum_cons, List.sum_nil, add_zero, add_comm]
  have hLb_caps : Lb1.sum ≤ K1 ∧ Lb3.sum ≤ K3 := by
    dsimp only [Lb1, Lb3]; split_ifs with hle <;>
      (simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hle hK1_lb hK3_lb hK_sum hb12 hb1_dom; omega)
  have hres := s3_thetaWB_s0_from_split (l₁ := 2) (l₂ := 1) (l₃ := 2) (M := 3)
    (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := 0) (c1 := 1)
    (Lb1 := Lb1) (Lb2 := []) (Lb3 := Lb3) (Lc1 := [1]) (Lc2 := []) (Lc3 := [1])
    (by omega) le_rfl (by omega) rfl (by clear * - ht4; omega) (by clear * - hp2; omega) (by clear * - hq2; omega)
    (by dsimp only [Lb1]; split_ifs <;> rfl) rfl (by dsimp only [Lb3]; split_ifs <;> rfl)
    rfl rfl rfl hDpos.1 hDpos.2.1 hDpos.2.2
    (by rw [hD0s]; clear * - he0_add; omega)
    (by rw [hD1s]; clear * - he1_add; omega)
    (by rw [hD2s]; clear * - he2_add; omega)
    (by rw [hD0c, hD1c, hD2c]; simp only [List.sum_nil, add_zero]; clear * - hLb_sum hsum_b' ha hbb; omega)
    (by rw [hD0s, hD1s, hD2s]; simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]; clear * - he0_add he1_add he2_add he_sum; omega)
    (by rw [hD2c]; simp only [List.sum_nil, add_zero]; clear * - hLb_caps hLb_sum hK1_l hsum_b' ha hbb; omega)
    (by rw [hD0c]; simp only [List.sum_nil, add_zero, zero_add]; clear * - hLb_sum hsum_b' ha hbb; omega)
    (by rw [hD1c]; simp only [List.sum_nil, add_zero]; clear * - hLb_caps hLb_sum hK3_l hsum_b' ha hbb; omega)
    (by rw [hD0s, hD1s]; simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - he0_add he1_add he_sum he2_b; omega)
    (by simp)
    (by rw [hD0s, hD2s]; simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - he0_add he2_add he_sum he1_b; omega)
    (by rw [hD0s, hD1s, hD0c, hD1c]; simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hLb_caps hK1_r he0_add he1_add he_sum he2_b; omega)
    (by simp)
    (by rw [hD0s, hD2s, hD0c, hD2c]; simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hLb_caps hK3_r he0_add he2_add he_sum he1_b; omega) hd
  have hmb : (Lb1.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    rw [heb_eq]; dsimp only [Lb1, Lb3]; split_ifs
    · simp [← Multiset.cons_coe, ← Multiset.singleton_add]
    · simp [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
  have hmc : (([1] : List ℕ).map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (([1] : List ℕ).map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
    rw [hec_eq]; simp [← Multiset.cons_coe, ← Multiset.singleton_add]
  rw [hDms, hmb, hmc,
    s3_s0_rep_eq (M := 3) hco_ge2 (by omega) le_rfl (by omega) (by omega)
      (by clear * - ht4; omega) (by clear * - hp2; omega) (by clear * - hq2; omega) hDms
      (by rw [hD0s]; clear * - he0_add; omega)
      (by rw [hD1s]; clear * - he1_add; omega)
      (by rw [hD2s]; clear * - he2_add; omega)] at hres
  exact hres

private lemma s3_thetaWB_s0_regIIb_par3_nmod2
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (ht_gt_M : M + 1 ≤ t) (hm0_ge_Y : co ≠ [] → Y - 1 ≤ t - M)
    (hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))
    (hpar3 : Y = 3 ∧ M = 3 ∧ co ≠ [] ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = co.sum + 3)
    (hmod2 : ¬ ((t - M) % 3 = 2 ∧ (p - (M + 1) / 2) % 3 = 2 ∧ (q - ((M + 1) - (M + 1) / 2)) % 3 = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _u : True := by
    let _ := hM3; let _ := hq3; let _ := hqt; let _ := hnot3A
    let _ := hcpw; let _ := hcopw; let _ := hcdom; let _ := hco_le_c0
    let _ := hY2; let _ := hYgap; trivial
  clear _u hnot3A hcpw hcopw hcdom hco_le_c0 hY2 hYgap hq3
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hM3e : M = 3 := hpar3.2.1
  have hY3e : Y = 3 := hpar3.1
  have hm1_le : p - 2 ≤ (t - 3) + (q - 2) := by clear * - hpq hqt ht_gt_M hM3e hRegIIb; subst hM3e; omega
  have hm2_le : q - 2 ≤ (t - 3) + (p - 2) := by clear * - hRegIIb hM3e; subst hM3e; exact hRegIIb.2.2
  have hmsum : (t - 3) + (p - 2) + (q - 2) = (t + p + q) - (2 * M + 1) := by
    clear * - hM3e ht_gt_M hRegIIb hd_ge; subst hM3e; omega
  rcases List.exists_cons_of_ne_nil (show eb_int ≠ [] by intro h; rw [h] at hblen; simp at hblen; clear * - hblen hM3e; omega)
    with ⟨b1, eb_tl, heb_e1⟩
  rcases List.exists_cons_of_ne_nil (show eb_tl ≠ [] by intro h; rw [heb_e1, h] at hblen; simp at hblen; clear * - hblen hM3e; omega)
    with ⟨b2, eb_tl2, heb_e2⟩
  have heb_nil : eb_tl2 = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [heb_e1, heb_e2] at hblen; simp at hblen; clear * - hblen hM3e; omega
  have heb_eq : eb_int = [b1, b2] := by rw [heb_e1, heb_e2, heb_nil]
  have hb12 : b2 ≤ b1 := by rw [heb_eq] at hbpw; exact (List.pairwise_cons.mp hbpw).1 b2 (by simp)
  have hb1_dom : b1 ≤ eb0 + 1 := hbdom b1 (by rw [heb_eq]; simp)
  have hec_eq : ec_int = [1, 1] ∧ ec0 = 0 ∧ c1 = 1 := by
    rcases List.exists_cons_of_ne_nil (show ec_int ≠ [] by intro h; rw [h] at hclen; simp at hclen; clear * - hclen hM3e; omega)
      with ⟨v1, ec_tl, hec_e1⟩
    rcases List.exists_cons_of_ne_nil (show ec_tl ≠ [] by intro h; rw [hec_e1, h] at hclen; simp at hclen; clear * - hclen hM3e; omega)
      with ⟨v2, ec_tl2, hec_e2⟩
    have hec_nil : ec_tl2 = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hec_e1, hec_e2] at hclen; simp at hclen; clear * - hclen hM3e; omega
    have hec2 : ec_int = [v1, v2] := by rw [hec_e1, hec_e2, hec_nil]
    have h3m : 3 ∈ co := by rcases hYmem with h | h; exact (hpar3.2.2.1 h).elim; rwa [hY3e] at h
    have hv1 : 1 ≤ v1 := by have := hco_le_cint 3 h3m v1 (by rw [hec2]; simp); clear * - this; omega
    have hv2 : 1 ≤ v2 := by have := hco_le_cint 3 h3m v2 (by rw [hec2]; simp); clear * - this; omega
    rw [hec2] at hsum_c; simp at hsum_c
    have : v1 = 1 ∧ v2 = 1 ∧ ec0 = 0 ∧ c1 = 1 := by
      clear * - hv1 hv2 hsum_c hmsum hpar3 hc1 hM3e; subst hM3e; omega
    exact ⟨by rw [hec2, this.1, this.2.1], this.2.2.1, this.2.2.2⟩
  let c3 := co.count 3; let c2 := co.count 2
  have hco_ms : (co : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.coe_count]
    by_cases hx3 : x = 3
    · subst hx3; simp [c3]
    · by_cases hx2 : x = 2
      · subst hx2; simp [c2]
      · simp [Ne.symm hx3, Ne.symm hx2]
        exact List.count_eq_zero.mpr (fun hx => by have := hco_bd x hx; clear * - this hx3 hx2 hY3e; omega)
  have hco_s : co.sum = 3 * c3 + 2 * c2 := by
    have := congrArg Multiset.sum hco_ms; simp at this; clear * - this; omega
  have hco_len : co.length = c3 + c2 := by
    have := congrArg Multiset.card hco_ms; simp at this; clear * - this; omega
  have hsum_b' : eb0 + b1 + b2 = c3 + c2 + 1 := by
    rw [heb_eq] at hsum_b; simp at hsum_b; clear * - hsum_b hco_len hec_eq; omega
  obtain ⟨m0, hm0_def⟩ : ∃ x, x = t - 3 := ⟨_, rfl⟩
  obtain ⟨m1, hm1_def⟩ : ∃ x, x = p - 2 := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ x, x = q - 2 := ⟨_, rfl⟩
  have hm_sum_c : m0 + m1 + m2 = 3 * c3 + 2 * c2 + 3 := by
    rw [hm0_def, hm1_def, hm2_def]; clear * - hpar3 hco_s hM3e; subst hM3e; omega
  have hc3_le : c3 ≤ m0 / 3 + m1 / 3 + m2 / 3 := by
    have hnot2 : ¬ (m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2) := by
      rw [hm0_def, hm1_def, hm2_def]; clear * - hmod2 hM3e; subst hM3e; exact hmod2
    clear * - hm_sum_c hnot2; omega
  clear hmod2
  obtain ⟨a1, ha1c, ha1m, ha1e⟩ : ∃ a1, a1 ≤ c3 ∧ a1 ≤ m1 / 3 ∧ (a1 = c3 ∨ a1 = m1 / 3) :=
    ⟨min c3 (m1 / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨a2, ha2c, ha2m, ha2e⟩ : ∃ a2, a2 ≤ c3 - a1 ∧ a2 ≤ m2 / 3 ∧ (a2 = c3 - a1 ∨ a2 = m2 / 3) :=
    ⟨min (c3 - a1) (m2 / 3), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  let a0 := c3 - a1 - a2
  have ha0m : a0 ≤ m0 / 3 := by
    dsimp only [a0]; rcases ha1e with rfl | rfl <;> rcases ha2e with rfl | rfl <;>
      clear * - ha1c ha1m ha2c ha2m hc3_le <;> omega
  have h3a0 : 3 * a0 ≤ m0 := by clear * - ha0m; omega
  have h3a1 : 3 * a1 ≤ m1 := by clear * - ha1m; omega
  have h3a2 : 3 * a2 ≤ m2 := by clear * - ha2m; omega
  let r0 := m0 - 3 * a0; let r1 := m1 - 3 * a1; let r2 := m2 - 3 * a2
  have hr_tot : r0 + r1 + r2 = 2 * c2 + 3 := by
    dsimp only [r0, r1, r2, a0]; clear * - hm_sum_c ha1c ha2c h3a0 h3a1 h3a2; omega
  have hm0_2 : 2 ≤ m0 := by
    have := hm0_ge_Y hpar3.2.2.1; rw [hm0_def]; clear * - this hY3e hM3e; omega
  have hr0_or_r1 : 2 ≤ r0 ∨ r1 ≤ 2 := by
    rcases ha1e with h1 | h1
    · left; dsimp only [r0, a0]; clear * - h1 hm0_2; omega
    · right; dsimp only [r1]; clear * - h1; omega
  have hr0_or_r2 : 2 ≤ r0 ∨ r2 ≤ 2 := by
    rcases ha2e with h2 | h2
    · left; dsimp only [r0, a0]; clear * - h2 ha1c hm0_2; omega
    · right; dsimp only [r2]; clear * - h2; omega
  obtain ⟨bb1, hbb1c, hbb1r, hbb1e⟩ : ∃ bb1, bb1 ≤ c2 ∧ bb1 ≤ r1 / 2 ∧ (bb1 = c2 ∨ bb1 = r1 / 2) :=
    ⟨min c2 (r1 / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨bb2, hbb2c, hbb2r, hbb2e⟩ : ∃ bb2, bb2 ≤ c2 - bb1 ∧ bb2 ≤ r2 / 2 ∧ (bb2 = c2 - bb1 ∨ bb2 = r2 / 2) :=
    ⟨min (c2 - bb1) (r2 / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  let bb0 := c2 - bb1 - bb2
  have h2bb1 : 2 * bb1 ≤ r1 := by clear * - hbb1r; omega
  have h2bb2 : 2 * bb2 ≤ r2 := by clear * - hbb2r; omega
  have hbb1_max : bb1 = c2 ∨ r1 - 2 * bb1 ≤ 1 := by
    rcases hbb1e with h | h; exact Or.inl h; right; clear * - h; omega
  have hbb2_max : bb2 = c2 - bb1 ∨ r2 - 2 * bb2 ≤ 1 := by
    rcases hbb2e with h | h; exact Or.inl h; right; clear * - h; omega
  have hrem : 2 * bb0 ≤ r0 ∧ r1 - 2 * bb1 ≤ 2 ∧ r2 - 2 * bb2 ≤ 2 := by
    dsimp only [bb0]
    clear * - hbb1c h2bb1 hbb2c h2bb2 hbb1_max hbb2_max hr_tot hr0_or_r1 hr0_or_r2
    omega
  rw [hec_eq.2.1, hec_eq.2.2, hM3e]
  exact s3_par3_build_nmod2 (a0 := a0) (a1 := a1) (a2 := a2) (bb0 := bb0) (bb1 := bb1) (bb2 := bb2)
    (by clear * - ht_gt_M hM3e; omega) hp2
    (by clear * - hRegIIb hM3e; subst hM3e; omega)
    hco_ge2 hco_ms heb_eq hec_eq.1 hb12 hb1_dom hsum_b'
    (by dsimp only [a0]; clear * - ha1c ha2c; omega)
    (by dsimp only [bb0]; clear * - hbb1c hbb2c; omega)
    (hm0_def ▸ hm1_def ▸ hm2_def ▸ hm_sum_c) hm1_le hm2_le
    (hm0_def ▸ h3a0) (hm1_def ▸ h3a1) (hm2_def ▸ h3a2)
    (by dsimp only [r0] at hrem; rw [← hm0_def]; exact hrem.1)
    (by dsimp only [r1] at h2bb1; rw [← hm1_def]; exact h2bb1)
    (by dsimp only [r2] at h2bb2; rw [← hm2_def]; exact h2bb2)
    (by dsimp only [r1] at hrem; rw [← hm1_def]; exact hrem.2.1)
    (by dsimp only [r2] at hrem; rw [← hm2_def]; exact hrem.2.2) hd

private lemma s3_thetaWB_s0_regIIb_par3
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (ht_gt_M : M + 1 ≤ t) (hm0_ge_Y : co ≠ [] → Y - 1 ≤ t - M)
    (hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))
    (hpar3 : Y = 3 ∧ M = 3 ∧ co ≠ [] ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = co.sum + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hmod2 : (t - M) % 3 = 2 ∧ (p - (M + 1) / 2) % 3 = 2 ∧ (q - ((M + 1) - (M + 1) / 2)) % 3 = 2
  · exact s3_thetaWB_s0_regIIb_par3_mod2 hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
      hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
      ht_gt_M hm0_ge_Y hRegIIb hpar3 hmod2
  · exact s3_thetaWB_s0_regIIb_par3_nmod2 hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
      hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
      ht_gt_M hm0_ge_Y hRegIIb hpar3 hmod2

private lemma s3_thetaWB_s0_regIIb_gen
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (hRegI : ¬ (M + 2 ≤ max 1 (M - q / 2) + max 1 (M - t / 2) + max 1 (M - p / 2)))
    (ht_gt_M : M + 1 ≤ t) (hm0_ge_Y : co ≠ [] → Y - 1 ≤ t - M)
    (hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))
    (hpar2 : ¬ (Y = 2 ∧ (t - M) % 2 = 1 ∧ (p - (M + 1) / 2) % 2 = 1 ∧
      (q - ((M + 1) - (M + 1) / 2)) % 2 = 1 ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = 2 * co.length + 1))
    (hpar3 : ¬ (Y = 3 ∧ M = 3 ∧ co ≠ [] ∧
      (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = co.sum + 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht_ge2_even : M % 2 = 0 → M + 2 ≤ t := fun hMe => by
    by_contra hlt
    have ht_eq : t = M + 1 := by clear * - ht_gt_M hlt; omega
    have hI : (M - q / 2) + (M - t / 2) + (M - p / 2) ≤ M + 1 := by
      have h1 := le_max_right 1 (M - q / 2)
      have h2 := le_max_right 1 (M - t / 2)
      have h3 := le_max_right 1 (M - p / 2)
      clear * - hRegI h1 h2 h3; omega
    clear * - hI ht_eq hMe hM3 hpq hqt; omega
  have _u : True := by
    let _ := hp2; let _ := hq3; let _ := hnot3A; let _ := hco_le_c0
    let _ := hco_le_cint; let _ := hYmem; trivial
  clear _u hRegI hp2 hq3 hnot3A hco_le_c0 hco_le_cint hYmem
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  have hco_ne_gap := s3_s0_co_ne_gap hM3 hco_sum_le hYgap
  have hrep_eq := fun (l₁ l₂ l₃ : ℕ) (C0 C1 C2 : Multiset ℕ) => s3_s0_rep_eq (M := M) (p := p) (q := q) (t := t) (c1 := c1) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  have hCpos_of := fun (C0 C1 C2 : Multiset ℕ) => s3_s0_Cpos_of (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  let l1_b := (M + 1) / 2
  let l3_b := (M + 1) - l1_b
  have hl1_b : 1 ≤ l1_b := by dsimp only [l1_b]; clear * - hM3; omega
  have hl3_b : 1 ≤ l3_b := by dsimp only [l1_b, l3_b]; clear * - hM3; omega
  have hM_b : M = l1_b + 1 + l3_b - 2 := by dsimp only [l1_b, l3_b]; clear * - hM3; omega
  have hl13_eq : l1_b + l3_b - 1 = M := by dsimp only [l1_b, l3_b]; clear * - hM3; omega
  have hl11_eq : l1_b + 1 - 1 = l1_b := by clear * -; omega
  have hl31_eq : 1 + l3_b - 1 = l3_b := by clear * -; omega
  obtain ⟨m0, hm0_def⟩ : ∃ x, x = t - M := ⟨_, rfl⟩
  obtain ⟨m1, hm1_def⟩ : ∃ x, x = p - l1_b := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ x, x = q - l3_b := ⟨_, rfl⟩
  have hm1_le : m1 ≤ m0 + m2 := by
    rw [hm0_def, hm1_def, hm2_def]; dsimp only [l1_b, l3_b]; clear * - hM3 hpq hqt ht_gt_M hRegIIb; omega
  have hm2_le : m2 ≤ m0 + m1 := by
    rw [hm0_def, hm1_def, hm2_def]; exact hRegIIb.2.2
  have hmsum : m0 + m1 + m2 = (t + p + q) - (2 * M + 1) := by
    rw [hm0_def, hm1_def, hm2_def]; dsimp only [l1_b, l3_b]; clear * - hM3 ht_gt_M hRegIIb hd_ge; omega
  have hsum_c_m : ec0 + ec_int.sum + c1 + co.sum = m0 + m1 + m2 := by rw [hmsum]; exact hsum_c
  -- General Regime IIb: `s3_pack_co_ge2_bal` + `list_alt_split` + `list_alt_split_opp`!
  have hpack_bal : ∃ C0 C1 C2 : Multiset ℕ,
      C0 + C1 + C2 = (co : Multiset ℕ) ∧
      C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
      (m1 - C1.sum) ≤ (m0 - C0.sum) + (m2 - C2.sum) + c1 ∧
      (m2 - C2.sum) ≤ (m0 - C0.sum) + (m1 - C1.sum) + c1 ∧
      (m1 - C1.sum) + C1.card ≤ ((m0 - C0.sum) + C0.card) + ((m2 - C2.sum) + C2.card) ∧
      (co.sum + 2 ≤ m0 + m1 + m2 → m1 + 1 ≤ m0 + m2 →
        (m1 - C1.sum) + C1.card + 1 ≤ ((m0 - C0.sum) + C0.card) + ((m2 - C2.sum) + C2.card)) ∧
      (m2 - C2.sum) + C2.card ≤ ((m0 - C0.sum) + C0.card) + ((m1 - C1.sum) + C1.card) ∧
      C1.card ≤ C0.card + C2.card + c1 ∧
      C2.card ≤ C0.card + C1.card + c1 + 1 := by
    by_cases hnil : co = []
    · subst hnil
      exact ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        by simp; clear * - hm1_le; omega, by simp; clear * - hm2_le; omega,
        by simp; clear * - hm1_le; omega, fun _ hs => by simp; clear * - hs; omega,
        by simp; clear * - hm2_le; omega, by simp, by simp⟩
    · have hm0_Y : Y - 1 ≤ m0 := by rw [hm0_def]; exact hm0_ge_Y hnil
      have hgap_bal : (3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + m1 + m2 + 2) ∨
          (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2) := by
        by_cases hY2' : Y = 2
        · have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; clear * - this hY2'; omega
          have hco_sum2 : co.sum = 2 * co.length := by
            have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
              induction L with
              | nil => simp
              | cons u us ihu =>
                have h1 := hL u (by simp); have h2 := ihu (fun z hz => hL z (by simp [hz]))
                simp; clear * - h1 h2; omega
            exact haux co hco_all2
          right; refine ⟨hY2', ?_⟩
          have htot_ge : 2 * co.length + 1 ≤ m0 + m1 + m2 := by
            clear * - hsum_c_m hc1 hco_sum2; omega
          by_cases hodd : m0 % 2 = 1 ∧ m1 % 2 = 1 ∧ m2 % 2 = 1
          · have hne : m0 + m1 + m2 ≠ 2 * co.length + 1 := fun heq => by
              rw [hm0_def, hm1_def, hm2_def] at hodd heq
              exact hpar2 ⟨hY2', hodd.1, hodd.2.1, hodd.2.2, heq⟩
            clear * - hodd htot_ge hne; omega
          · clear * - hodd htot_ge; omega
        · left; refine ⟨by clear * - hY2 hY2'; omega, ?_⟩
          by_cases h4 : 4 ≤ Y ∨ 4 ≤ M
          · have := hco_ne_gap hnil (by clear * - hY2 hY2'; omega) h4; clear * - this hmsum; omega
          · have hY3 : Y = 3 := by clear * - hY2 hY2' h4; omega
            have hM3' : M = 3 := by clear * - hM3 h4; omega
            have hg := hYgap hnil
            rw [hY3, hM3'] at hg
            have hne : m0 + m1 + m2 ≠ co.sum + 3 := fun heq => by
              rw [hm0_def, hm1_def, hm2_def] at heq
              exact hpar3 ⟨hY3, hM3', hnil, heq⟩
            clear * - hg hne hmsum hco_sum_le hY3 hM3'; omega
      simpa using s3_pack_co_ge2_bal co (rm0 := m0) (rm1 := m1) (rm2 := m2) (k12 := 0)
        hcopw hco_bd hY2 hc1 hm0_Y hm1_le hm2_le hgap_bal
  clear hpar2 hpar3
  rcases hpack_bal with ⟨C0, C1, C2, hCms, hS0, hS1, hS2, he1, he2, hM1, hM1s, hM2, hk1, hk2⟩
  have hCpos := hCpos_of C0 C1 C2 hCms
  have hCcard : C0.card + C1.card + C2.card = co.length := by
    have := congrArg Multiset.card hCms; simpa using this
  have hCsum : C0.sum + C1.sum + C2.sum = co.sum := by
    have := congrArg Multiset.sum hCms; simpa using this
  have hC0k : C0.card ≤ C0.sum := by simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) hCpos.1
  have hC1k : C1.card ≤ C1.sum := by simpa using Multiset.card_nsmul_le_sum (s := C1) (a := 1) hCpos.2.1
  have hC2k : C2.card ≤ C2.sum := by simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) hCpos.2.2
  have hsplit_both : ∃ (Lb1 Lb3 Lc1 Lc3 : List ℕ),
      Lb1.length = l1_b - 1 ∧ Lb3.length = l3_b - 1 ∧
      Lc1.length = l1_b - 1 ∧ Lc3.length = l3_b - 1 ∧
      (Lb1 : Multiset ℕ) + (Lb3 : Multiset ℕ) = (eb_int : Multiset ℕ) ∧
      (Lc1 : Multiset ℕ) + (Lc3 : Multiset ℕ) = (ec_int : Multiset ℕ) ∧
      Lb1.sum + C2.card ≤ eb0 + eb_int.sum ∧
      Lb3.sum + C1.card ≤ eb0 + eb_int.sum ∧
      Lc1.sum ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
      Lc3.sum ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
      Lb1.sum + Lc1.sum ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
      Lb3.sum + Lc3.sum ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
    rcases list_alt_split eb_int hbpw hbdom with ⟨Lb1, Lb3, hLb1l, hLb3l, hLbms, hb13, hb31⟩
    rcases list_alt_split_opp ec_int hcpw hcdom with ⟨Lc1, Lc3, hLc1l, hLc3l, hLcms, hc1_le, hc3_le⟩
    have hLbsum : Lb1.sum + Lb3.sum = eb_int.sum := by
      have := congrArg Multiset.sum hLbms; simpa using this
    have hLcsum : Lc1.sum + Lc3.sum = ec_int.sum := by
      have := congrArg Multiset.sum hLcms; simpa using this
    refine ⟨Lb1, Lb3, Lc1, Lc3,
      by dsimp only [l1_b]; clear * - hLb1l hblen hM3; omega,
      by dsimp only [l1_b, l3_b]; clear * - hLb3l hblen hM3; omega,
      by dsimp only [l1_b]; clear * - hLc1l hclen hM3; omega,
      by dsimp only [l1_b, l3_b]; clear * - hLc3l hclen hM3; omega,
      hLbms, hLcms,
      by clear * - hb13 hb31 hLbsum hsum_b hCcard hk2 hc1; omega,
      by clear * - hb13 hb31 hLbsum hsum_b hCcard hk1 hc1; omega,
      by clear * - hc1_le hLcsum hsum_c_m hS0 hS1 hS2 hCsum he2 hc1; omega,
      by rw [hclen] at hc3_le
         split_ifs at hc3_le <;> (clear * - hc3_le hLcsum hsum_c_m hS0 hS1 hS2 hCsum he1 hc1; omega),
      by clear * - hb13 hb31 hc1_le hLbsum hLcsum hsum_b hsum_c_m hS0 hS1 hS2 hC0k hC1k hC2k hCcard hCsum hM2; omega,
      ?_⟩
    rw [hclen] at hc3_le
    split_ifs at hc3_le with hcond
    · clear * - hb13 hb31 hc3_le hLbsum hLcsum hsum_b hsum_c_m hS0 hS1 hS2 hC0k hC1k hC2k hCcard hCsum hM1; omega
    · have hMeven : M % 2 = 0 ∧ 4 ≤ M := by clear * - hcond hM3; omega
      have ht_ge2 : M + 2 ≤ t := ht_ge2_even hMeven.1
      have hst : m1 + 1 ≤ m0 + m2 := by
        rw [hm0_def, hm1_def, hm2_def]; dsimp only [l1_b, l3_b]
        clear * - ht_ge2 hMeven hpq hRegIIb; omega
      have hM1s' := hM1s (by clear * - hsum_c_m hcond hc1 hM3; omega) hst
      clear * - hb13 hb31 hc3_le hLbsum hLcsum hsum_b hsum_c_m hS0 hS1 hS2 hC0k hC1k hC2k hCcard hCsum hM1s'
      omega
  rcases hsplit_both with ⟨Lb1, Lb3, Lc1, Lc3, hLb1l, hLb3l, hLc1l, hLc3l, hLbms, hLcms,
    hPb1, hPb3, hPc1, hPc3, hPbc1, hPbc3⟩
  have hLbsum : Lb1.sum + Lb3.sum = eb_int.sum := by
    have := congrArg Multiset.sum hLbms; simpa using this
  have hLcsum : Lc1.sum + Lc3.sum = ec_int.sum := by
    have := congrArg Multiset.sum hLcms; simpa using this
  have hres := s3_thetaWB_s0_from_split (l₁ := l1_b) (l₂ := 1) (l₃ := l3_b) (M := M)
    (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := ec0) (c1 := c1)
    (Lb2 := []) (Lc2 := [])
    hl1_b le_rfl hl3_b hM_b (by rw [hl13_eq]; clear * - ht_gt_M; omega)
    (by rw [hl11_eq]; exact hRegIIb.1) (by rw [hl31_eq]; exact hRegIIb.2.1)
    hLb1l rfl hLb3l hLc1l rfl hLc3l
    hCpos.1 hCpos.2.1 hCpos.2.2
    (by rw [hl13_eq, ← hm0_def]; exact hS0)
    (by rw [hl11_eq, ← hm1_def]; exact hS1)
    (by rw [hl31_eq, ← hm2_def]; exact hS2)
    (by simp only [List.sum_nil, add_zero]; clear * - hLbsum hsum_b hCcard; omega)
    (by simp only [List.sum_nil, add_zero]; rw [hl13_eq, hl11_eq, hl31_eq, ← hm0_def, ← hm1_def, ← hm2_def]
        clear * - hLcsum hsum_c_m hS0 hS1 hS2 hCsum; omega)
    (by clear * - hPb1 hLbsum; omega)
    (by simp; clear * - hLbsum hsum_b hCcard; omega)
    (by clear * - hPb3 hLbsum; omega)
    (by rw [hl13_eq, hl11_eq, ← hm0_def, ← hm1_def]; exact hPc1) (by simp)
    (by rw [hl31_eq, hl13_eq, ← hm2_def, ← hm0_def]; exact hPc3)
    (by rw [hl13_eq, hl11_eq, ← hm0_def, ← hm1_def]; exact hPbc1) (by simp)
    (by rw [hl31_eq, hl13_eq, ← hm2_def, ← hm0_def]; exact hPbc3) hd
  have hmb : (Lb1.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
    have := congrArg (Multiset.map (· + 2)) hLbms; simpa [Multiset.map_add] using this
  have hmc : (Lc1.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
      (Lc3.map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
    have := congrArg (Multiset.map (· + 2)) hLcms; simpa [Multiset.map_add] using this
  rw [hCms, hmb, hmc,
    hrep_eq l1_b 1 l3_b C0 C1 C2 hl1_b le_rfl hl3_b hM_b
      (by rw [hl13_eq]; clear * - ht_gt_M; omega) (by rw [hl11_eq]; exact hRegIIb.1)
      (by rw [hl31_eq]; exact hRegIIb.2.1) hCms
      (by rw [hl13_eq, ← hm0_def]; exact hS0)
      (by rw [hl11_eq, ← hm1_def]; exact hS1)
      (by rw [hl31_eq, ← hm2_def]; exact hS2)] at hres
  exact hres

private lemma s3_thetaWB_s0_regIIa
    {d M p q t eb0 ec0 c1 Y : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q)
    (hY2 : 2 ≤ Y) (hYle : ∀ y ∈ co, y ≤ Y) (hYmem : co = [] ∨ Y ∈ co)
    (hYgap : co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum)
    (hRegI : ¬ (M + 2 ≤ max 1 (M - q / 2) + max 1 (M - t / 2) + max 1 (M - p / 2)))
    (ht_gt_M : M + 1 ≤ t)
    (hRegIIb : ¬ ((M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
      q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpq_gt_M : M + 1 ≤ p + q := by
    by_contra h
    exact hnot3A ⟨by clear * - h; omega, by clear * - h ht_gt_M; omega⟩
  have _u : True := by
    let _ := hRegI; let _ := hnot3A; let _ := hbdom; let _ := hcdom; trivial
  clear _u hRegI hnot3A hbdom hcdom
  have hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y := fun y hy => ⟨hco_ge2 y hy, hYle y hy⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  have hco_ne_gap := s3_s0_co_ne_gap hM3 hco_sum_le hYgap
  have hrep_eq := fun (l₁ l₂ l₃ : ℕ) (C0 C1 C2 : Multiset ℕ) => s3_s0_rep_eq (M := M) (p := p) (q := q) (t := t) (c1 := c1) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  have hCpos_of := fun (C0 C1 C2 : Multiset ℕ) => s3_s0_Cpos_of (C0 := C0) (C1 := C1) (C2 := C2) hco_ge2
  -- BRANCH 3: Regime IIa (`l3 = M + 1 - p`, `m1 = 0`, `l1 = min(p, (p + 1 + t - q)/2)`, `l2 = p + 1 - l1`)
  have hRegIIb_or : p < (M + 1) / 2 ∨ q < (M + 1) - (M + 1) / 2 ∨
      (t - M) + (p - (M + 1) / 2) < q - ((M + 1) - (M + 1) / 2) := by
    by_contra h; rw [not_or, not_or, not_lt, not_lt, not_lt] at h
    exact hRegIIb ⟨h.1, h.2.1, h.2.2⟩
  clear hRegIIb
  have hp_lt_M : p + 1 ≤ M := by
    rcases hRegIIb_or with h | h | h <;> (clear * - h hM3 hp2 hpq hq3 hqt ht_gt_M; omega)
  obtain ⟨l3, hl3_def⟩ : ∃ x, x = M + 1 - p := ⟨_, rfl⟩
  obtain ⟨l1, hl1_def⟩ : ∃ x, x = min p ((p + 1 + t - q) / 2) := ⟨_, rfl⟩
  obtain ⟨l2, hl2_def⟩ : ∃ x, x = p + 1 - l1 := ⟨_, rfl⟩
  have hl_ok : 1 ≤ l1 ∧ 1 ≤ l2 ∧ 2 ≤ l3 ∧ l1 + l2 + l3 = M + 2 ∧
      l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 = p ∧ l2 + l3 - 1 ≤ q := by
    rw [hl2_def, hl1_def, hl3_def]; clear * - hp_lt_M hpq_gt_M hp2 hpq hqt ht_gt_M hd_ge; omega
  obtain ⟨m0, hm0_def⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm02_sum : m0 + m2 = (t + p + q) - (2 * M + 1) := by
    rw [hm0_def, hm2_def]; clear * - hl_ok hd_ge; omega
  have hsum_c_m : ec0 + ec_int.sum + c1 + co.sum = m0 + m2 := by rw [hm02_sum]; exact hsum_c
  have hm2_le_m0 : m2 ≤ m0 := by
    rw [hm0_def, hm2_def]
    have h2l1 : 2 * l1 ≤ p + 1 + t - q := by rw [hl1_def]; clear * -; omega
    clear * - hl_ok h2l1; omega
  let s1 := l1 - 1; let s2 := l2 - 1; let s3 := l3 - 1
  -- Subcase 3a: `l2 = 1` (`2 * p ≤ M`, `s2 = 0`, `s1 < s3`, `P3` unconstrained!)
  by_cases hl2_1 : l2 = 1
  · have h2p_M : 2 * p ≤ M := by
      have hpqt : p + q ≤ t + 1 := by
        rw [hl2_def, hl1_def] at hl2_1; clear * - hl2_1 hp2 hpq hqt; omega
      rcases hRegIIb_or with h | h | h <;> (clear * - h hpqt hM3 hp2 hpq hqt ht_gt_M; omega)
    clear hRegIIb_or
    have hs1_le_s3 : s1 ≤ s3 := by
      dsimp only [s1, s3]; clear * - hl_ok hl2_1 h2p_M; omega
    -- Pack `co` into `(m0, m2)` via `s3_pack_co_2bin` with `rm1 = 0, k1 = 0`!
    have hpack02 : ∃ C0 C2 : Multiset ℕ,
        C0 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C2.sum ≤ m2 ∧
        (m2 - C2.sum) ≤ (m0 - C0.sum) + c1 ∧
        (m2 - C2.sum) + C2.card ≤ (m0 - C0.sum) + C0.card ∧
        C2.card ≤ C0.card + 1 := by
      by_cases hnil : co = []
      · subst hnil; exact ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, by simp; omega, by simp; omega, by simp⟩
      · have hgap2 : (3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + 0 + m2 + 2) ∨
            (Y = 2 ∧ co.length ≤ m0 / 2 + m2 / 2) := by
          by_cases hY2' : Y = 2
          · have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; omega
            have hco_sum2 : co.sum = 2 * co.length := by
              have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
                induction L with
                | nil => simp
                | cons u us ihu => have := hL u (by simp); have := ihu (fun z hz => hL z (by simp [hz])); simp; omega
              exact haux co hco_all2
            right; exact ⟨hY2', by clear * - hsum_c_m hc1 hco_sum2; omega⟩
          · left; refine ⟨by omega, ?_⟩
            -- Note `2 * p ≤ M` and `p ≥ 2` ⇒ `M ≥ 4`!
            have := hco_ne_gap hnil (by omega) (Or.inr (by omega)); clear * - this hm02_sum; omega
        rcases s3_pack_co_2bin co (rm0 := m0) (rm1 := 0) (rm2 := m2) (k0 := 0) (k1 := 0) (k2 := 0)
            hcopw hco_bd hY2 hc1 (Nat.zero_le _) (by omega) (by omega) le_rfl le_rfl
            (by omega) (by omega) hgap2 with
          ⟨C0, C2, hms, hs0, hs2, hr2, _, hM2, _, _, hk2, _⟩
        exact ⟨C0, C2, hms, hs0, hs2, by simpa using hr2, by simpa using hM2, by simpa using hk2⟩
    rcases hpack02 with ⟨C0, C2, hCms, hS0, hS2, he2, hM2, hk2⟩
    have hCms3 : C0 + 0 + C2 = (co : Multiset ℕ) := by simpa using hCms
    have hCpos := hCpos_of C0 0 C2 hCms3
    have hCcard : C0.card + C2.card = co.length := by
      have := congrArg Multiset.card hCms; simpa using this
    have hCsum : C0.sum + C2.sum = co.sum := by
      have := congrArg Multiset.sum hCms; simpa using this
    have hC0k : C0.card ≤ C0.sum := by simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) hCpos.1
    have hC2k : C2.card ≤ C2.sum := by simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) hCpos.2.2
    let Lb3 := eb_int.take s3; let Lb1 := eb_int.drop s3
    let Lc3 := ec_int.take s3; let Lc1 := ec_int.drop s3
    have hb_eq : eb_int = Lb3 ++ Lb1 := (List.take_append_drop s3 eb_int).symm
    have hc_eq : ec_int = Lc3 ++ Lc1 := (List.take_append_drop s3 ec_int).symm
    have hLb3l : Lb3.length = s3 := by dsimp only [Lb3, s3]; rw [List.length_take, hblen]; clear * - hl_ok; omega
    have hLb1l : Lb1.length = s1 := by dsimp only [Lb1, s1, s3]; rw [List.length_drop, hblen]; clear * - hl_ok hl2_1; omega
    have hLc3l : Lc3.length = s3 := by dsimp only [Lc3, s3]; rw [List.length_take, hclen]; clear * - hl_ok; omega
    have hLc1l : Lc1.length = s1 := by dsimp only [Lc1, s1, s3]; rw [List.length_drop, hclen]; clear * - hl_ok hl2_1; omega
    have hLb1_le : Lb1.sum ≤ Lb3.sum := list_desc_tail_le_head
      (fun x hx y hy => by rw [hb_eq] at hbpw; exact (List.pairwise_append.mp hbpw).2.2 x hx y hy) (by omega)
    have hLc1_le : Lc1.sum ≤ Lc3.sum := list_desc_tail_le_head
      (fun x hx y hy => by rw [hc_eq] at hcpw; exact (List.pairwise_append.mp hcpw).2.2 x hx y hy) (by omega)
    have hLbsum : Lb3.sum + Lb1.sum = eb_int.sum := by
      have := congrArg List.sum hb_eq; simpa using this.symm
    have hLcsum : Lc3.sum + Lc1.sum = ec_int.sum := by
      have := congrArg List.sum hc_eq; simpa using this.symm
    have hp0_1 : p - (l1 + 1 - 1) = 0 := by clear * - hl_ok hl2_1; omega
    have hm2_1 : q - (1 + l3 - 1) = m2 := by rw [hm2_def, hl2_1]
    have hres := s3_thetaWB_s0_from_split (l₁ := l1) (l₂ := 1) (l₃ := l3) (M := M)
      (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := ec0) (c1 := c1)
      (Lb2 := []) (Lc2 := [])
      hl_ok.1 le_rfl (by omega) (by omega) hl_ok.2.2.2.2.1
      (by clear * - hl_ok hl2_1; omega) (by clear * - hl_ok hl2_1; omega)
      hLb1l rfl hLb3l hLc1l rfl hLc3l hCpos.1 hCpos.2.1 hCpos.2.2
      (hm0_def ▸ hS0) (by simp) (by rw [hm2_1]; exact hS2)
      (by simp; clear * - hLbsum hsum_b hCcard; omega)
      (by simp only [List.sum_nil, Multiset.sum_zero, Nat.sub_zero, add_zero, hp0_1]
          rw [hm2_1, ← hm0_def]; clear * - hLcsum hsum_c_m hS0 hS2 hCsum; omega)
      (by simp; clear * - hLb1_le hLbsum hsum_b hCcard hk2 hc1; omega)
      (by simp; clear * - hLbsum hsum_b hCcard; omega)
      (by simp)
      (by simp only [Multiset.sum_zero, Nat.sub_zero, hp0_1, add_zero]
          rw [← hm0_def]; clear * - hLc1_le hLcsum hsum_c_m hS0 hS2 hCsum he2 hc1; omega)
      (by simp)
      (by rw [hm2_1, ← hm0_def]; clear * - hLcsum hsum_c_m hS0 hS2 hCsum; omega)
      (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, hp0_1, add_zero]
          rw [← hm0_def]; clear * - hLb1_le hLc1_le hLbsum hLcsum hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum hM2; omega)
      (by simp)
      (by rw [hm2_1, ← hm0_def]
          clear * - hLbsum hLcsum hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum; omega) hd
    have hmb : (Lb1.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
        (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
      conv_rhs => rw [hb_eq, List.map_append, ← Multiset.coe_add]
      simp only [List.map_nil, Multiset.coe_nil, add_zero]; abel
    have hmc : (Lc1.map (· + 2) : Multiset ℕ) + (([] : List ℕ).map (· + 2) : Multiset ℕ) +
        (Lc3.map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
      conv_rhs => rw [hc_eq, List.map_append, ← Multiset.coe_add]
      simp only [List.map_nil, Multiset.coe_nil, add_zero]; abel
    rw [hCms3, hmb, hmc,
      hrep_eq l1 1 l3 C0 0 C2 hl_ok.1 le_rfl (by omega) (by omega)
        hl_ok.2.2.2.2.1 (by clear * - hl_ok hl2_1; omega) (by clear * - hl_ok hl2_1; omega) hCms3
        (hm0_def ▸ hS0) (by simp) (by rw [hm2_1]; exact hS2)] at hres
    exact hres
  · -- Subcase 3b: `l2 ≥ 2` (`m2 ≤ m0 ≤ m2 + 1`, `P3` unconstrained, closed-form `A1/A2/B` + `s3_pack_co_02_pairs`!)
    have hl1_eq : l1 = (p + 1 + t - q) / 2 ∧ l1 < p := by
      rw [hl2_def, hl1_def] at hl2_1; rw [hl1_def]; clear * - hl2_1 hp2 hpq hqt; omega
    have hm0_le_m2 : m0 ≤ m2 + 1 := by
      rw [hm0_def, hm2_def, hl2_def, hl3_def]; clear * - hl1_eq hp_lt_M hp2 hpq hqt; omega
    have hdiff_s3 : (if s2 ≤ s1 then s1 - s2 else s2 - s1) ≤ s3 ∧
        (m0 = m2 → s2 ≤ s1 ∧ s1 - s2 + 1 ≤ s3) := by
      have h2l1_le : 2 * l1 ≤ M := by
        rcases hRegIIb_or with h | h | h <;> (clear * - h hl1_eq hM3 hp2 hpq hqt ht_gt_M; omega)
      have hl_ok' := hl_ok; rw [hl2_def, hl3_def] at hl_ok'
      dsimp only [s1, s2, s3]
      split_ifs with hle
      · rw [hl2_def] at hle; rw [hm0_def, hm2_def, hl2_def, hl3_def]
        clear * - hle hl1_eq h2l1_le hl_ok' hp_lt_M hp2 hpq hqt; omega
      · rw [hl2_def] at hle; rw [hm0_def, hm2_def, hl2_def, hl3_def]
        clear * - hle hl1_eq h2l1_le hl_ok' hp_lt_M hp2 hpq hqt; omega
    clear hRegIIb_or
    have hpack_p : ∃ C0 C2 : Multiset ℕ,
        C0 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C2.sum ≤ m2 ∧
        C0.card ≤ C2.card + 1 ∧ C2.card ≤ C0.card + 1 ∧
        (m0 - C0.sum) ≤ (m2 - C2.sum) + max 1 (Y - 1) ∧
        (m0 - C0.sum) + C0.card ≤ (m2 - C2.sum) + C2.card + max 1 (Y - 2) ∧
        (((m2 - C2.sum) ≤ (m0 - C0.sum) + max 1 (Y - 1) ∧
          (m2 - C2.sum) + C2.card ≤ (m0 - C0.sum) + C0.card + max 1 (Y - 2)) ∨
          (m0 = m2 ∧ (∀ z ∈ co, z = Y) ∧
            (m2 - C2.sum) ≤ (m0 - C0.sum) + Y ∧
            (m2 - C2.sum) + C2.card ≤ (m0 - C0.sum) + C0.card + (Y - 1))) := by
      by_cases hnil : co = []
      · subst hnil
        exact ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
          by simp; omega, by simp; omega, Or.inl ⟨by simp; omega, by simp; omega⟩⟩
      · have hgap2 : (Y = 3 ∧ co.sum + 3 ≤ m0 + m2) ∨
            (4 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + m2 + 2) ∨
            (Y = 2 ∧ co.length ≤ m0 / 2 + m2 / 2) := by
          by_cases hY2' : Y = 2
          · have hco_all2 : ∀ y ∈ co, y = 2 := fun y hy => by have := hco_bd y hy; omega
            have hco_sum2 : co.sum = 2 * co.length := by
              have haux : ∀ (L : List ℕ), (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L hL => by
                induction L with
                | nil => simp
                | cons u us ihu => have := hL u (by simp); have := ihu (fun z hz => hL z (by simp [hz])); simp; omega
              exact haux co hco_all2
            right; right; exact ⟨hY2', by clear * - hsum_c hm02_sum hc1 hco_sum2 hm2_le_m0 hm0_le_m2; omega⟩
          · by_cases hY3' : Y = 3
            · left; refine ⟨hY3', ?_⟩
              have hg := hYgap hnil; rw [hY3'] at hg; clear * - hg hM3 hm02_sum hco_sum_le; omega
            · right; left; refine ⟨by omega, ?_⟩
              have := hco_ne_gap hnil (by omega) (Or.inl (by omega)); omega
        exact s3_pack_co_02_pairs co hcopw hco_bd hY2 (by omega) (by omega) hgap2
    rcases hpack_p with ⟨C0, C2, hCms, hS0, hS2, hk02, hk20, he02, hM02, hside⟩
    have hCms3 : C0 + 0 + C2 = (co : Multiset ℕ) := by simpa using hCms
    have hCpos := hCpos_of C0 0 C2 hCms3
    have hCcard : C0.card + C2.card = co.length := by
      have := congrArg Multiset.card hCms; simpa using this
    have hCsum : C0.sum + C2.sum = co.sum := by
      have := congrArg Multiset.sum hCms; simpa using this
    have hC0k : C0.card ≤ C0.sum := by simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) hCpos.1
    have hC2k : C2.card ≤ C2.sum := by simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) hCpos.2.2
    -- Closed-form `A1/A2/B` split helper for any descending list `L` of length `M - 1`:
    have hsplit_AB : ∀ (L : List ℕ) (c_lb : ℕ), L.length = M - 1 → List.Pairwise (· ≥ ·) L →
        (∀ z ∈ L, c_lb ≤ z) →
        ∃ L1 L2 L3 : List ℕ,
          L1.length = s1 ∧ L2.length = s2 ∧ L3.length = s3 ∧
          (L1 : Multiset ℕ) + (L2 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
          2 * L1.sum ≤ L.sum ∧ 2 * L2.sum ≤ L.sum ∧
          (m0 = m2 → 2 * L1.sum + c_lb ≤ L.sum) := fun L c_lb hLlen hLpw hLlb => by
      let L3 := L.take s3
      let rem := L.drop s3
      have hL3r : L = L3 ++ rem := (List.take_append_drop s3 L).symm
      have hL3l : L3.length = s3 := by dsimp only [L3, s3]; rw [List.length_take, hLlen]; clear * - hl_ok; omega
      have hreml : rem.length = s1 + s2 := by dsimp only [rem, s1, s2, s3]; rw [List.length_drop, hLlen]; clear * - hl_ok; omega
      have hge_L3_rem : ∀ x ∈ L3, ∀ y ∈ rem, y ≤ x := fun x hx y hy => by
        rw [hL3r] at hLpw; exact (List.pairwise_append.mp hLpw).2.2 x hx y hy
      have hpw_rem : List.Pairwise (· ≥ ·) rem := by
        rw [hL3r] at hLpw; exact (List.pairwise_append.mp hLpw).2.1
      have hL3_ge_rem0 : ∀ x ∈ rem, x ≤ L3.sum := fun x hx => by
        have hne3 : L3 ≠ [] := by intro h; rw [h] at hL3l; simp [s3] at hL3l; omega
        rcases List.exists_cons_of_ne_nil hne3 with ⟨z0, zs, h3eq⟩
        have hz0 : x ≤ z0 := hge_L3_rem z0 (by rw [h3eq]; simp) x hx
        rw [h3eq]; simp; omega
      by_cases hs12 : s2 ≤ s1
      · let A := rem.take (2 * s2)
        let B := rem.drop (2 * s2)
        have hAB : rem = A ++ B := (List.take_append_drop (2 * s2) rem).symm
        have hAl : A.length = 2 * s2 := by dsimp only [A]; rw [List.length_take, hreml]; omega
        have hBl : B.length = s1 - s2 := by dsimp only [B]; rw [List.length_drop, hreml]; omega
        have hpwA : List.Pairwise (· ≥ ·) A := by rw [hAB] at hpw_rem; exact (List.pairwise_append.mp hpw_rem).1
        -- Bound `X = A.headD 0` by `L3.sum`!
        let XA := A.headD 0
        have hAdom : ∀ x ∈ A, x ≤ XA := fun x hx => by
          cases hAe : A with
          | nil => rw [hAe] at hx; simp at hx
          | cons u us =>
            rw [hAe] at hx hpwA; dsimp only [XA]; rw [hAe]; simp
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpwA).1 x hx'
        have hXA_le : XA ≤ L3.sum := by
          cases hAe : A with
          | nil => dsimp only [XA]; rw [hAe]; simp
          | cons u us =>
            dsimp only [XA]; rw [hAe]; simp
            exact hL3_ge_rem0 u (by rw [hAB, hAe]; simp)
        rcases list_alt_split A hpwA hAdom with ⟨A1, A2, hA1l, hA2l, hAms, h12, h21⟩
        have hAsum : A1.sum + A2.sum = A.sum := by have := congrArg Multiset.sum hAms; simpa using this
        have hLsum : L3.sum + A.sum + B.sum = L.sum := by
          have h1 := congrArg List.sum hL3r; have h2 := congrArg List.sum hAB; simp at h1 h2; omega
        have hB_le_L3 : B.sum ≤ L3.sum := list_desc_tail_le_head
          (fun x hx y hy => hge_L3_rem x hx y (by rw [hAB]; exact List.mem_append_right _ hy))
          (by have := hdiff_s3.1; simp only [hs12, ↓reduceIte] at this; omega)
        refine ⟨A1 ++ B, A2, L3, by simp; omega, by omega, hL3l, ?_,
          by simp; omega, by omega, fun hm02 => ?_⟩
        · have hmsL : (L : Multiset ℕ) = (L3 : Multiset ℕ) + (A : Multiset ℕ) + (B : Multiset ℕ) := by
            conv_lhs => rw [hL3r, hAB, ← Multiset.coe_add, ← Multiset.coe_add, ← add_assoc]
          rw [hmsL, ← hAms, ← Multiset.coe_add]; abel
        · have hB_add : B.sum + c_lb ≤ L3.sum := list_desc_tail_add_le_head
            (fun x hx y hy => hge_L3_rem x hx y (by rw [hAB]; exact List.mem_append_right _ hy))
            (fun x hx => hLlb x (by rw [hL3r]; exact List.mem_append_left _ hx))
            (by have := (hdiff_s3.2 hm02).2; omega)
          simp; omega
      · let A := rem.take (2 * s1)
        let B := rem.drop (2 * s1)
        have hAB : rem = A ++ B := (List.take_append_drop (2 * s1) rem).symm
        have hAl : A.length = 2 * s1 := by dsimp only [A]; rw [List.length_take, hreml]; omega
        have hBl : B.length = s2 - s1 := by dsimp only [B]; rw [List.length_drop, hreml]; omega
        have hpwA : List.Pairwise (· ≥ ·) A := by rw [hAB] at hpw_rem; exact (List.pairwise_append.mp hpw_rem).1
        let XA := A.headD 0
        have hAdom : ∀ x ∈ A, x ≤ XA := fun x hx => by
          cases hAe : A with
          | nil => rw [hAe] at hx; simp at hx
          | cons u us =>
            rw [hAe] at hx hpwA; dsimp only [XA]; rw [hAe]; simp
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpwA).1 x hx'
        have hXA_le : XA ≤ L3.sum := by
          cases hAe : A with
          | nil => dsimp only [XA]; rw [hAe]; simp
          | cons u us =>
            dsimp only [XA]; rw [hAe]; simp
            exact hL3_ge_rem0 u (by rw [hAB, hAe]; simp)
        rcases list_alt_split A hpwA hAdom with ⟨A1, A2, hA1l, hA2l, hAms, h12, h21⟩
        have hAsum : A1.sum + A2.sum = A.sum := by have := congrArg Multiset.sum hAms; simpa using this
        have hLsum : L3.sum + A.sum + B.sum = L.sum := by
          have h1 := congrArg List.sum hL3r; have h2 := congrArg List.sum hAB; simp at h1 h2; omega
        have hB_le_L3 : B.sum ≤ L3.sum := list_desc_tail_le_head
          (fun x hx y hy => hge_L3_rem x hx y (by rw [hAB]; exact List.mem_append_right _ hy))
          (by have := hdiff_s3.1; simp only [hs12, ↓reduceIte] at this; omega)
        refine ⟨A2, A1 ++ B, L3, by omega, by simp; omega, hL3l, ?_,
          by omega, by simp; omega, fun hm02 => (hs12 (hdiff_s3.2 hm02).1).elim⟩
        have hmsL : (L : Multiset ℕ) = (L3 : Multiset ℕ) + (A : Multiset ℕ) + (B : Multiset ℕ) := by
          conv_lhs => rw [hL3r, hAB, ← Multiset.coe_add, ← Multiset.coe_add, ← add_assoc]
        rw [hmsL, ← hAms, ← Multiset.coe_add]; abel
    rcases hsplit_AB eb_int 0 hblen hbpw (fun _ _ => Nat.zero_le _) with
      ⟨Lb1, Lb2, Lb3, hb1l, hb2l, hb3l, hbms, h2Lb1, h2Lb2, _⟩
    have hc_lb : ∀ z ∈ ec_int, (if co = [] then 0 else Y - 2) ≤ z := fun z hz => by
      split_ifs with hnil
      · exact Nat.zero_le _
      · have hYm : Y ∈ co := by rcases hYmem with h | h; exact (hnil h).elim; exact h
        have := hco_le_cint Y hYm z hz; omega
    rcases hsplit_AB ec_int (if co = [] then 0 else Y - 2) hclen hcpw hc_lb with
      ⟨Lc1, Lc2, Lc3, hc1l, hc2l, hc3l, hcms, h2Lc1, h2Lc2, h2Lc1_eq⟩
    have hLbsum : Lb1.sum + Lb2.sum + Lb3.sum = eb_int.sum := by
      have := congrArg Multiset.sum hbms; simp at this; omega
    have hLcsum : Lc1.sum + Lc2.sum + Lc3.sum = ec_int.sum := by
      have := congrArg Multiset.sum hcms; simp at this; omega
    have hY_ec0 : co ≠ [] → Y ≤ ec0 + 3 := fun hne =>
      hco_le_c0 Y (by rcases hYmem with h | h; exact (hne h).elim; exact h)
    have hp0 : p - (l1 + l2 - 1) = 0 := by clear * - hl_ok; omega
    have hPc1 : Lc1.sum ≤ m0 - C0.sum := by
      rcases hside with ⟨he20, _⟩ | ⟨hm02, _, he20, _⟩
      · by_cases hnil : co = []
        · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
          clear * - h2Lc1 hsum_c_m hm2_le_m0 hm0_le_m2 hc1; simp at hsum_c_m ⊢; omega
        · have := hY_ec0 hnil
          clear * - h2Lc1 hsum_c_m hS0 hS2 hCsum he20 hc1 hY2 this; omega
      · by_cases hnil : co = []
        · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
          clear * - h2Lc1 hsum_c_m hm02 hc1; simp at hsum_c_m ⊢; omega
        · have h1 := h2Lc1_eq hm02; simp only [hnil, ↓reduceIte] at h1
          have := hY_ec0 hnil
          clear * - h1 hsum_c_m hS0 hS2 hCsum he20 hc1 hY2 this; omega
    have hPbc1 : Lb1.sum + Lc1.sum ≤ m0 - (C0.sum - C0.card) := by
      rcases hside with ⟨_, hM20⟩ | ⟨hm02, _, _, hM20⟩
      · by_cases hnil : co = []
        · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
          clear * - h2Lb1 h2Lc1 hsum_b hsum_c_m hm2_le_m0 hm0_le_m2 hc1; simp at hsum_b hsum_c_m ⊢; omega
        · have := hY_ec0 hnil
          clear * - h2Lb1 h2Lc1 hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum hM20 hY2 this; omega
      · by_cases hnil : co = []
        · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
          clear * - h2Lb1 h2Lc1 hsum_b hsum_c_m hm02 hc1; simp at hsum_b hsum_c_m ⊢; omega
        · have h1 := h2Lc1_eq hm02; simp only [hnil, ↓reduceIte] at h1
          have := hY_ec0 hnil
          clear * - h2Lb1 h1 hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum hM20 hY2 this; omega
    have hres := s3_thetaWB_s0_from_split (l₁ := l1) (l₂ := l2) (l₃ := l3) (M := M)
      (p := p) (q := q) (t := t) (eb0 := eb0) (ec0 := ec0) (c1 := c1)
      hl_ok.1 hl_ok.2.1 (by omega) (by omega) hl_ok.2.2.2.2.1 (by omega) hl_ok.2.2.2.2.2.2
      hb1l hb2l hb3l hc1l hc2l hc3l hCpos.1 hCpos.2.1 hCpos.2.2
      (hm0_def ▸ hS0) (by simp) (hm2_def ▸ hS2)
      (by simp; clear * - hLbsum hsum_b hCcard; omega)
      (by simp only [Multiset.sum_zero, Nat.sub_zero, hp0, add_zero]
          rw [← hm0_def, ← hm2_def]; clear * - hLcsum hsum_c_m hS0 hS2 hCsum; omega)
      (by clear * - h2Lb1 hLbsum hsum_b hCcard hk20 hc1; omega)
      (by clear * - h2Lb2 hLbsum hsum_b hCcard hk02 hc1; omega)
      (by simp)
      (by simp only [Multiset.sum_zero, Nat.sub_zero, hp0, add_zero]; rw [← hm0_def]; exact hPc1)
      (by simp only [Multiset.sum_zero, Nat.sub_zero, hp0, zero_add]
          rw [← hm2_def]
          by_cases hnil : co = []
          · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
            clear * - h2Lc2 hsum_c_m hm2_le_m0 hm0_le_m2 hc1; simp at hsum_c_m ⊢; omega
          · have := hY_ec0 hnil
            clear * - h2Lc2 hsum_c_m hS0 hS2 hCsum he02 hc1 hY2 this; omega)
      (by rw [← hm0_def, ← hm2_def]; clear * - hLcsum hsum_c_m hS0 hS2 hCsum; omega)
      (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, hp0, add_zero]; rw [← hm0_def]; exact hPbc1)
      (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero, hp0, zero_add]
          rw [← hm2_def]
          by_cases hnil : co = []
          · subst hnil; simp at hCms; rcases hCms with ⟨rfl, rfl⟩
            clear * - h2Lb2 h2Lc2 hsum_b hsum_c_m hm2_le_m0 hm0_le_m2 hc1; simp at hsum_b hsum_c_m ⊢; omega
          · have := hY_ec0 hnil
            clear * - h2Lb2 h2Lc2 hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum hM02 hY2 this; omega)
      (by rw [← hm0_def, ← hm2_def]
          clear * - hLbsum hLcsum hsum_b hsum_c_m hS0 hS2 hC0k hC2k hCcard hCsum; omega) hd
    have hmb : (Lb1.map (· + 2) : Multiset ℕ) + (Lb2.map (· + 2) : Multiset ℕ) +
        (Lb3.map (· + 2) : Multiset ℕ) = (eb_int.map (· + 2) : Multiset ℕ) := by
      have := congrArg (Multiset.map (· + 2)) hbms; simpa [Multiset.map_add] using this
    have hmc : (Lc1.map (· + 2) : Multiset ℕ) + (Lc2.map (· + 2) : Multiset ℕ) +
        (Lc3.map (· + 2) : Multiset ℕ) = (ec_int.map (· + 2) : Multiset ℕ) := by
      have := congrArg (Multiset.map (· + 2)) hcms; simpa [Multiset.map_add] using this
    rw [hCms3, hmb, hmc,
      hrep_eq l1 l2 l3 C0 0 C2 hl_ok.1 hl_ok.2.1 (by omega) (by omega)
        hl_ok.2.2.2.2.1 (by omega) hl_ok.2.2.2.2.2.2 hCms3 (hm0_def ▸ hS0) (by simp) (hm2_def ▸ hS2)] at hres
    exact hres

private lemma s3_thetaWB_s0 {d M p q t eb0 ec0 c1 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hc1 : 1 ≤ c1) (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    {eb_int ec_int co : List ℕ}
    (hblen : eb_int.length = M - 1) (hclen : ec_int.length = M - 1)
    (hbpw : List.Pairwise (· ≥ ·) eb_int) (hcpw : List.Pairwise (· ≥ ·) ec_int)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hbdom : ∀ x ∈ eb_int, x ≤ eb0 + 1) (hcdom : ∀ y ∈ ec_int, y ≤ ec0 + 1)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y)
    (hco_le_c0 : ∀ y ∈ co, y ≤ ec0 + 3)
    (hco_le_cint : ∀ y ∈ co, ∀ z ∈ ec_int, y ≤ z + 2)
    (hsum_b : eb0 + eb_int.sum = co.length + c1)
    (hsum_c : ec0 + ec_int.sum + c1 + co.sum = (t + p + q) - (2 * M + 1))
    (hd_ge : 2 * M + 1 ≤ t + p + q) (hd : d = t + p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y =
        (3 + eb0) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) +
        Multiset.replicate ((t + p + q) - (2 * M + 1) - co.length - c1) 1 ∧
      fullCycleType z =
        (3 + ec0) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) +
        (co : Multiset ℕ) + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hY_ex : ∃ Y : ℕ, 2 ≤ Y ∧ (∀ y ∈ co, y ≤ Y) ∧
      (co = [] ∨ Y ∈ co) ∧
      (co ≠ [] → M * (Y - 2) ≤ (t + p + q) - (2 * M + 1) - co.sum) := by
    cases co with
    | nil => exact ⟨2, le_rfl, by simp, Or.inl rfl, fun h => (h rfl).elim⟩
    | cons y0 ys =>
      refine ⟨y0, hco_ge2 y0 (by simp), fun y hy => ?_, Or.inr (by simp), fun _ => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hcopw).1 y hy'
      · have h0 : y0 ≤ ec0 + 3 := hco_le_c0 y0 (by simp)
        have hint : (M - 1) * (y0 - 2) ≤ ec_int.sum := by
          have hge : ∀ z ∈ ec_int, y0 - 2 ≤ z := fun z hz => by
            have := hco_le_cint y0 (by simp) z hz; omega
          have haux : ∀ (L : List ℕ), (∀ z ∈ L, y0 - 2 ≤ z) → L.length * (y0 - 2) ≤ L.sum := by
            intro L hL; induction L with
            | nil => simp
            | cons u us ihu =>
              have hu := hL u (by simp); have ht := ihu (fun z hz => hL z (by simp [hz]))
              simp [Nat.add_mul]; omega
          rw [← hclen]; exact haux ec_int hge
        have hMmul : M * (y0 - 2) = (M - 1) * (y0 - 2) + (y0 - 2) := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.add_mul, one_mul]
        clear * - h0 hint hMmul hsum_c hc1 hM3; omega
  rcases hY_ex with ⟨Y, hY2, hYle, hYmem, hYgap⟩
  have hco_sum_le : co.sum ≤ (t + p + q) - (2 * M + 1) := by clear * - hsum_c; omega
  by_cases hRegI : M + 2 ≤ max 1 (M - q / 2) + max 1 (M - t / 2) + max 1 (M - p / 2)
  · exact s3_thetaWB_s0_regI hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
      hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap hRegI
  · have ht_gt_M : M + 1 ≤ t := by clear * - hRegI hM3 hpq hqt; omega
    have hm0_ge_Y : co ≠ [] → Y - 1 ≤ t - M := fun hne => by
      have hg := hYgap hne
      have hY_le_co : Y ≤ co.sum := by
        rcases hYmem with hnil | hmem
        · exact (hne hnil).elim
        · exact List.single_le_sum (fun _ _ => Nat.zero_le _) Y hmem
      have h3t : M * (Y - 2) + Y + (2 * M + 1) ≤ 3 * t := by
        clear * - hg hY_le_co hpq hqt hco_sum_le hd_ge; omega
      by_cases hY2' : Y = 2
      · omega
      · by_cases hY3' : Y = 3
        · have h3t' : M * 1 + 3 + (2 * M + 1) ≤ 3 * t := by simpa [hY3'] using h3t
          rw [mul_one] at h3t'; clear * - h3t' hY3' hM3; omega
        · have hY4 : 4 ≤ Y := by omega
          have hpos : 1 ≤ (M - 2) * (Y - 3) := Nat.mul_pos (by omega) (by omega)
          have hexp : (M - 2 + 2) * (Y - 3 + 1) = (M - 2) * (Y - 3) + (M - 2) + 2 * (Y - 3) + 2 := by ring
          rw [show M - 2 + 2 = M by omega, show Y - 3 + 1 = Y - 2 by omega] at hexp
          clear * - h3t hY4 hpos hexp hM3; omega
    by_cases hRegIIb : (M + 1) / 2 ≤ p ∧ (M + 1) - (M + 1) / 2 ≤ q ∧
        q - ((M + 1) - (M + 1) / 2) ≤ (t - M) + (p - (M + 1) / 2)
    · by_cases hpar2 : Y = 2 ∧ (t - M) % 2 = 1 ∧ (p - (M + 1) / 2) % 2 = 1 ∧
          (q - ((M + 1) - (M + 1) / 2)) % 2 = 1 ∧
          (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = 2 * co.length + 1
      · exact s3_thetaWB_s0_regIIb_par2 hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
          hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
          ht_gt_M hRegIIb hpar2
      · by_cases hpar3 : Y = 3 ∧ M = 3 ∧ co ≠ [] ∧
            (t - M) + (p - (M + 1) / 2) + (q - ((M + 1) - (M + 1) / 2)) = co.sum + 3
        · exact s3_thetaWB_s0_regIIb_par3 hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
            hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
            ht_gt_M hm0_ge_Y hRegIIb hpar3
        · exact s3_thetaWB_s0_regIIb_gen hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
            hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
            hRegI ht_gt_M hm0_ge_Y hRegIIb hpar2 hpar3
    · exact s3_thetaWB_s0_regIIa hM3 hp2 hpq hq3 hqt hc1 hnot3A hblen hclen hbpw hcpw hcopw
        hbdom hcdom hco_ge2 hco_le_c0 hco_le_cint hsum_b hsum_c hd_ge hd hY2 hYle hYmem hYgap
        hRegI ht_gt_M hRegIIb

private lemma list_2bin_pack_ivt :
    ∀ (L : List ℕ) {s1 s3 C1 C3 X : ℕ},
      L.length = s1 + s3 → (∀ x ∈ L, x ≤ X) →
      (L.drop s3).sum ≤ C1 → (L.drop s1).sum ≤ C3 →
      L.sum + X ≤ C1 + C3 + 1 →
      ∃ L1 L3 : List ℕ,
        L1.length = s1 ∧ L3.length = s3 ∧
        (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
        L1.sum ≤ C1 ∧ L3.sum ≤ C3 := by
  intro L
  induction L with
  | nil =>
    intro s1 s3 C1 C3 X hlen _ _ _ _
    have h0 : s1 = 0 ∧ s3 = 0 := by simp at hlen; omega
    rcases h0 with ⟨rfl, rfl⟩
    exact ⟨[], [], rfl, rfl, by simp, Nat.zero_le _, Nat.zero_le _⟩
  | cons a rest ih =>
    intro s1 s3 C1 C3 X hlen hle hmin1 hmin3 hsum
    have haX : a ≤ X := hle a (by simp)
    have hle_r : ∀ x ∈ rest, x ≤ X := fun x hx => hle x (by simp [hx])
    by_cases hs1 : s1 = 0
    · subst hs1
      refine ⟨[], a :: rest, rfl, by simp at hlen ⊢; omega, by simp, Nat.zero_le _, ?_⟩
      simpa using hmin3
    · by_cases hs3 : s3 = 0
      · subst hs3
        refine ⟨a :: rest, [], by simp at hlen ⊢; omega, rfl, by simp, ?_, Nat.zero_le _⟩
        simpa using hmin1
      · by_cases hfit : a + (rest.drop s3).sum ≤ C1
        · have hmin3' : (rest.drop (s1 - 1)).sum ≤ C3 := by
            have hd : (a :: rest).drop s1 = rest.drop (s1 - 1) := by
              cases s1 with | zero => omega | succ k => simp
            rwa [hd] at hmin3
          rcases ih (s1 := s1 - 1) (s3 := s3) (C1 := C1 - a) (C3 := C3) (X := X)
            (by simp at hlen; omega) hle_r (by omega) hmin3'
            (by simp only [List.sum_cons] at hsum; omega) with
            ⟨R1, R3, hl1, hl3, hms, hs1', hs3'⟩
          refine ⟨a :: R1, R3, by simp [hl1]; omega, hl3, ?_, by simp; omega, hs3'⟩
          simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
        · have htake_le : (rest.take (s3 - 1)).sum ≤ (rest.take s3).sum := by
            have htd : rest.take s3 = rest.take (s3 - 1) ++ (rest.drop (s3 - 1)).take 1 := by
              have h1 : s3 = (s3 - 1) + 1 := by omega
              conv_lhs => rw [h1, List.take_add]
            rw [htd, List.sum_append]; omega
          have htd_sum : (rest.take s3).sum + (rest.drop s3).sum = rest.sum := by
            rw [← List.sum_append, List.take_append_drop]
          have hmin1' : (rest.drop (s3 - 1)).sum ≤ C1 := by
            have hd : (a :: rest).drop s3 = rest.drop (s3 - 1) := by
              cases s3 with | zero => omega | succ k => simp
            rwa [hd] at hmin1
          refine ⟨rest.drop (s3 - 1), a :: rest.take (s3 - 1),
            by simp at hlen ⊢; omega, by simp at hlen ⊢; omega, ?_, hmin1', ?_⟩
          · have hcat : (rest.drop (s3 - 1) : Multiset ℕ) + (rest.take (s3 - 1) : Multiset ℕ) =
                (rest : Multiset ℕ) := by
              rw [add_comm, Multiset.coe_add, List.take_append_drop]
            simp only [← Multiset.cons_coe, Multiset.add_cons, hcat]
          · simp only [List.sum_cons] at hsum ⊢; omega

private def attS (att : List (ℕ × ℕ)) : ℕ := (att.map Prod.snd).sum

private def attB (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.2 + 1)).sum

private def attB1 (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - 1 - p.2)).sum

private def attDF (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - p.2)).sum

private def attC (att : List (ℕ × ℕ)) : Multiset ℕ := (att.map Prod.fst : Multiset ℕ)

private def attValid (att : List (ℕ × ℕ)) : Prop := ∀ p ∈ att, 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1

private lemma facesState_trim_last_W {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin (nb + 1) → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin (nb + 1) → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin (nb + 1) → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s (nb + 1) nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F
      (fun i => bw i.castSucc) bc
      (fun i t => wTouch i.castSucc t) cTouch
      (fun i j => adj i.castSucc j)
      (bw (Fin.last nb) ::ₘ b_ext) c_ext := by
  have h1 := facesState_trim (nb₀ := nb) (nc₀ := nc) (Nat.le_succ nb) le_rfl h
  have htail_b : (List.ofFn (fun i : Fin (nb + 1 - nb) => bw ⟨nb + i.val, by omega⟩) : Multiset ℕ) +
      b_ext = bw (Fin.last nb) ::ₘ b_ext := by
    have hfn : List.ofFn (fun i : Fin (nb + 1 - nb) => bw ⟨nb + i.val, by omega⟩) =
        [bw (Fin.last nb)] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; simp; congr 1
    rw [hfn]; rfl
  have htail_c : (List.ofFn (fun j : Fin (nc - nc) => bc ⟨nc + j.val, by omega⟩) : Multiset ℕ) +
      c_ext = c_ext := by
    have hnil : List.ofFn (fun j : Fin (nc - nc) => bc ⟨nc + j.val, by omega⟩) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hnil]; simp
  rw [htail_b, htail_c] at h1
  exact facesState_congr rfl rfl (by funext i; rfl) (by funext j; rfl)
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1

private lemma facesState_trim_last_C {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin (nc + 1) → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin (nc + 1) → Fin r → Prop}
    {adj : Fin nb → Fin (nc + 1) → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb (nc + 1) F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F
      bw (fun j => bc j.castSucc)
      wTouch (fun j t => cTouch j.castSucc t)
      (fun i j => adj i j.castSucc)
      b_ext (bc (Fin.last nc) ::ₘ c_ext) :=
  facesState_symm_bc (facesState_trim_last_W (facesState_symm_bc h))

private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)

private def S5Op.isW : S5Op → Bool
  | .partC _ _ => true
  | .loop12 _ => true
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false
  | .b2c1 _ => false

mutual
  private def s5OpNodes : S5Op → ℕ
    | .partC _ _ => 1
    | .loop12 ws => 1 + s5OpsNodes ws
    | .pairW _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachC _ cs => 1 + s5OpsNodes cs
    | .pairC _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachW _ ws => 1 + s5OpsNodes ws
    | .b2c1 ws => 1 + s5OpsNodes ws

  private def s5OpsNodes : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpNodes op + s5OpsNodes rest
end

mutual
  private def s5OpValid : S5Op → Prop
    | .partC y k => 1 ≤ k ∧ k ≤ y - 1
    | .loop12 ws => s5OpsValid true ws
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws
    | .b2c1 ws => s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end

mutual
  private def s5OpDF : S5Op → ℕ
    | .partC y k => y - k
    | .loop12 ws => 3 + s5OpsDF ws
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws
    | .b2c1 ws => 2 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end

mutual
  private def s5OpDS : S5Op → ℕ
    | .partC _ k => k
    | .loop12 ws => 1 + s5OpsDS ws
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws
    | .b2c1 ws => s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end

mutual
  private def s5OpDBW : S5Op → ℕ
    | .partC _ k => k + 1
    | .loop12 _ => 1
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0
    | .b2c1 _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end

mutual
  private def s5OpDBC : S5Op → ℕ
    | .partC _ _ => 0
    | .loop12 _ => 0
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x
    | .b2c1 _ => 1

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end

mutual
  private def s5OpDAdd : S5Op → ℕ
    | .partC y _ => y
    | .loop12 ws => 4 + s5OpsDAdd ws
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws
    | .b2c1 ws => 2 + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
end

mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .partC y k => Multiset.replicate (y - 1 - k) 1
    | .loop12 ws => (3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .b2c1 ws => (2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end

mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .partC y _ => {y}
    | .loop12 ws => 2 ::ₘ 2 ::ₘ s5OpsCExt ws
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws
    | .b2c1 ws => 1 ::ₘ s5OpsCExt ws

  private def s5OpsCExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpCExt op + s5OpsCExt rest
end

private lemma s5OpsValid_iff (side : Bool) (L : List S5Op) :
    s5OpsValid side L ↔ ∀ op ∈ L, op.isW = side ∧ s5OpValid op := by
  induction L with
  | nil => simp [s5OpsValid]
  | cons op rest ih =>
    simp only [s5OpsValid, ih, List.mem_cons]
    constructor
    · rintro ⟨hs, hv, hr⟩ q (rfl | hq)
      · exact ⟨hs, hv⟩
      · exact hr q hq
    · intro h
      exact ⟨(h op (Or.inl rfl)).1, (h op (Or.inl rfl)).2, fun q hq => h q (Or.inr hq)⟩

private lemma s5Op_dF_add_ds_and_list :
    ∀ (N : ℕ),
      (∀ op : S5Op, s5OpNodes op ≤ N → s5OpValid op → s5OpDF op + s5OpDS op = s5OpDAdd op) ∧
      (∀ (side : Bool) (L : List S5Op), s5OpsNodes L ≤ N → s5OpsValid side L →
        s5OpsDF L + s5OpsDS L = s5OpsDAdd L) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun op hn _ => ?_, fun side L hn _ => ?_⟩
    · cases op <;> simp [s5OpNodes] at hn
    · cases L with
      | nil => simp [s5OpsDF, s5OpsDS, s5OpsDAdd]
      | cons op _ => cases op <;> simp [s5OpsNodes, s5OpNodes] at hn
  | succ N ih =>
    have h1 : ∀ op : S5Op, s5OpNodes op ≤ N + 1 → s5OpValid op →
        s5OpDF op + s5OpDS op = s5OpDAdd op := by
      intro op hn hv
      cases op with
      | partC y k => simp only [s5OpDF, s5OpDS, s5OpDAdd, s5OpValid] at hv ⊢; omega
      | loop12 ws =>
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | pairW x y ws cs =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2.2.1
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2.2.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | attachC x cs =>
        simp only [s5OpValid] at hv
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | pairC x y ws cs =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2.2.1
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2.2.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | attachW x ws =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | b2c1 ws =>
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
    refine ⟨h1, ?_⟩
    intro side L
    induction L with
    | nil => intro _ _; simp [s5OpsDF, s5OpsDS, s5OpsDAdd]
    | cons op rest ihr =>
      intro hn hv
      have hop_pos : 1 ≤ s5OpNodes op := by cases op <;> simp [s5OpNodes] <;> omega
      have ho := h1 op (by simp [s5OpsNodes] at hn; omega) hv.2.1
      have hr := ihr (by simp [s5OpsNodes] at hn; omega) hv.2.2
      simp only [s5OpsDF, s5OpsDS, s5OpsDAdd]; omega

private lemma facesState_apply_s5Op_rec :
    ∀ (N : ℕ),
      (∀ (op : S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpNodes op ≤ N → s5OpValid op →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (op.isW = true → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            (Function.update bw i₀ (bw i₀ + s5OpDBW op)) bc
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) ∧
        (op.isW = false → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            bw (Function.update bc j₀ (bc j₀ + s5OpDBC op))
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op))) ∧
      (∀ (L : List S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpsNodes L ≤ N →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (s5OpsValid true L → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpsDAdd L) (s + s5OpsDS L) nb nc
            (Function.update F t₀ (F t₀ + s5OpsDF L))
            (Function.update bw i₀ (bw i₀ + s5OpsDBW L)) bc
            wTouch cTouch adj (b_ext + s5OpsBExt L) (c_ext + s5OpsCExt L)) ∧
        (s5OpsValid false L → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpsDAdd L) (s + s5OpsDS L) nb nc
            (Function.update F t₀ (F t₀ + s5OpsDF L))
            bw (Function.update bc j₀ (bc j₀ + s5OpsDBC L))
            wTouch cTouch adj (b_ext + s5OpsBExt L) (c_ext + s5OpsCExt L))) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun op _ _ _ _ _ _ _ _ _ _ _ _ _ hn => ?_, fun L _ _ _ _ _ _ _ _ _ _ _ _ _ hn h => ?_⟩
    · cases op <;> simp [s5OpNodes] at hn
    · cases L with
      | nil =>
        refine ⟨fun _ i₀ t₀ _ => ?_, fun _ j₀ t₀ _ => ?_⟩
        · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
        · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
      | cons op _ => cases op <;> simp [s5OpsNodes, s5OpNodes] at hn
  | succ N ih =>
    have hstep_op : ∀ (op : S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpNodes op ≤ N + 1 → s5OpValid op →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (op.isW = true → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            (Function.update bw i₀ (bw i₀ + s5OpDBW op)) bc
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) ∧
        (op.isW = false → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            bw (Function.update bc j₀ (bc j₀ + s5OpDBC op))
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) := by
      intro op r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext hn hv h
      cases op with
      | partC y k =>
        refine ⟨fun _ i₀ t₀ hit => facesState_partial_attach_C hv.1 hv.2 h i₀ t₀ hit,
          fun hf => by simp [S5Op.isW] at hf⟩
      | loop12 ws =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_white_leaf h1 (Fin.last nc) t₀ (by simp)
        have h3 := facesState_add_black_leaf h2 (Fin.last nb) t₀ (by simp)
        have h4 := facesState_add_digon h3 (Fin.last nb) (Fin.last (nc + 1)) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hv (Fin.last nb) t₀ (by simp)
        have h6 := facesState_trim_last_C h5
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbext : (3 + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hcext : (2 : ℕ) ::ₘ ((2 : ℕ) ::ₘ (c_ext + s5OpsCExt ws)) =
            c_ext + (2 ::ₘ 2 ::ₘ s5OpsCExt ws) := by simp only [Multiset.add_cons]
        have hcext_el : Function.update (Fin.snoc (α := fun _ => ℕ)
            (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) 2) 1)
            (Fin.last (nc + 1)) 2 (Fin.last nc).castSucc = 2 := by
          rw [Function.update_of_ne (Fin.castSucc_ne_last _), Fin.snoc_castSucc, Function.update_self]
        have h3_eq : 1 + 1 + 1 + s5OpsDBW ws = 3 + s5OpsDBW ws := by omega
        have h2_eq : (1 : ℕ) + 1 = 2 := rfl
        have hs_eq : s + 1 + s5OpsDS ws = s + (1 + s5OpsDS ws) := by omega
        simp only [Fin.snoc_last, Function.update_self, h3_eq, h2_eq, hbext, hs_eq] at h8
        rw [hcext_el, hcext] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Function.update_apply, Fin.castSucc_inj, Fin.snoc_castSucc]
        · funext j
          simp [Fin.snoc_castSucc]
      | pairW x y ws cs =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        rcases hv with ⟨hx2, hxy, hws, hcs⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_digons (y - x - 1) h1 i₀ (Fin.last nc) (by simp)
        have h3 := facesState_add_white_leaf h2 (Fin.last nc) t₀ (by simp)
        have h4 := facesState_add_digons (x - 1) h3 (Fin.last nb) (Fin.last nc) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hws (Fin.last nb) t₀ (by simp)
        have h6 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h5).2 hcs (Fin.last nc) t₀ (by simp)
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbw_last : 1 + (x - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbc_last : 1 + (y - x - 1) + 1 + (x - 1) + s5OpsDBC cs = y + s5OpsDBC cs := by omega
        have hds_eq : s + (y - x - 1) + (x - 1) + s5OpsDS ws + s5OpsDS cs =
            s + ((y - 2) + s5OpsDS ws + s5OpsDS cs) := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws + s5OpsBExt cs) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        have hce : (y + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt ws + s5OpsCExt cs) =
            c_ext + ((y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbc_last, hbe, hce, hds_eq] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          have hne : i.castSucc ≠ Fin.last nb := Fin.castSucc_ne_last i
          simp only [Function.update_of_ne hne, Fin.snoc_castSucc]
          by_cases hi : i = i₀
          · subst hi; simp; omega
          · simp [hi]
        · funext j
          simp [Fin.snoc_castSucc]
      | attachC x cs =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        rcases hv with ⟨hx2, hcs⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_digons (x - 1) h1 i₀ (Fin.last nc) (by simp)
        have h3 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h2).2 hcs (Fin.last nc) t₀ (by simp)
        have h4 := facesState_trim_last_C h3
        have hbc_last : 1 + (x - 1) + s5OpsDBC cs = x + s5OpsDBC cs := by omega
        have hce : (x + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt cs) =
            c_ext + ((x + s5OpsDBC cs) ::ₘ s5OpsCExt cs) := by rw [Multiset.add_cons]
        have hs_eq : s + (x - 1) + s5OpsDS cs = s + ((x - 1) + s5OpsDS cs) := by omega
        simp only [Fin.snoc_last, Function.update_self, hbc_last, hce, hs_eq] at h4
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun _ _ h' => h')
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h4
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
        · funext j
          simp [Fin.snoc_castSucc]
      | pairC x y ws cs =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        rcases hv with ⟨hy2, hyx, hws, hcs⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_digons (x - y - 1) h1 (Fin.last nb) j₀ (by simp)
        have h3 := facesState_add_black_leaf h2 (Fin.last nb) t₀ (by simp)
        have h4 := facesState_add_digons (y - 1) h3 (Fin.last nb) (Fin.last nc) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hws (Fin.last nb) t₀ (by simp)
        have h6 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h5).2 hcs (Fin.last nc) t₀ (by simp)
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbw_last : 1 + (x - y - 1) + 1 + (y - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbc_last : 1 + (y - 1) + s5OpsDBC cs = y + s5OpsDBC cs := by omega
        have hds_eq : s + (x - y - 1) + (y - 1) + s5OpsDS ws + s5OpsDS cs =
            s + ((x - 2) + s5OpsDS ws + s5OpsDS cs) := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws + s5OpsBExt cs) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        have hce : (y + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt ws + s5OpsCExt cs) =
            c_ext + ((y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbc_last, hbe, hce, hds_eq] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j
          have hne : j.castSucc ≠ Fin.last nc := Fin.castSucc_ne_last j
          simp only [Function.update_of_ne hne, Fin.snoc_castSucc]
          by_cases hj : j = j₀
          · subst hj; simp; omega
          · simp [hj]
      | attachW x ws =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        rcases hv with ⟨hx2, hws⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_digons (x - 1) h1 (Fin.last nb) j₀ (by simp)
        have h3 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h2).1 hws (Fin.last nb) t₀ (by simp)
        have h4 := facesState_trim_last_W h3
        have hbw_last : 1 + (x - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hs_eq : s + (x - 1) + s5OpsDS ws = s + ((x - 1) + s5OpsDS ws) := by omega
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbe, hs_eq] at h4
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun _ _ h' => h')
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h4
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
      | b2c1 ws =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_black_leaf h1 (Fin.last nb) t₀ (by simp)
        have h3 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h2).1 hv (Fin.last nb) t₀ (by simp)
        have h4 := facesState_trim_last_W h3
        have h5 := facesState_trim_last_C h4
        have hbe : (2 + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hce : (1 : ℕ) ::ₘ (c_ext + s5OpsCExt ws) =
            c_ext + (1 ::ₘ s5OpsCExt ws) := by rw [Multiset.add_cons]
        have h2_eq : 1 + 1 + s5OpsDBW ws = 2 + s5OpsDBW ws := by omega
        simp only [Fin.snoc_last, Function.update_self, h2_eq, hbe, hce] at h5
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h5
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j; simp [Fin.snoc_castSucc]
    refine ⟨hstep_op, ?_⟩
    intro L
    induction L with
    | nil =>
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext _ h
      refine ⟨fun _ i₀ t₀ _ => ?_, fun _ j₀ t₀ _ => ?_⟩
      · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
      · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
    | cons op rest ihr =>
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext hn h
      refine ⟨fun hv i₀ t₀ hit => ?_, fun hv j₀ t₀ hjt => ?_⟩
      · have h1 := (hstep_op op (by simp [s5OpsNodes] at hn; omega) hv.2.1 h).1 hv.1 i₀ t₀ hit
        have h2 := (ihr (by simp [s5OpsNodes] at hn; omega) h1).1 hv.2.2 i₀ t₀ hit
        have hF : Function.update (Function.update F t₀ (F t₀ + s5OpDF op)) t₀
            (Function.update F t₀ (F t₀ + s5OpDF op) t₀ + s5OpsDF rest) =
            Function.update F t₀ (F t₀ + (s5OpDF op + s5OpsDF rest)) := by
          funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        have hbw : Function.update (Function.update bw i₀ (bw i₀ + s5OpDBW op)) i₀
            (Function.update bw i₀ (bw i₀ + s5OpDBW op) i₀ + s5OpsDBW rest) =
            Function.update bw i₀ (bw i₀ + (s5OpDBW op + s5OpsDBW rest)) := by
          funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
        simp only [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt]
        simp only [add_assoc] at h2 ⊢
        exact facesState_congr (by omega) hF hbw rfl
          (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2
      · have h1 := (hstep_op op (by simp [s5OpsNodes] at hn; omega) hv.2.1 h).2 hv.1 j₀ t₀ hjt
        have h2 := (ihr (by simp [s5OpsNodes] at hn; omega) h1).2 hv.2.2 j₀ t₀ hjt
        have hF : Function.update (Function.update F t₀ (F t₀ + s5OpDF op)) t₀
            (Function.update F t₀ (F t₀ + s5OpDF op) t₀ + s5OpsDF rest) =
            Function.update F t₀ (F t₀ + (s5OpDF op + s5OpsDF rest)) := by
          funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        have hbc : Function.update (Function.update bc j₀ (bc j₀ + s5OpDBC op)) j₀
            (Function.update bc j₀ (bc j₀ + s5OpDBC op) j₀ + s5OpsDBC rest) =
            Function.update bc j₀ (bc j₀ + (s5OpDBC op + s5OpsDBC rest)) := by
          funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
        simp only [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt]
        simp only [add_assoc] at h2 ⊢
        exact facesState_congr (by omega) hF rfl hbc
          (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2

private lemma facesState_apply_s5W_placed :
    ∀ (ops : List (S5Op × Fin 3)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ} (i₀ : Fin nb),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ p ∈ ops, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i₀ p.2) →
      HasFacesState 3 (d + s5OpsDAdd (ops.map Prod.fst))
        (s + s5OpsDS (ops.map Prod.fst)) nb nc
        (fun t => F t + (ops.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        (Function.update bw i₀ (bw i₀ + s5OpsDBW (ops.map Prod.fst))) bc
        wTouch cTouch adj
        (b_ext + s5OpsBExt (ops.map Prod.fst))
        (c_ext + s5OpsCExt (ops.map Prod.fst))
  | [], _, _, _, _, F, bw, bc, _, _, _, _, _, i₀, h, _ => by
    simpa [s5OpsDAdd, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
  | (op, t₀) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, i₀, h, hv => by
    have hh := hv (op, t₀) (by simp)
    have h1 := ((facesState_apply_s5Op_rec (s5OpNodes op)).1 op le_rfl hh.2.1 h).1 hh.1 i₀ t₀ hh.2.2
    have h2 := facesState_apply_s5W_placed rest i₀ h1 (fun p hp => hv p (by simp [hp]))
    have hF : (fun t => Function.update F t₀ (F t₀ + s5OpDF op) t +
        (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ((if t₀ = t then s5OpDF op else 0) +
          (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)) := by
      funext t; by_cases ht : t = t₀
      · subst ht; simp; omega
      · have hne : t₀ ≠ t := Ne.symm ht; simp [ht, hne]
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + s5OpDBW op)) i₀
        (Function.update bw i₀ (bw i₀ + s5OpDBW op) i₀ + s5OpsDBW (rest.map Prod.fst)) =
        Function.update bw i₀ (bw i₀ + (s5OpDBW op + s5OpsDBW (rest.map Prod.fst))) := by
      funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
    simp only [List.map_cons, List.sum_cons, s5OpsDAdd, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt]
    simp only [add_assoc] at h2 ⊢
    exact facesState_congr (by omega) hF hbw rfl
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2

private lemma facesState_apply_s5C_placed :
    ∀ (ops : List (S5Op × Fin 3)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ} (j₀ : Fin nc),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ p ∈ ops, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j₀ p.2) →
      HasFacesState 3 (d + s5OpsDAdd (ops.map Prod.fst))
        (s + s5OpsDS (ops.map Prod.fst)) nb nc
        (fun t => F t + (ops.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        bw (Function.update bc j₀ (bc j₀ + s5OpsDBC (ops.map Prod.fst)))
        wTouch cTouch adj
        (b_ext + s5OpsBExt (ops.map Prod.fst))
        (c_ext + s5OpsCExt (ops.map Prod.fst))
  | [], _, _, _, _, F, bw, bc, _, _, _, _, _, j₀, h, _ => by
    simpa [s5OpsDAdd, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
  | (op, t₀) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, j₀, h, hv => by
    have hh := hv (op, t₀) (by simp)
    have h1 := ((facesState_apply_s5Op_rec (s5OpNodes op)).1 op le_rfl hh.2.1 h).2 hh.1 j₀ t₀ hh.2.2
    have h2 := facesState_apply_s5C_placed rest j₀ h1 (fun p hp => hv p (by simp [hp]))
    have hF : (fun t => Function.update F t₀ (F t₀ + s5OpDF op) t +
        (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ((if t₀ = t then s5OpDF op else 0) +
          (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)) := by
      funext t; by_cases ht : t = t₀
      · subst ht; simp; omega
      · have hne : t₀ ≠ t := Ne.symm ht; simp [ht, hne]
    have hbc : Function.update (Function.update bc j₀ (bc j₀ + s5OpDBC op)) j₀
        (Function.update bc j₀ (bc j₀ + s5OpDBC op) j₀ + s5OpsDBC (rest.map Prod.fst)) =
        Function.update bc j₀ (bc j₀ + (s5OpDBC op + s5OpsDBC (rest.map Prod.fst))) := by
      funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
    simp only [List.map_cons, List.sum_cons, s5OpsDAdd, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    simp only [add_assoc] at h2 ⊢
    exact facesState_congr (by omega) hF rfl hbc
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2

private lemma list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)

private def s5LexStage1 (a b : ℕ × List (ℕ × ℕ)) : Prop :=
  a.1 > b.1 ∨ (a.1 = b.1 ∧ attDF a.2 ≤ attDF b.2)

private def s5InsertDesc (item : ℕ × List (ℕ × ℕ)) :
    List (ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [] => [item]
  | hd :: tl =>
    if item.1 > hd.1 ∨ (item.1 = hd.1 ∧ attDF item.2 ≤ attDF hd.2) then item :: hd :: tl
    else hd :: s5InsertDesc item tl

private lemma s5InsertDesc_props (item : ℕ × List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ)))
    (hpw : List.Pairwise s5LexStage1 L) :
    (s5InsertDesc item L).length = L.length + 1 ∧
    ((s5InsertDesc item L : Multiset _) = item ::ₘ (L : Multiset _)) ∧
    List.Pairwise s5LexStage1 (s5InsertDesc item L) := by
  induction L with
  | nil => simp [s5InsertDesc]
  | cons hd tl ih =>
    have hpw_tl : List.Pairwise s5LexStage1 tl := (List.pairwise_cons.mp hpw).2
    have hhd_ge : ∀ x ∈ tl, s5LexStage1 hd x := (List.pairwise_cons.mp hpw).1
    rcases ih hpw_tl with ⟨hlen, hms, hpw'⟩
    simp only [s5InsertDesc]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h
      · have hdx := hhd_ge x hxt
        dsimp only [s5LexStage1] at hdx ⊢; omega
    · refine ⟨by simp [hlen], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
      · intro x hx
        have hmem : x ∈ (s5InsertDesc item tl : Multiset _) := Multiset.mem_coe.mpr hx
        rw [hms] at hmem
        rcases Multiset.mem_cons.mp hmem with rfl | hxt
        · dsimp only [s5LexStage1]; omega
        · exact hhd_ge x (Multiset.mem_coe.mp hxt)

private lemma s5_stage1_stop4_props {M c₁ Y_top c_in_sum : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 : List (ℕ × List (ℕ × ℕ))}
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hb_len : (it0 :: it1 :: b_tl2).length = M)
    (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (hb_all : ∀ it ∈ it0 :: it1 :: b_tl2, 2 ≤ it.1 ∧ attValid it.2)
    (h0_ge4 : 4 ≤ it0.1) (y : ℕ) (co_tl : List ℕ) (b₁ sr : ℕ)
    (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hco_tl_sum : 2 * co_tl.length ≤ co_tl.sum)
    (hcin : M * Y_top ≤ c_in_sum)
    (hsum1 : ((it0 :: it1 :: b_tl2).map Prod.fst).sum = (2 * M + 1) + sr + (co_tl.length + 1) + c₁)
    (hsum2 : ((it0 :: it1 :: b_tl2).map Prod.fst).sum + b₁ = c_in_sum + (y + co_tl.sum) + c₁)
    (hinv : it0.1 ≤ Y_top ∨ sr + 3 ≤ M + b₁) (hsr_pos : 1 ≤ sr) :
    let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
    let k := min sr (min (y - 1) max_k)
    (it1.1 = 2 → sr + 5 ≤ it0.1) ∧ 1 ≤ max_k ∧ 1 ≤ k ∧ y - 1 - k ≤ b₁ ∧ (1 ≤ b₁ → y - 1 - k < b₁) := by
  have hpw_tl : List.Pairwise s5LexStage1 (it1 :: b_tl2) := (List.pairwise_cons.mp hbpw).2
  have h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1 := fun z hz => by
    have := (List.pairwise_cons.mp hbpw).1 z hz; dsimp only [s5LexStage1] at this; omega
  have h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1 := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact le_rfl
    · have := (List.pairwise_cons.mp hpw_tl).1 z hzr; dsimp only [s5LexStage1] at this; omega
  have hit1_eq2_sr : it1.1 = 2 → sr + 5 ≤ it0.1 := by
    intro h12
    have haux : ∀ L : List (ℕ × List (ℕ × ℕ)), (∀ z ∈ L, z.1 = 2) →
        (L.map Prod.fst).sum = 2 * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a r ihr =>
        intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := ha a (by simp); have := ihr (fun z hz => ha z (by simp [hz])); omega
    have htl_sum : ((it1 :: b_tl2).map Prod.fst).sum = 2 * (M - 1) := by
      have h1 := haux (it1 :: b_tl2) (fun z hz => by
        have := (hb_all z (by simp [hz])).1; have := h1_dom z hz; omega)
      have hl : (it1 :: b_tl2).length = M - 1 := by simp at hb_len ⊢; omega
      omega
    simp only [List.map_cons, List.sum_cons] at hsum1 htl_sum
    clear * - hsum1 htl_sum hc1 hM3; omega
  have hlist_bd : ∀ (L : List (ℕ × List (ℕ × ℕ))) (B : ℕ), (∀ z ∈ L, z.1 ≤ B) →
      (L.map Prod.fst).sum ≤ L.length * B := by
    intro L B; induction L with
    | nil => intro _; simp
    | cons a r ihr =>
      intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := ha a (by simp); have h2 := ihr (fun z hz => ha z (by simp [hz]))
      nlinarith only [h1, h2]
  have hb_sum_le : ((it0 :: it1 :: b_tl2).map Prod.fst).sum ≤ M * it0.1 := by
    have h1 := hlist_bd (it0 :: it1 :: b_tl2) it0.1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact le_rfl
      · exact h0_dom z hzt)
    simpa [hb_len] using h1
  have hb_sum_strict : it1.1 < it0.1 →
      ((it0 :: it1 :: b_tl2).map Prod.fst).sum + (M - 1) ≤ M * it0.1 := by
    intro hlt
    have h1 := hlist_bd (it1 :: b_tl2) (it0.1 - 1) (fun z hz => by have := h1_dom z hz; omega)
    have hl : (it1 :: b_tl2).length = M - 1 := by simp at hb_len ⊢; omega
    rw [hl] at h1
    simp only [List.map_cons, List.sum_cons] at h1 ⊢
    have hmul : (M - 1) * (it0.1 - 1) + (M - 1) = (M - 1) * it0.1 := by
      rw [← Nat.mul_add_one]; congr 1; omega
    have hM1 : M = (M - 1) + 1 := by omega
    nlinarith only [h1, hmul, hM1]
  have hb1_sr_ge : (M + 1) * (y - 2) + co_tl.length ≤ b₁ + sr := by
    have hcin_y : M * y ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M hy_bd.2) hcin
    have hy2 : (y - 2) + 2 = y := by omega
    nlinarith only [hcin_y, hco_tl_sum, hsum1, hsum2, hy2, hM3]
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  have hmk_pos : 1 ≤ max_k := by
    dsimp only [max_k]; split_ifs with h
    · rcases h with ⟨h5, _⟩ | h2
      · omega
      · have := hit1_eq2_sr h2; omega
    · omega
  let k := min sr (min (y - 1) max_k)
  have hk1 : 1 ≤ k := by dsimp only [k]; clear * - hsr_pos hy_bd hmk_pos; omega
  refine ⟨hit1_eq2_sr, hmk_pos, hk1, ?_⟩
  by_cases hk_eq_y : k = y - 1
  · constructor <;> [clear * - hk_eq_y; (intro hb1; clear * - hk_eq_y hb1)] <;> omega
  · by_cases hk_eq_sr : k = sr
    · have hy3 : 3 ≤ y := by dsimp only [k] at hk_eq_y hk_eq_sr; clear * - hk_eq_y hk_eq_sr hsr_pos hy_bd; omega
      have h4 : 4 * (y - 2) ≤ (M + 1) * (y - 2) := Nat.mul_le_mul_right _ (by omega)
      constructor <;> [clear * - h4 hb1_sr_ge hy3 hk_eq_sr; (intro _; clear * - h4 hb1_sr_ge hy3 hk_eq_sr hk_eq_y)] <;> omega
    · have hk_eq_mk : k = max_k := by dsimp only [k] at hk_eq_y hk_eq_sr ⊢; clear * - hk_eq_y hk_eq_sr; omega
      have h1_ne2 : it1.1 ≠ 2 := by
        intro h12; have hs := hit1_eq2_sr h12
        dsimp only [max_k] at hk_eq_mk; rw [if_pos (Or.inr h12)] at hk_eq_mk
        dsimp only [k] at hk_eq_sr; clear * - hs hk_eq_mk hk_eq_sr; omega
      by_cases h5lt : 5 ≤ it0.1 ∧ it1.1 < it0.1
      · have hk_v : k = it0.1 - 4 := by
          dsimp only [max_k] at hk_eq_mk; rw [if_pos (Or.inl h5lt)] at hk_eq_mk; exact hk_eq_mk
        by_cases h0_leY : it0.1 ≤ Y_top
        · have hmul : M * it0.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M h0_leY) hcin
          have hst := hb_sum_strict h5lt.2
          constructor
          · clear * - hsum2 hst hmul hy_bd hc1 hco_tl_sum hM3 hk_v h5lt; omega
          · intro _; clear * - hsum2 hst hmul hy_bd hc1 hco_tl_sum hM3 hk_v h5lt; omega
        · have hinv_r : sr + 3 ≤ M + b₁ := hinv.resolve_left h0_leY
          have hy3 : 3 ≤ y := by clear * - hk_v h5lt hk_eq_y hy_bd hk1; omega
          have h2b : 2 * b₁ ≥ M * (y - 3) + y + 1 := by
            have hy_eq : (y - 3) + 1 = y - 2 := by clear * - hy3; omega
            have hy_eq2 : (y - 3) + 3 = y := by clear * - hy3; omega
            nlinarith only [hb1_sr_ge, hinv_r, hy_eq, hy_eq2, hM3]
          have h3y : 3 * (y - 3) ≤ M * (y - 3) := Nat.mul_le_mul_right _ hM3
          constructor
          · clear * - h2b h3y hy3 hk1; omega
          · intro _; clear * - h2b h3y hy3 hk1; omega
      · have hk_v : k = it0.1 - 3 := by
          dsimp only [max_k] at hk_eq_mk; rw [if_neg (by tauto)] at hk_eq_mk; exact hk_eq_mk
        by_cases h0_leY : it0.1 ≤ Y_top
        · have hmul : M * it0.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M h0_leY) hcin
          constructor
          · clear * - hsum2 hb_sum_le hmul hy_bd hc1 hco_tl_sum hk_v h0_ge4; omega
          · intro _; clear * - hsum2 hb_sum_le hmul hy_bd hc1 hco_tl_sum hk_v h0_ge4; omega
        · have hinv_r : sr + 3 ≤ M + b₁ := hinv.resolve_left h0_leY
          have hy3 : 3 ≤ y := by clear * - hk_v h0_ge4 hk_eq_y hy_bd hk1; omega
          have h2b : 2 * b₁ ≥ M * (y - 3) + y + 1 := by
            have hy_eq : (y - 3) + 1 = y - 2 := by clear * - hy3; omega
            have hy_eq2 : (y - 3) + 3 = y := by clear * - hy3; omega
            nlinarith only [hb1_sr_ge, hinv_r, hy_eq, hy_eq2, hM3]
          have h3y : 3 * (y - 3) ≤ M * (y - 3) := Nat.mul_le_mul_right _ hM3
          constructor
          · clear * - h2b h3y hy3 hk1; omega
          · intro _; clear * - h2b h3y hy3 hk1; omega

private lemma s5_attach_first_step_ms (it0 : ℕ × List (ℕ × ℕ)) (b_tl : List (ℕ × List (ℕ × ℕ)))
    (y k : ℕ) (co_tl : List ℕ) (b_next : List (ℕ × List (ℕ × ℕ)))
    (hk_le : k + 1 ≤ it0.1)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ (b_tl : Multiset _)) :
    (b_next.map (fun it => it.1 + attB it.2) : Multiset ℕ) =
      ((it0 :: b_tl).map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    (b_next.map (fun it => attB1 it.2)).sum =
      ((it0 :: b_tl).map (fun it => attB1 it.2)).sum + (y - 1 - k) ∧
    (b_next.map (fun it => attS it.2)).sum =
      ((it0 :: b_tl).map (fun it => attS it.2)).sum + k ∧
    (co_tl : Multiset ℕ) + (b_next.map (fun it => attC it.2)).sum =
      ((y :: co_tl : List ℕ) : Multiset ℕ) + ((it0 :: b_tl).map (fun it => attC it.2)).sum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    simp only [List.map_cons, ← Multiset.cons_coe, attB, List.sum_cons]
    congr 1; omega
  · have h1 : (b_next.map (fun it => attB1 it.2) : Multiset ℕ) =
        attB1 ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attB1 it.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hb1' : attB1 ((y, k) :: it0.2) = (y - 1 - k) + attB1 it0.2 := by simp [attB1]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hb1'; omega
  · have h1 : (b_next.map (fun it => attS it.2) : Multiset ℕ) =
        attS ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attS it.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hs' : attS ((y, k) :: it0.2) = k + attS it0.2 := by simp [attS]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hs'; omega
  · have h1 : (b_next.map (fun it => attC it.2) : Multiset (Multiset ℕ)) =
        attC ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attC it.2) : Multiset (Multiset ℕ)) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hc' : attC ((y, k) :: it0.2) = y ::ₘ attC it0.2 := by simp [attC]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons,
      ← Multiset.cons_coe] at h2 ⊢
    rw [h2, hc', ← Multiset.singleton_add y (attC it0.2), ← Multiset.singleton_add y (co_tl : Multiset ℕ)]
    ac_rfl

private lemma s5_attach_first_step_att {Y_top sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (hyY : y ≤ Y_top)
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1) (h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1)
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hatt_inv : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2,
      p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr = 0 ∨
        ((∀ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ 3)))) :
    ∀ it ∈ b_next, ∀ p ∈ it.2,
      p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr - k = 0 ∨
        ((∀ z ∈ b_next, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_next, z.1 ≤ 3))) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hlift_old : ∀ (p : ℕ × ℕ),
      (p.2 = p.1 - 1 ∨ sr = 0 ∨
        ((∀ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ p.2 + 3) ∧
          (∃ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ 3))) →
      (p.2 = p.1 - 1 ∨ sr - k = 0 ∨
        ((∀ z ∈ b_next, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_next, z.1 ≤ 3))) := by
    intro p hp
    rcases hp with h1 | h2 | ⟨hdom, ⟨z3, hz3_in, hz3_le⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · refine Or.inr (Or.inr ⟨fun z hz => ?_, ?_⟩)
      · have hm : z ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hz
        rw [hbn_ms] at hm
        rcases Multiset.mem_cons.mp hm with rfl | htl
        · have := hdom it0 (by simp); omega
        · exact hdom z (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl))
      · rcases List.mem_cons.mp hz3_in with rfl | htl
        · exfalso; omega
        · exact ⟨z3, Multiset.mem_coe.mp (by rw [hbn_ms]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr htl)), hz3_le⟩
  intro it hit p hp
  have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
  rw [hbn_ms] at hm
  rcases Multiset.mem_cons.mp hm with rfl | htl
  · rcases List.mem_cons.mp hp with rfl | hpr
    · refine ⟨hyY, ?_⟩
      by_cases hky_eq : k = y - 1
      · exact Or.inl hky_eq
      · by_cases hksr_eq : k = sr
        · exact Or.inr (Or.inl (by omega))
        · have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hky_eq hksr_eq; omega
          refine Or.inr (Or.inr ⟨fun z hz => ?_, ⟨it0', Multiset.mem_coe.mp (by rw [hbn_ms]; simp [it0']), ?_⟩⟩)
          · have hmz : z ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hz
            rw [hbn_ms] at hmz
            rcases Multiset.mem_cons.mp hmz with rfl | hzt
            · dsimp only [max_k] at hk_mk; split_ifs at hk_mk <;> omega
            · have hz0 := h0_dom z (Multiset.mem_coe.mp hzt)
              have hz1 := h1_dom z (Multiset.mem_coe.mp hzt)
              dsimp only [max_k] at hk_mk; split_ifs at hk_mk with hcond
              · rcases hcond with ⟨_, hlt⟩ | h12 <;> omega
              · omega
          · dsimp only [it0', max_k] at hk_mk ⊢; split_ifs at hk_mk <;> omega
    · have hold := hatt_inv it0 (by simp) p hpr
      exact ⟨hold.1, hlift_old p hold.2⟩
  · have hold := hatt_inv it (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl)) p hp
    exact ⟨hold.1, hlift_old p hold.2⟩

private lemma s5_attach_first_step_inv {M Y_top b₁ sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (hM3 : 3 ≤ M) (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hk1 : 1 ≤ k) (hksr : k ≤ sr)
    (hneed_b1 : y - 1 - k ≤ b₁) (hit1_eq2_sr : it1.1 = 2 → sr + 5 ≤ it0.1)
    (h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1)
    (hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1)
    (hinv0 : it0.1 ≤ Y_top ∨ sr + 3 ≤ M + b₁)
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _)) :
    ∀ hne : b_next ≠ [],
      (b_next.head hne).1 ≤ Y_top ∨ (sr - k) + 3 ≤ M + (b₁ - (y - 1 - k)) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  intro hne
  rcases hinv0 with hL | hR
  · exact Or.inl (le_trans (hhd_le0 hne) hL)
  · by_cases h0_leY : it0.1 ≤ Y_top
    · exact Or.inl (le_trans (hhd_le0 hne) h0_leY)
    · by_cases hk_sr : k = sr
      · right; clear * - hk_sr hM3; omega
      · by_cases hk_y : k = y - 1
        · right; clear * - hR hk_y hksr hk1; omega
        · have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hk_sr hk_y; omega
          have h1_ne2 : it1.1 ≠ 2 := by
            intro h12; have := hit1_eq2_sr h12
            dsimp only [max_k] at hk_mk; rw [if_pos (Or.inr h12)] at hk_mk
            clear * - this hk_mk hk_sr hksr; omega
          by_cases h5lt : 5 ≤ it0.1 ∧ it1.1 < it0.1
          · have hk_v : k = it0.1 - 4 := by
              dsimp only [max_k] at hk_mk; rw [if_pos (Or.inl h5lt)] at hk_mk; exact hk_mk
            by_cases h6 : 6 ≤ it0.1
            · right; clear * - hR hk_v h6 h0_leY hy_bd hksr hneed_b1; omega
            · have h05 : it0.1 = 5 := by clear * - h5lt h6; omega
              by_cases hy4 : y = 4
              · left
                have hm : b_next.head hne ∈ (b_next : Multiset _) :=
                  Multiset.mem_coe.mpr (List.head_mem hne)
                rw [hbn_ms] at hm
                rcases Multiset.mem_cons.mp hm with heq | htl
                · rw [heq]; clear * - hk_v h05 hy4 hy_bd; omega
                · have := h1_dom _ (Multiset.mem_coe.mp htl)
                  clear * - this h5lt h05 hy4 hy_bd; omega
              · right; clear * - hR hk_v h05 hy4 h0_leY hy_bd hksr hneed_b1; omega
          · have hk_v : k = it0.1 - 3 := by
              dsimp only [max_k] at hk_mk; rw [if_neg (by tauto)] at hk_mk; exact hk_mk
            right; clear * - hR hk_v h0_leY hy_bd hksr hneed_b1 hk1; omega

private lemma s5_attach_first_step_deg2 {y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1)
    (hstop34 : ¬ (it0.1 = 3 ∨ (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
      ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)))
    (hkmk : k ≤ if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hdeg2_inv : ∀ it ∈ it0 :: it1 :: b_tl2, it.1 = 2 → attDF it.2 = 0 ∨
      ∃ p ∈ it.2, 2 * attDF it.2 ≤ ((it0 :: it1 :: b_tl2).map (fun z => attDF z.2)).sum + (p.1 - p.2)) :
    ∀ it ∈ b_next, it.1 = 2 → attDF it.2 = 0 ∨
      ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_next.map (fun z => attDF z.2)).sum + (p.1 - p.2) := by
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
  have hdf_sum_next : (b_next.map (fun z => attDF z.2)).sum =
      ((it0 :: it1 :: b_tl2).map (fun z => attDF z.2)).sum + (y - k) := by
    have h1 : (b_next.map (fun z => attDF z.2) : Multiset ℕ) =
        attDF it0'.2 ::ₘ ((it1 :: b_tl2).map (fun z => attDF z.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hdf0'; omega
  intro it hit h2
  have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
  rw [hbn_ms] at hm
  rcases Multiset.mem_cons.mp hm with rfl | htl
  · right
    refine ⟨(y, k), by simp, ?_⟩
    have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
      intro hcond; rw [if_pos hcond] at hkmk; dsimp only at h2; omega
    have hmem_sum : ∀ z ∈ it1 :: b_tl2,
        attDF it0'.2 + attDF z.2 ≤ (b_next.map (fun w => attDF w.2)).sum := by
      intro z hz
      have hle : attDF z.2 ≤ ((it1 :: b_tl2).map (fun w => attDF w.2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨z, hz, rfl⟩)
      simp only [List.map_cons, List.sum_cons] at hle hdf_sum_next
      clear * - hle hdf_sum_next hdf0'; omega
    by_cases heq01 : it1.1 = it0.1
    · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
      have hle01 : attDF it0.2 ≤ attDF it1.2 := by dsimp only [s5LexStage1] at hlex; omega
      have hms := hmem_sum it1 (by simp)
      dsimp only [it0'] at hms hdf0' ⊢; clear * - hle01 hms hdf0'; omega
    · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
        have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq01 this; omega
      by_cases h0z : attDF it0.2 = 0
      · dsimp only [it0'] at hdf0' ⊢; clear * - h0z hdf_sum_next hdf0'; omega
      · have hex_z : ∃ z ∈ it1 :: b_tl2, z.1 = 3 ∧ attDF it0.2 < attDF z.2 := by
          by_contra hno; push Not at hno
          exact hstop34 (Or.inr ⟨h04.1, h04.2, by omega, hno⟩)
        rcases hex_z with ⟨z, hz_in, _, hz_gt⟩
        have hms := hmem_sum z hz_in
        dsimp only [it0'] at hms hdf0' ⊢; clear * - hz_gt hms hdf0'; omega
  · rcases hdeg2_inv it (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl)) h2 with h0 | ⟨p, hp, hle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨p, hp, by clear * - hle hdf_sum_next; omega⟩

private structure S5Item where
  deg : ℕ
  ops : List S5Op

private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops

private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops

private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops

private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops

private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops

private def S5Item.bExt (it : S5Item) : Multiset ℕ := s5OpsBExt it.ops

private def S5Item.cExt (it : S5Item) : Multiset ℕ := s5OpsCExt it.ops

private def s5ItemsDF (L : List S5Item) : ℕ := (L.map S5Item.dF).sum

private def s5ItemsDS (L : List S5Item) : ℕ := (L.map S5Item.ds).sum

private def s5ItemsBExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.bExt).sum

private def s5ItemsCExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.cExt).sum

private def s5ItemsWMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def s5ItemsCMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)

private def s5InsertItem (x : S5Item) : List S5Item → List S5Item
  | [] => [x]
  | hd :: tl =>
    if x.deg > hd.deg ∨ (x.deg = hd.deg ∧ x.dF ≥ hd.dF) then x :: hd :: tl
    else hd :: s5InsertItem x tl

private def s5SortItems : List S5Item → List S5Item
  | [] => []
  | x :: rest => s5InsertItem x (s5SortItems rest)

private lemma s5InsertItem_props (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    (s5InsertItem x L).length = L.length + 1 ∧
    ((s5InsertItem x L : Multiset S5Item) = x ::ₘ (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hl, hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertItem]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
      · intro z hz
        have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
        rw [hms] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hzt
        · omega
        · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma s5SortItems_props (L : List S5Item) :
    (s5SortItems L).length = L.length ∧
    ((s5SortItems L : Multiset S5Item) = (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih =>
    rcases ih with ⟨hl, hms, hpw⟩
    rcases s5InsertItem_props x (s5SortItems rest) hpw with ⟨hl', hms', hpw'⟩
    refine ⟨by simp [s5SortItems, hl', hl], ?_, hpw'⟩
    simp only [s5SortItems, hms', hms, Multiset.cons_coe]

private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

private lemma facesState_apply_s5W_prefix :
    ∀ (k : ℕ) {d s nb nc : ℕ} (_ : k ≤ nb) {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (wOps : Fin nb → List (S5Op × Fin 3)),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i : Fin nb, i.val < k → ∀ p ∈ wOps i, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i p.2) →
      HasFacesState 3
        (d + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsDAdd ((wOps i).map Prod.fst))
        (s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsDS ((wOps i).map Prod.fst))
        nb nc
        (fun t => F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        (fun i => bw i + if i.val < k then s5OpsDBW ((wOps i).map Prod.fst) else 0) bc
        wTouch cTouch adj
        (b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsBExt ((wOps i).map Prod.fst))
        (c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsCExt ((wOps i).map Prod.fst))
  | 0, _, _, nb, _, _, F, bw, bc, _, _, _, _, _, wOps, h, _ => by
    have hemp : Finset.univ.filter (fun i : Fin nb => i.val < 0) = ∅ := by ext i; simp
    simpa [hemp] using h
  | k + 1, d, s, nb, nc, hk, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, wOps, h, hv => by
    have hprev := facesState_apply_s5W_prefix k (by omega) wOps h
      (fun i hi => hv i (by omega))
    let ik : Fin nb := ⟨k, by omega⟩
    have hstep := facesState_apply_s5W_placed (wOps ik) ik hprev (hv ik (by simp [ik]))
    have hflt : Finset.univ.filter (fun i : Fin nb => i.val < k + 1) =
        insert ik (Finset.univ.filter (fun i : Fin nb => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ik]; omega
    have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin nb => i.val < k) := by
      simp [ik]
    have hbw : Function.update (fun i : Fin nb => bw i + if i.val < k then s5OpsDBW ((wOps i).map Prod.fst) else 0)
        ik ((bw ik + if ik.val < k then s5OpsDBW ((wOps ik).map Prod.fst) else 0) +
          s5OpsDBW ((wOps ik).map Prod.fst)) =
        fun i : Fin nb => bw i + if i.val < k + 1 then s5OpsDBW ((wOps i).map Prod.fst) else 0 := by
      funext i
      by_cases hi : i = ik
      · subst hi; simp [ik]
      · have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
        rw [Function.update_of_ne hi]
        split_ifs <;> first | rfl | omega
    have hF : (fun t => (F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) +
          ((wOps ik).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) := by
      funext t; rw [hflt, Finset.sum_insert hnotmem]; omega
    have hs_eq : (s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsDS ((wOps i).map Prod.fst)) + s5OpsDS ((wOps ik).map Prod.fst) =
        s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsDS ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; omega
    have hb_eq : (b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsBExt ((wOps i).map Prod.fst)) + s5OpsBExt ((wOps ik).map Prod.fst) =
        b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsBExt ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    have hc_eq : (c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsCExt ((wOps i).map Prod.fst)) + s5OpsCExt ((wOps ik).map Prod.fst) =
        c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsCExt ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    rw [hs_eq, hb_eq, hc_eq] at hstep
    refine facesState_congr ?_ hF hbw rfl
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hstep
    rw [hflt, Finset.sum_insert hnotmem]; omega

private lemma facesState_apply_s5W_all {d s nb nc : ℕ} {F : Fin 3 → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (wOps : Fin nb → List (S5Op × Fin 3))
    (h : HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (hv : ∀ i : Fin nb, ∀ p ∈ wOps i, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i p.2) :
    HasFacesState 3
      (d + ∑ i : Fin nb, s5OpsDAdd ((wOps i).map Prod.fst))
      (s + ∑ i : Fin nb, s5OpsDS ((wOps i).map Prod.fst))
      nb nc
      (fun t => F t + ∑ i : Fin nb, ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
      (fun i => bw i + s5OpsDBW ((wOps i).map Prod.fst)) bc
      wTouch cTouch adj
      (b_ext + ∑ i : Fin nb, s5OpsBExt ((wOps i).map Prod.fst))
      (c_ext + ∑ i : Fin nb, s5OpsCExt ((wOps i).map Prod.fst)) := by
  have hall : Finset.univ.filter (fun i : Fin nb => i.val < nb) = Finset.univ := by
    ext i; simp
  have h1 := facesState_apply_s5W_prefix nb le_rfl wOps h (fun i _ => hv i)
  rw [hall] at h1
  exact facesState_congr rfl rfl (by funext i; simp [i.isLt]) rfl
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1

private lemma facesState_apply_s5C_prefix :
    ∀ (k : ℕ) {d s nb nc : ℕ} (_ : k ≤ nc) {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (cOps : Fin nc → List (S5Op × Fin 3)),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ j : Fin nc, j.val < k → ∀ p ∈ cOps j, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j p.2) →
      HasFacesState 3
        (d + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsDAdd ((cOps j).map Prod.fst))
        (s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsDS ((cOps j).map Prod.fst))
        nb nc
        (fun t => F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        bw (fun j => bc j + if j.val < k then s5OpsDBC ((cOps j).map Prod.fst) else 0)
        wTouch cTouch adj
        (b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsBExt ((cOps j).map Prod.fst))
        (c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsCExt ((cOps j).map Prod.fst))
  | 0, _, _, _, nc, _, F, bw, bc, _, _, _, _, _, cOps, h, _ => by
    have hemp : Finset.univ.filter (fun j : Fin nc => j.val < 0) = ∅ := by ext j; simp
    simpa [hemp] using h
  | k + 1, d, s, nb, nc, hk, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, cOps, h, hv => by
    have hprev := facesState_apply_s5C_prefix k (by omega) cOps h
      (fun j hj => hv j (by omega))
    let jk : Fin nc := ⟨k, by omega⟩
    have hstep := facesState_apply_s5C_placed (cOps jk) jk hprev (hv jk (by simp [jk]))
    have hflt : Finset.univ.filter (fun j : Fin nc => j.val < k + 1) =
        insert jk (Finset.univ.filter (fun j : Fin nc => j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jk]; omega
    have hnotmem : jk ∉ Finset.univ.filter (fun j : Fin nc => j.val < k) := by simp [jk]
    have hbc : Function.update (fun j : Fin nc => bc j + if j.val < k then s5OpsDBC ((cOps j).map Prod.fst) else 0)
        jk ((bc jk + if jk.val < k then s5OpsDBC ((cOps jk).map Prod.fst) else 0) +
          s5OpsDBC ((cOps jk).map Prod.fst)) =
        fun j : Fin nc => bc j + if j.val < k + 1 then s5OpsDBC ((cOps j).map Prod.fst) else 0 := by
      funext j
      by_cases hj : j = jk
      · subst hj; simp [jk]
      · have hne : j.val ≠ k := fun heq => hj (Fin.ext heq)
        rw [Function.update_of_ne hj]
        split_ifs <;> first | rfl | omega
    have hF : (fun t => (F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) +
          ((cOps jk).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) := by
      funext t; rw [hflt, Finset.sum_insert hnotmem]; omega
    have hs_eq : (s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsDS ((cOps j).map Prod.fst)) + s5OpsDS ((cOps jk).map Prod.fst) =
        s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsDS ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; omega
    have hb_eq : (b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsBExt ((cOps j).map Prod.fst)) + s5OpsBExt ((cOps jk).map Prod.fst) =
        b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsBExt ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    have hc_eq : (c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsCExt ((cOps j).map Prod.fst)) + s5OpsCExt ((cOps jk).map Prod.fst) =
        c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsCExt ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    rw [hs_eq, hb_eq, hc_eq] at hstep
    refine facesState_congr ?_ hF rfl hbc
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hstep
    rw [hflt, Finset.sum_insert hnotmem]; omega

private lemma facesState_apply_s5C_all {d s nb nc : ℕ} {F : Fin 3 → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (cOps : Fin nc → List (S5Op × Fin 3))
    (h : HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (hv : ∀ j : Fin nc, ∀ p ∈ cOps j, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j p.2) :
    HasFacesState 3
      (d + ∑ j : Fin nc, s5OpsDAdd ((cOps j).map Prod.fst))
      (s + ∑ j : Fin nc, s5OpsDS ((cOps j).map Prod.fst))
      nb nc
      (fun t => F t + ∑ j : Fin nc, ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
      bw (fun j => bc j + s5OpsDBC ((cOps j).map Prod.fst))
      wTouch cTouch adj
      (b_ext + ∑ j : Fin nc, s5OpsBExt ((cOps j).map Prod.fst))
      (c_ext + ∑ j : Fin nc, s5OpsCExt ((cOps j).map Prod.fst)) := by
  have hall : Finset.univ.filter (fun j : Fin nc => j.val < nc) = Finset.univ := by
    ext j; simp
  have h1 := facesState_apply_s5C_prefix nc le_rfl cOps h (fun j _ => hv j)
  rw [hall] at h1
  exact facesState_congr rfl rfl rfl (by funext j; simp [j.isLt])
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1

private def s5ThetaAdj (l₁ l₂ l₃ M : ℕ) (i j : Fin M) : Prop :=
  (1 ≤ i.val ∧ i = j) ∨
  ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) ∧ i.val = 0 ∧ j.val = 0) ∨
  (2 ≤ l₁ ∧ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = l₁ - 1 ∧ j.val = 0))) ∨
  (2 ≤ l₂ ∧ ((i.val = 0 ∧ j.val = l₁) ∨ (i.val = l₁ + l₂ - 2 ∧ j.val = 0))) ∨
  (2 ≤ l₃ ∧ ((i.val = 0 ∧ j.val = l₁ + l₂ - 1) ∨ (i.val = M - 1 ∧ j.val = 0))) ∨
  (∃ m, m + 1 < l₁ - 1 ∧ i.val = 1 + m ∧ j.val = 1 + m + 1) ∨
  (∃ m, m + 1 < l₂ - 1 ∧ i.val = l₁ + m ∧ j.val = l₁ + m + 1) ∨
  (∃ m, m + 1 < l₃ - 1 ∧ i.val = l₁ + l₂ - 1 + m ∧ j.val = l₁ + l₂ - 1 + m + 1)

private def s5ThetaTouch (l₁ l₂ : ℕ) {M : ℕ} (i : Fin M) (t : Fin 3) : Prop :=
  i.val = 0 ∨
    (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
    (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
    (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0))

private lemma s5Placed_df_sum3 (ops : List (S5Op × Fin 3)) :
    (ops.map (fun p => if p.2 = (0 : Fin 3) then s5OpDF p.1 else 0)).sum +
    (ops.map (fun p => if p.2 = (1 : Fin 3) then s5OpDF p.1 else 0)).sum +
    (ops.map (fun p => if p.2 = (2 : Fin 3) then s5OpDF p.1 else 0)).sum =
    s5OpsDF (ops.map Prod.fst) := by
  induction ops with
  | nil => simp [s5OpsDF]
  | cons p rest ih =>
    rcases p with ⟨op, t⟩
    simp only [List.map_cons, List.sum_cons, s5OpsDF]
    fin_cases t <;> simp <;> omega

private lemma s5_thetaWB_finish {d l₁ l₂ l₃ M p q t m0 m1 m2 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (b_fn c_fn : Fin M → S5Item)
    (hb_val : ∀ i, (b_fn i).valid true) (hc_val : ∀ j, (c_fn j).valid false)
    (dg : Fin M → Fin M → ℕ)
    (hdg : ∀ i j, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j)
    (eb ec : Fin M → ℕ)
    (hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg)
    (hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg)
    (wOps cOps : Fin M → List (S5Op × Fin 3))
    (hw_ops : ∀ i, (wOps i).map Prod.fst = (b_fn i).ops)
    (hc_ops : ∀ j, (cOps j).map Prod.fst = (c_fn j).ops)
    (hw_t : ∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ l₂ i op.2)
    (hc_t : ∀ j, ∀ op ∈ cOps j, s5ThetaTouch l₁ l₂ j op.2)
    {C0 C1 C2 : Multiset ℕ}
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ m0) (hS1 : C1.sum ≤ m1) (hS2 : C2.sum ≤ m2)
    (hF0 : (l₁ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hsum_b : (∑ i : Fin M, eb i) = C0.card + C1.card + C2.card + c1)
    (hsum_c : (∑ j : Fin M, ec j) + c1 = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum))
    (hb1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) + C2.card ≤
      ∑ i : Fin M, eb i)
    (hb2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      C0.card ≤ ∑ i : Fin M, eb i)
    (hb3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) + C1.card ≤
      ∑ i : Fin M, eb i)
    (hc1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - C0.sum) + (m1 - C1.sum))
    (hc2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - C1.sum) + (m2 - C2.sum))
    (hc3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - C2.sum) + (m0 - C0.sum))
    (hbc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)))
    (hbc2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - (C1.sum - C1.card)) + (m2 - (C2.sum - C2.card)))
    (hbc3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)))
    (hd : d = t + p + q + (∑ i, ∑ j, dg i j) +
      (∑ i : Fin M, (b_fn i).ds) + (∑ j : Fin M, (c_fn j).ds)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate ((∑ i, ∑ j, dg i j) +
          (∑ i : Fin M, (b_fn i).ds) + (∑ j : Fin M, (c_fn j).ds)) 1 ∧
      fullCycleType y =
        (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) +
        Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 +
        ((∑ i : Fin M, (b_fn i).bExt) + (∑ j : Fin M, (c_fn j).bExt)) ∧
      fullCycleType z =
        (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 +
        ((∑ i : Fin M, (b_fn i).cExt) + (∑ j : Fin M, (c_fn j).cExt)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hM
  rcases thetaWB_facesState hl₁ hl₂ hl₃ with
    ⟨adj, hdiag, h00, hp1, hp2, hp3, hm1, hm2, hm3, hth⟩
  have hadj_imp : ∀ i j : Fin (l₁ + l₂ + l₃ - 2), s5ThetaAdj l₁ l₂ l₃ (l₁ + l₂ + l₃ - 2) i j → adj i j := by
    intro i j h
    rcases h with ⟨hi1, rfl⟩ | ⟨hl, hi0, hj0⟩ | ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ |
      ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ | ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ |
      ⟨m, hm, hi, hj⟩ | ⟨m, hm, hi, hj⟩ | ⟨m, hm, hi, hj⟩
    · exact hdiag i hi1
    · convert h00 hl using 1 <;> ext <;> omega
    · convert (hp1 hl).1 using 1 <;> ext <;> omega
    · convert (hp1 hl).2 using 1 <;> ext <;> omega
    · convert (hp2 hl).1 using 1 <;> ext <;> omega
    · convert (hp2 hl).2 using 1 <;> ext <;> omega
    · convert (hp3 hl).1 using 1 <;> ext <;> omega
    · convert (hp3 hl).2 using 1 <;> ext <;> omega
    · convert hm1 m hm using 1 <;> ext <;> omega
    · convert hm2 m hm using 1 <;> ext <;> omega
    · convert hm3 m hm using 1 <;> ext <;> omega
  have h1 := facesState_add_digons_mat hth dg (fun i j hp => hadj_imp i j (hdg i j hp))
  have hw_v : ∀ i, ∀ op ∈ wOps i, op.1.isW = true ∧ s5OpValid op.1 ∧
      (i.val = 0 ∨ (i.val < l₁ ∧ (op.2.val = 0 ∨ op.2.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (op.2.val = 1 ∨ op.2.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (op.2.val = 2 ∨ op.2.val = 0))) := by
    intro i op hop
    have hmem : op.1 ∈ (b_fn i).ops := by
      rw [← hw_ops i]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    have hv := (s5OpsValid_iff true _).mp (hb_val i).2 op.1 hmem
    exact ⟨hv.1, hv.2, hw_t i op hop⟩
  have hc_v : ∀ j, ∀ op ∈ cOps j, op.1.isW = false ∧ s5OpValid op.1 ∧
      (j.val = 0 ∨ (j.val < l₁ ∧ (op.2.val = 0 ∨ op.2.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (op.2.val = 1 ∨ op.2.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (op.2.val = 2 ∨ op.2.val = 0))) := by
    intro j op hop
    have hmem : op.1 ∈ (c_fn j).ops := by
      rw [← hc_ops j]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    have hv := (s5OpsValid_iff false _).mp (hc_val j).2 op.1 hmem
    exact ⟨hv.1, hv.2, hc_t j op hop⟩
  have h2 := facesState_apply_s5W_all wOps h1 hw_v
  have h3 := facesState_apply_s5C_all cOps h2 hc_v
  let F0' := (l₁ + l₃ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
  let F1' := (l₁ + l₂ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
  let F2' := (l₂ + l₃ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
  have hF_vec : (fun r : Fin 3 =>
      (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] r +
        ∑ i, ((wOps i).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) +
      ∑ j, ((cOps j).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) = ![F0', F1', F2'] := by
    funext r; fin_cases r <;> rfl
  have h3' := facesState_congr rfl hF_vec rfl rfl
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h3
  rcases thetaWB_hall3_collapse (F0 := F0') (F1 := F1') (F2 := F2') (m0 := m0) (m1 := m1) (m2 := m2)
    (c1 := c1) hl₁ hl₂ hl₃ rfl h3' hC0pos hC1pos hC2pos hS0 hS1 hS2 hsum_b hsum_c
    hb1 hb2 hb3 hc1 hc2 hc3 hbc1 hbc2 hbc3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  -- Compute exact `d` sum via `s5Op_dF_add_ds_and_list` and `s5Placed_df_sum3`!
  have hwd : ∀ i, s5OpsDF ((wOps i).map Prod.fst) + s5OpsDS ((wOps i).map Prod.fst) =
      s5OpsDAdd ((wOps i).map Prod.fst) := fun i => by
    rw [hw_ops i]
    exact (s5Op_dF_add_ds_and_list (s5OpsNodes (b_fn i).ops)).2 true _ le_rfl (hb_val i).2
  have hcd : ∀ j, s5OpsDF ((cOps j).map Prod.fst) + s5OpsDS ((cOps j).map Prod.fst) =
      s5OpsDAdd ((cOps j).map Prod.fst) := fun j => by
    rw [hc_ops j]
    exact (s5Op_dF_add_ds_and_list (s5OpsNodes (c_fn j).ops)).2 false _ le_rfl (hc_val j).2
  have hwf_sum : (∑ i, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ i, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ i, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
      ∑ i, s5OpsDF ((wOps i).map Prod.fst) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => s5Placed_df_sum3 (wOps i))
  have hcf_sum : (∑ j, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
      ∑ j, s5OpsDF ((cOps j).map Prod.fst) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => s5Placed_df_sum3 (cOps j))
  have hwd_sum : (∑ i, s5OpsDF ((wOps i).map Prod.fst)) + (∑ i, s5OpsDS ((wOps i).map Prod.fst)) =
      ∑ i, s5OpsDAdd ((wOps i).map Prod.fst) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => hwd i)
  have hcd_sum : (∑ j, s5OpsDF ((cOps j).map Prod.fst)) + (∑ j, s5OpsDS ((cOps j).map Prod.fst)) =
      ∑ j, s5OpsDAdd ((cOps j).map Prod.fst) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hcd j)
  have hds_w : (∑ i, s5OpsDS ((wOps i).map Prod.fst)) = ∑ i, (b_fn i).ds :=
    Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
  have hds_c : (∑ j, s5OpsDS ((cOps j).map Prod.fst)) = ∑ j, (c_fn j).ds :=
    Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
  have hd_eq : 2 * (l₁ + l₂ + l₃ - 2) + 1 + (∑ i, ∑ j, dg i j) +
      (∑ i, s5OpsDAdd ((wOps i).map Prod.fst)) +
      (∑ j, s5OpsDAdd ((cOps j).map Prod.fst)) + m0 + m1 + m2 = d := by
    clear * - hd hF0 hF1 hF2 hwf_sum hcf_sum hwd_sum hcd_sum hds_w hds_c hl₁ hl₂ hl₃
    omega
  refine realizable_cast hd_eq ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hds_w, hds_c]
    have hs' : 0 + (∑ i, ∑ j, dg i j) + (∑ i, (b_fn i).ds) + (∑ j, (c_fn j).ds) =
        (∑ i, ∑ j, dg i j) + (∑ i, (b_fn i).ds) + (∑ j, (c_fn j).ds) := by omega
    rw [hs', hF0, hF1, hF2]
  · rw [hfy]
    have hbw_fn : (fun i : Fin (l₁ + l₂ + l₃ - 2) =>
        (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + s5OpsDBW ((wOps i).map Prod.fst) + eb i) =
        (fun i => (b_fn i).deg + (b_fn i).dbw) := by
      funext i; rw [hw_ops i]; have := hbw_eq i; dsimp only [S5Item.dbw]; omega
    have hbext_eq : (0 : Multiset ℕ) + (∑ i, s5OpsBExt ((wOps i).map Prod.fst)) +
        (∑ j, s5OpsBExt ((cOps j).map Prod.fst)) =
        (∑ i, (b_fn i).bExt) + (∑ j, (c_fn j).bExt) := by
      rw [zero_add]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
      · exact Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
    rw [hbw_fn, hbext_eq]
  · rw [hfz]
    have hbc_fn : (fun j : Fin (l₁ + l₂ + l₃ - 2) =>
        (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + s5OpsDBC ((cOps j).map Prod.fst) + ec j) =
        (fun j => (c_fn j).deg + (c_fn j).dbc) := by
      funext j; rw [hc_ops j]; have := hbc_eq j; dsimp only [S5Item.dbc]; omega
    have hcext_eq : (0 : Multiset ℕ) + (∑ i, s5OpsCExt ((wOps i).map Prod.fst)) +
        (∑ j, s5OpsCExt ((cOps j).map Prod.fst)) =
        (∑ i, (b_fn i).cExt) + (∑ j, (c_fn j).cExt) := by
      rw [zero_add]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
      · exact Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
    rw [hbc_fn, hcext_eq]

private lemma s5_place_ops_2 (ops : List S5Op) {f_pref f_alt : Fin 3} (hne : f_pref ≠ f_alt)
    {D_max : ℕ} (hD1 : 1 ≤ D_max) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {cap_pref cap_alt : ℕ},
      (ops.map s5OpDF).sum + (D_max - 1) ≤ cap_pref + cap_alt →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (∀ p ∈ placed, p.2 = f_pref ∨ p.2 = f_alt) ∧
        (placed.map (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum ≤ cap_pref ∧
        (placed.map (fun p => if p.2 = f_alt then s5OpDF p.1 else 0)).sum ≤ cap_alt ∧
        ((placed.map (fun p => if p.2 = f_alt then s5OpDF p.1 else 0)).sum = 0 ∨
          cap_pref ≤ (placed.map (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum + (D_max - 1)) := by
  induction ops with
  | nil =>
    intro cap_pref cap_alt _
    exact ⟨[], rfl, by simp, by simp, by simp, Or.inl (by simp)⟩
  | cons op r ih =>
    intro cap_pref cap_alt hcap
    have hop_le : s5OpDF op ≤ D_max := hbd op (by simp)
    have hr_bd : ∀ z ∈ r, s5OpDF z ≤ D_max := fun z hz => hbd z (by simp [hz])
    simp only [List.map_cons, List.sum_cons] at hcap
    by_cases hfit : s5OpDF op ≤ cap_pref
    · rcases ih hr_bd (cap_pref := cap_pref - s5OpDF op) (cap_alt := cap_alt) (by omega) with
        ⟨pl, hmap, hfaces, h1, h2, hsat⟩
      refine ⟨(op, f_pref) :: pl, by simp [hmap], ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact Or.inl rfl
        · exact hfaces p hm
      · simp only [List.map_cons, List.sum_cons, if_true]; omega
      · simp only [List.map_cons, List.sum_cons, if_neg hne, zero_add]; exact h2
      · rcases hsat with h0 | hfull
        · left; simp only [List.map_cons, List.sum_cons, if_neg hne, zero_add]; exact h0
        · right; simp only [List.map_cons, List.sum_cons, if_true]; omega
    · -- `cap_pref < s5OpDF op ≤ D_max`: all of `op :: r` fits in `f_alt`!
      have h0 : ((op :: r).map (fun z => (z, f_alt)) |>.map
          (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum = 0 := by
        rw [List.map_map]
        have hne' : f_alt ≠ f_pref := hne.symm
        have : ∀ L : List S5Op, (L.map (fun z => if f_alt = f_pref then s5OpDF z else 0)).sum = 0 := by
          intro L; induction L with | nil => simp | cons _ _ _ => simp [hne']
        exact this (op :: r)
      refine ⟨(op :: r).map (fun z => (z, f_alt)), by rw [List.map_map]; simp [Function.comp_def], ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨z, _, rfl⟩; exact Or.inr rfl
      · rw [h0]; exact Nat.zero_le _
      · rw [List.map_map]; simp only [Function.comp_def, if_true]
        change s5OpDF op + (r.map s5OpDF).sum ≤ cap_alt; omega
      · right; rw [h0]; omega

private lemma s5_perm_of_map_perm {α β : Type*} (f : α → β) :
    ∀ {L : List α} {M : List β}, (L.map f).Perm M → ∃ Q : List α, Q.Perm L ∧ Q.map f = M := by
  intro L M h
  induction M generalizing L with
  | nil =>
    have hL : L = [] := List.map_eq_nil_iff.mp (List.Perm.nil_eq h.symm).symm
    exact ⟨[], hL ▸ List.Perm.refl _, rfl⟩
  | cons b R ih =>
    have hb : b ∈ L.map f := h.symm.subset (by simp)
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    rcases List.append_of_mem ha with ⟨l1, l2, rfl⟩
    have hperm_a : (l1 ++ a :: l2).Perm (a :: (l1 ++ l2)) := by
      have h1 := (List.perm_append_comm (l₁ := l1) (l₂ := [a])).append_right l2
      simp only [List.append_assoc, List.singleton_append] at h1
      exact h1
    have hmap_a : ((l1 ++ a :: l2).map f).Perm (f a :: (l1 ++ l2).map f) := hperm_a.map f
    have hR : ((l1 ++ l2).map f).Perm R := (List.perm_cons (f a)).mp (hmap_a.symm.trans h)
    rcases ih hR with ⟨Q', hQ'_perm, hQ'_map⟩
    exact ⟨a :: Q', (hQ'_perm.cons a).trans hperm_a.symm, by simp [hQ'_map]⟩

private lemma s5_fin_sum_split_3 {M l₁ : ℕ} (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (f : Fin M → ℕ) :
    f ⟨0, by clear * - hM3; omega⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), f i) = ∑ i : Fin M, f i := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁))
      (Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; clear * - h1 h2; omega
  have hunion : ({⟨0, by clear * - hM3; omega⟩} : Finset (Fin M)) ∪
      (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁) ∪
       Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right
      by_cases h1 : i.val < l₁
      · left; clear * - h0 h1; omega
      · right; clear * - h1; omega
  have hdisj0 : Disjoint ({⟨0, by clear * - hM3; omega⟩} : Finset (Fin M))
      (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁) ∪
       Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val)) := by
    rw [Finset.disjoint_singleton_left]; simp; clear * - hl1; omega
  conv_rhs => rw [← hunion]
  rw [Finset.sum_union hdisj0, Finset.sum_singleton, Finset.sum_union hdisj, add_assoc]

private lemma s5_originB_recomb {M : ℕ} (fn : Fin M → S5Item) (L : List S5Item)
    (hperm : (List.ofFn fn : Multiset S5Item) = (L : Multiset S5Item)) :
    (List.ofFn (fun i : Fin M => (fn i).deg + (fn i).dbw) : Multiset ℕ) = s5ItemsWMs L ∧
    (List.ofFn (fun i : Fin M => (fn i).deg + (fn i).dbc) : Multiset ℕ) = s5ItemsCMs L ∧
    (∑ i : Fin M, (fn i).bExt) = s5ItemsBExt L ∧
    (∑ i : Fin M, (fn i).cExt) = s5ItemsCExt L ∧
    (∑ i : Fin M, (fn i).ds) = s5ItemsDS L ∧
    (∑ i : Fin M, (fn i).deg) = (L.map S5Item.deg).sum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (Multiset.map (fun it : S5Item => it.deg + it.dbw)) hperm
    simp only [Multiset.map_coe, List.map_ofFn] at h; exact h
  · have h := congrArg (Multiset.map (fun it : S5Item => it.deg + it.dbc)) hperm
    simp only [Multiset.map_coe, List.map_ofFn] at h; exact h
  · have h := congrArg (fun m => (m.map S5Item.bExt).sum) hperm
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at h; exact h
  · have h := congrArg (fun m => (m.map S5Item.cExt).sum) hperm
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at h; exact h
  · have h := congrArg (fun m => (m.map S5Item.ds).sum) hperm
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at h; exact h
  · have h := congrArg (fun m => (m.map S5Item.deg).sum) hperm
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at h; exact h

private lemma s5_originB_pack_c {M l₁ l₃ C1_cap C3_cap : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl3 : 1 ≤ l₃) (hl13 : l₁ + l₃ = M + 1)
    (c_in : List S5Item) (hclen : c_in.length = M)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hec_d1 : ((c_in.tail.map (fun it => it.deg - 2)).drop (l₃ - 1)).sum ≤ C1_cap)
    (hec_d3 : ((c_in.tail.map (fun it => it.deg - 2)).drop (l₁ - 1)).sum ≤ C3_cap)
    (hC13_sum : (c_in.tail.map (fun it => it.deg - 2)).sum +
      (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1) ≤ C1_cap + C3_cap + 1) :
    ∃ c_fn : Fin M → S5Item,
      (List.ofFn c_fn : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      (∀ j : Fin M, (c_fn j).valid false ∧ (c_fn j).ops = []) ∧
      (∀ j : Fin M, j.val = 0 → c_fn j = c_in[0]'(by clear * - hM3 hclen; omega)) ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁),
        ((c_fn j).deg - (if j.val = 0 then 3 else 2))) ≤ C1_cap ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val),
        ((c_fn j).deg - (if j.val = 0 then 3 else 2))) ≤ C3_cap ∧
      (∑ j : Fin M, ((c_fn j).deg - (if j.val = 0 then 3 else 2))) =
        ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) +
        (c_in.tail.map (fun it => it.deg - 2)).sum := by
  let ec_int := c_in.tail.map (fun it => it.deg - 2)
  let ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3
  have hec_len : ec_int.length = (l₁ - 1) + (l₃ - 1) := by
    dsimp only [ec_int]; simp only [List.length_map, List.length_tail, hclen]
    clear * - hl1 hl3 hl13; omega
  have hc_cons : c_in = c_in[0]'(by clear * - hM3 hclen; omega) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hec_dom : ∀ x ∈ ec_int, x ≤ ec0 + 1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    rw [hc_cons] at hcpw
    have hge := (List.pairwise_cons.mp hcpw).1 it hit
    dsimp only [ec0]; clear * - hge hc0; omega
  rcases list_2bin_pack_ivt ec_int hec_len hec_dom hec_d1 hec_d3 hC13_sum with
    ⟨Lc1, Lc3, hLc1_len, hLc3_len, hLc_ms, hLc1_sum, hLc3_sum⟩
  have hperm_c : (Lc1 ++ Lc3).Perm (c_in.tail.map (fun it => it.deg - 2)) :=
    Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add, ec_int] using hLc_ms)
  rcases s5_perm_of_map_perm _ hperm_c.symm with ⟨Qc, hQc_perm, hQc_map⟩
  have hQc_len : Qc.length = M - 1 := by rw [hQc_perm.length_eq, List.length_tail, hclen]
  let c_fn : Fin M → S5Item := fun j =>
    if hj : j.val = 0 then c_in[0]'(by clear * - hM3 hclen; omega)
    else Qc[j.val - 1]'(by have hjlt := j.isLt; clear * - hj hjlt hQc_len; omega)
  have hc_perm : (List.ofFn c_fn : Multiset S5Item) = (c_in : Multiset S5Item) := by
    have h1 : List.ofFn c_fn = c_in[0]'(by clear * - hM3 hclen; omega) :: Qc := by
      apply List.ext_getElem (by simp only [List.length_ofFn, List.length_cons, hQc_len]; clear * - hM3; omega)
      intro i hi1 hi2
      simp only [List.getElem_ofFn, c_fn]
      cases i with
      | zero => simp
      | succ k => simp
    rw [h1]
    conv_rhs => rw [hc_cons]
    exact congrArg (c_in[0]'(by clear * - hM3 hclen; omega) ::ₘ ·) (Multiset.coe_eq_coe.mpr hQc_perm)
  have hcfn_val : ∀ j : Fin M, (c_fn j).valid false ∧ (c_fn j).ops = [] := fun j =>
    hc_all (c_fn j) (Multiset.mem_coe.mp (hc_perm ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  let ec : Fin M → ℕ := fun j => (c_fn j).deg - (if j.val = 0 then 3 else 2)
  have hec_f1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) = Lc1.sum := by
    have hmap1 : (Qc.take (l₁ - 1)).map (fun it => it.deg - 2) = Lc1 :=
      calc (Qc.take (l₁ - 1)).map (fun it => it.deg - 2)
          = (Qc.map (fun it => it.deg - 2)).take (l₁ - 1) := List.map_take ..
        _ = (Lc1 ++ Lc3).take (l₁ - 1) := by rw [hQc_map]
        _ = Lc1 := List.take_left' hLc1_len
    rw [← hmap1]
    have haux : ∀ k (hk : k ≤ M - 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < k + 1), ec j) =
        ((Qc.take k).map (fun it => it.deg - 2)).sum := by
      intro k; induction k with
      | zero =>
        intro _
        have hmt : Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < 0 + 1) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [hmt]; simp
      | succ m ihm =>
        intro hm
        have hf : Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < m + 2) =
            insert ⟨m + 1, by clear * - hm hM3; omega⟩
              (Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < m + 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hf, Finset.sum_insert (by simp), ihm (by clear * - hm; omega)]
        rw [List.take_succ_eq_append_getElem (by clear * - hm hQc_len; omega),
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, add_comm]
        congr 1
    simpa [show l₁ - 1 + 1 = l₁ by clear * - hl1; omega] using haux (l₁ - 1) (by clear * - hl1 hl3 hl13; omega)
  have htot_ec : (∑ j : Fin M, ec j) = ec0 + ec_int.sum := by
    have hdeg_sum := (s5_originB_recomb c_fn c_in hc_perm).2.2.2.2.2
    have h1 : (∑ j : Fin M, ((if j.val = 0 then 3 else 2) + ec j)) = (c_in.map S5Item.deg).sum := by
      rw [← hdeg_sum]; apply Finset.sum_congr rfl; intro j _; dsimp only [ec]
      split_ifs with hj
      · have : c_fn j = c_in[0]'(by clear * - hM3 hclen; omega) := by simp [c_fn, hj]
        rw [this]; clear * - hc0; omega
      · have hge2 := (hcfn_val j).1.1; clear * - hge2; omega
    have hbase : (∑ j : Fin M, (if j.val = 0 then (3 : ℕ) else 2)) = 2 * M + 1 := by
      have hsp : (∑ j : Fin M, (if j.val = 0 then (3 : ℕ) else 2)) =
          (∑ j : Fin M, (if j = ⟨0, by clear * - hM3; omega⟩ then (1 : ℕ) else 0)) + ∑ _j : Fin M, (2 : ℕ) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; simp [Fin.ext_iff]; split_ifs <;> omega
      rw [hsp, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]; clear * - hM3; omega
    rw [Finset.sum_add_distrib, hbase] at h1
    have h3 : (c_in.map S5Item.deg).sum = (2 * M + 1) + ec0 + ec_int.sum := by
      have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) →
          (L.map S5Item.deg).sum = 2 * L.length + (L.map (fun it => it.deg - 2)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1' := h a (by simp); have h2' := ih (fun z hz => h z (by simp [hz])); clear * - h1' h2'; omega
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
      have htl := haux c_in.tail (fun it hit => (hc_all it (by rw [hc_cons]; simp [hit])).1.1)
      have htl_len : c_in.tail.length = M - 1 := by rw [List.length_tail, hclen]
      dsimp only [ec_int, ec0]; clear * - htl htl_len hc0 hM3; omega
    clear * - h1 h3; omega
  have hec_f3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val), ec j) = Lc3.sum := by
    have hec_split := s5_fin_sum_split_3 hM3 hl1 ec
    have hec0_eq : ec ⟨0, by clear * - hM3; omega⟩ = ec0 := by simp [ec, c_fn, ec0]
    have hL_sum : Lc1.sum + Lc3.sum = ec_int.sum := by
      have := congrArg Multiset.sum hLc_ms; simpa using this
    clear * - hec_split hec0_eq hec_f1 htot_ec hL_sum; omega
  refine ⟨c_fn, hc_perm, hcfn_val, fun j hj => by simp [c_fn, hj],
    by rw [hec_f1]; exact hLc1_sum, by rw [hec_f3]; exact hLc3_sum, htot_ec⟩

private lemma s5_originB_core_finish {d M p q t b₁ c₁ l₁ l₃ m0 m1 m2 : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl3 : 1 ≤ l₃) (hl13 : l₁ + l₃ = M + 1)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hco_ge2 : ∀ y ∈ co, 2 ≤ y) (hc1 : 1 ≤ c₁)
    (b_fn : Fin M → S5Item)
    (hb_perm : (List.ofFn b_fn : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb0_ge3 : 3 ≤ (b_fn ⟨0, by clear * - hM3; omega⟩).deg)
    (wOps : Fin M → List (S5Op × Fin 3))
    (hw_ops : ∀ i, (wOps i).map Prod.fst = (b_fn i).ops)
    (hw_t : ∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ 1 i op.2)
    (hF0 : M + (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : l₁ + (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : l₃ + (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (C0 C1 C2 : Multiset ℕ)
    (hC_ms : C0 + C1 + C2 = (co : Multiset ℕ))
    (hS0 : C0.sum ≤ m0) (hS1 : C1.sum ≤ m1) (hS2 : C2.sum ≤ m2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_m : m0 + m1 + m2 = b₁ + c₁ + co.length)
    (heb1_k2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁),
        ((b_fn i).deg - 2)) + C2.card ≤ co.length + c₁)
    (heb3_k1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val),
        ((b_fn i).deg - 2)) + C1.card ≤ co.length + c₁)
    (heb1_M : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁),
        ((b_fn i).deg - 2)) ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)))
    (heb3_M : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val),
        ((b_fn i).deg - 2)) ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)))
    (hec_d1 : ((c_in.tail.map (fun it => it.deg - 2)).drop (l₃ - 1)).sum ≤
      min ((m0 - C0.sum) + (m1 - C1.sum))
        ((m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), ((b_fn i).deg - 2))))
    (hec_d3 : ((c_in.tail.map (fun it => it.deg - 2)).drop (l₁ - 1)).sum ≤
      min ((m2 - C2.sum) + (m0 - C0.sum))
        ((m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), ((b_fn i).deg - 2))))
    (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hblen
  have hCpos := s3_s0_Cpos_of hco_ge2 hC_ms
  have hC_card : C0.card + C1.card + C2.card = co.length := by
    have := congrArg Multiset.card hC_ms; simpa using this
  have hC_sum : C0.sum + C1.sum + C2.sum = co.sum := by
    have := congrArg Multiset.sum hC_ms; simpa using this
  have hCk_le : C0.card ≤ C0.sum ∧ C1.card ≤ C1.sum ∧ C2.card ≤ C2.sum := by
    have haux : ∀ S : Multiset ℕ, (∀ y ∈ S, 1 ≤ y) → S.card ≤ S.sum := by
      intro S; induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro h; simp only [Multiset.card_cons, Multiset.sum_cons]
        have h1' := h a (Multiset.mem_cons_self _ _)
        have h2' := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)); clear * - h1' h2'; omega
    exact ⟨haux C0 hCpos.1, haux C1 hCpos.2.1, haux C2 hCpos.2.2⟩
  let eb : Fin M → ℕ := fun i => (b_fn i).deg - (if i.val = 0 then 3 else 2)
  have hbfn_val : ∀ i : Fin M, (b_fn i).valid true := fun i =>
    hb_all (b_fn i) (Multiset.mem_coe.mp (hb_perm ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hrecomb_b := s5_originB_recomb b_fn b_cur hb_perm
  have hsum_eb : (∑ i : Fin M, eb i) = co.length + c₁ := by
    have h1 : (∑ i : Fin M, ((if i.val = 0 then 3 else 2) + eb i)) = ∑ i : Fin M, (b_fn i).deg := by
      apply Finset.sum_congr rfl; intro i _; dsimp only [eb]
      split_ifs with hi
      · have h0 : i = ⟨0, by clear * - hM3; omega⟩ := Fin.ext hi
        rw [h0]; clear * - hb0_ge3; omega
      · have hge2 := (hbfn_val i).1; clear * - hge2; omega
    have hbase : (∑ i : Fin M, (if i.val = 0 then (3 : ℕ) else 2)) = 2 * M + 1 := by
      have hsp : (∑ i : Fin M, (if i.val = 0 then (3 : ℕ) else 2)) =
          (∑ i : Fin M, (if i = ⟨0, by clear * - hM3; omega⟩ then (1 : ℕ) else 0)) + ∑ _i : Fin M, (2 : ℕ) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp [Fin.ext_iff]; split_ifs <;> omega
      rw [hsp, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]; clear * - hM3; omega
    rw [Finset.sum_add_distrib, hbase, hrecomb_b.2.2.2.2.2] at h1
    clear * - h1 hsum1; omega
  have heb_f1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), ((b_fn i).deg - 2) := by
    apply Finset.sum_congr rfl; intro i hi
    have hlt := (Finset.mem_filter.mp hi).2; dsimp only [eb]; rw [if_neg (by clear * - hlt; omega)]
  have heb_f3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), eb i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), ((b_fn i).deg - 2) := by
    apply Finset.sum_congr rfl; intro i hi
    have hge := (Finset.mem_filter.mp hi).2; dsimp only [eb]; rw [if_neg (by clear * - hge hl1; omega)]
  have heb_sum_split := s5_fin_sum_split_3 hM3 hl1 eb
  have hec_sum : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) +
      (c_in.tail.map (fun it => it.deg - 2)).sum + c₁ =
      (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum) := by
    have hc_cons : c_in = c_in[0]'(by clear * - hM3 hclen; omega) :: c_in.tail := by
      cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
    have h1 : (c_in.map S5Item.deg).sum = (2 * M + 1) +
        ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + (c_in.tail.map (fun it => it.deg - 2)).sum := by
      have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) →
          (L.map S5Item.deg).sum = 2 * L.length + (L.map (fun it => it.deg - 2)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1' := h a (by simp); have h2' := ih (fun z hz => h z (by simp [hz])); clear * - h1' h2'; omega
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
      have htl := haux c_in.tail (fun it hit => (hc_all it (by rw [hc_cons]; simp [hit])).1.1)
      have htl_len : c_in.tail.length = M - 1 := by rw [List.length_tail, hclen]
      clear * - htl htl_len hc0 hM3; omega
    clear * - h1 hsum1 hsum2 hsum_m hC_sum hS0 hS1 hS2; omega
  let C1_cap := min ((m0 - C0.sum) + (m1 - C1.sum))
    ((m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), ((b_fn i).deg - 2)))
  let C3_cap := min ((m2 - C2.sum) + (m0 - C0.sum))
    ((m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), ((b_fn i).deg - 2)))
  have hC13_sum : (c_in.tail.map (fun it => it.deg - 2)).sum +
      (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1) ≤ C1_cap + C3_cap + 1 := by
    dsimp only [C1_cap, C3_cap]
    rw [← heb_f1, ← heb_f3]
    have h1 := heb1_k2; have h2 := heb3_k1
    rw [← heb_f1] at h1; rw [← heb_f3] at h2
    have h3 := heb1_M; have h4 := heb3_M
    rw [← heb_f1] at h3; rw [← heb_f3] at h4
    rcases min_cases ((m0 - C0.sum) + (m1 - C1.sum))
      ((m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) with
      ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
    rcases min_cases ((m2 - C2.sum) + (m0 - C0.sum))
      ((m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), eb i) with
      ⟨hm3, _⟩ | ⟨hm3, _⟩ <;>
    (rw [hm1, hm3]; clear * - hec_sum hsum_eb heb_sum_split h1 h2 h3 h4 hC_card hS0 hS1 hS2 hCk_le hc1; omega)
  rcases s5_originB_pack_c hM3 hl1 hl3 hl13 c_in hclen hc_all hcpw hc0 hec_d1 hec_d3 hC13_sum with
    ⟨c_fn, hc_perm, hcfn_val, hc0_fn, hec_f1_le, hec_f3_le, htot_ec⟩
  let ec : Fin M → ℕ := fun j => (c_fn j).deg - (if j.val = 0 then 3 else 2)
  have hds_c_eq : (∑ j : Fin M, (c_fn j).ds) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp [S5Item.ds, (hcfn_val j).2, s5OpsDS]
  have hfilt_eq : Finset.univ.filter (fun i : Fin M => l₁ + 1 - 1 ≤ i.val) =
      Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel]
  have hfilt_empty : Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + 1 - 1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  have hfin := s5_thetaWB_finish (d := d) (l₁ := l₁) (l₂ := 1) (l₃ := l₃) (M := M)
    (p := p) (q := q) (t := t) (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
    hl1 le_rfl hl3 (by clear * - hl13 hl1 hl3; omega) b_fn c_fn hbfn_val (fun j => (hcfn_val j).1)
    (fun _ _ => 0) (fun _ _ h => by simp at h) eb ec
    (fun i => by
      dsimp only [eb]; simp only [Finset.sum_const_zero, add_zero]
      split_ifs with hi
      · have h0 : i = ⟨0, by clear * - hM3; omega⟩ := Fin.ext hi
        rw [h0]; clear * - hb0_ge3; omega
      · have hge2 := (hbfn_val i).1; clear * - hge2; omega)
    (fun j => by
      dsimp only [ec]; simp only [Finset.sum_const_zero, add_zero]
      split_ifs with hj
      · rw [hc0_fn j hj]; clear * - hc0; omega
      · have hge2 := (hcfn_val j).1.1; clear * - hge2; omega)
    wOps (fun _ => []) hw_ops (fun j => ((hcfn_val j).2).symm) hw_t (fun _ _ h => by simp at h)
    hCpos.1 hCpos.2.1 hCpos.2.2 hS0 hS1 hS2
    (by simpa [show l₁ + l₃ - 1 = M by clear * - hl13; omega] using hF0)
    (by simpa [show l₁ + 1 - 1 = l₁ by omega] using hF1)
    (by simpa [show 1 + l₃ - 1 = l₃ by omega] using hF2)
    (by rw [hsum_eb, hC_card])
    (by rw [htot_ec]; exact hec_sum)
    (by rw [heb_f1, hsum_eb]; exact heb1_k2)
    (by rw [hfilt_empty]; simp only [Finset.sum_empty, zero_add, hsum_eb, ← hC_card]; omega)
    (by rw [hfilt_eq, heb_f3, hsum_eb]; exact heb3_k1)
    (le_trans hec_f1_le (min_le_left _ _))
    (by rw [hfilt_empty]; simp)
    (by rw [hfilt_eq]; exact le_trans hec_f3_le (min_le_left _ _))
    (by
      rw [heb_f1]
      have h1 := le_trans hec_f1_le (min_le_right _ _)
      dsimp only [ec]; clear * - h1 heb1_M; omega)
    (by rw [hfilt_empty]; simp)
    (by
      rw [hfilt_eq, heb_f3]
      have h1 := le_trans hec_f3_le (min_le_right _ _)
      dsimp only [ec]; clear * - h1 heb3_M; omega)
    (by simp only [Finset.sum_const_zero, add_zero, hrecomb_b.2.2.2.2.1, hds_c_eq]; clear * - hd; omega)
  rcases hfin with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hrep_b : (m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c₁ = b₁ := by
    clear * - hsum_m hC_card hS0 hS1 hS2 hCk_le hc1; omega
  have hrecomb_c := s5_originB_recomb c_fn c_in hc_perm
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · simpa [Finset.sum_const_zero, hrecomb_b.2.2.2.2.1, hds_c_eq] using hfx
  · rw [hfy, hrep_b, hrecomb_b.1, hrecomb_b.2.2.1, hrecomb_c.2.2.1]; abel
  · rw [hfz, hC_ms, hrecomb_c.2.1, hrecomb_b.2.2.2.1, hrecomb_c.2.2.2.1]; abel

private lemma s5_unflatten_ops :
    ∀ (items : List S5Item) (placed : List (S5Op × Fin 3)),
      placed.map Prod.fst = (items.map S5Item.ops).flatten →
      ∃ per : List (List (S5Op × Fin 3)),
        ∃ _hlen : per.length = items.length,
        (∀ i (hi : i < items.length),
          (per[i]'(by omega)).map Prod.fst = (items[i]'hi).ops) ∧
        per.flatten = placed := by
  intro items
  induction items with
  | nil =>
    intro placed hp
    have hnil : placed = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hp; simpa using this)
    subst hnil
    exact ⟨[], rfl, fun i hi => by simp at hi, rfl⟩
  | cons it rest ih =>
    intro placed hp
    simp only [List.map_cons, List.flatten_cons] at hp
    let k := it.ops.length
    have hplen : placed.length = k + (rest.map S5Item.ops).flatten.length := by
      have := congrArg List.length hp; simpa [k] using this
    let p1 := placed.take k
    let p2 := placed.drop k
    have hp1_map : p1.map Prod.fst = it.ops := by
      have h1 : (placed.map Prod.fst).take k = it.ops := by
        rw [hp, List.take_append_of_le_length (le_rfl), List.take_length]
      rw [← List.map_take] at h1; exact h1
    have hp2_map : p2.map Prod.fst = (rest.map S5Item.ops).flatten := by
      have h1 : (placed.map Prod.fst).drop k = (rest.map S5Item.ops).flatten := by
        rw [hp, List.drop_append_of_le_length (le_rfl), List.drop_length, List.nil_append]
      rw [← List.map_drop] at h1; exact h1
    rcases ih p2 hp2_map with ⟨per_r, hlen_r, hget_r, hflat_r⟩
    refine ⟨p1 :: per_r, by simp [hlen_r], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hp1_map
      | succ j => exact hget_r j (by simp at hi; omega)
    · simp only [List.flatten_cons, hflat_r, p1, p2, List.take_append_drop]

private lemma s5_unflatten_face_sum (per : List (List (S5Op × Fin 3))) (f : Fin 3) :
    (per.map (fun L => (L.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum)).sum =
      (per.flatten.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum := by
  induction per with
  | nil => simp
  | cons L r ih => simp [List.flatten_cons, List.map_append, List.sum_append, ih]

private lemma s5_flatten_ops_dF (items : List S5Item) :
    ((items.map S5Item.ops).flatten.map s5OpDF).sum = s5ItemsDF items := by
  induction items with
  | nil => simp [s5ItemsDF]
  | cons it r ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      List.sum_cons, s5ItemsDF, S5Item.dF]
    have h1 : (it.ops.map s5OpDF).sum = s5OpsDF it.ops := by
      clear ih; induction it.ops with
      | nil => simp [s5OpsDF]
      | cons op tl iho => simp [s5OpsDF, iho]
    rw [h1, ih]; rfl

private lemma s5InsertItem_lex_pw (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) L) :
    List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) (s5InsertItem x L) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons hd tl ih =>
    simp only [s5InsertItem]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact h
      · have hhd := (List.pairwise_cons.mp hpw).1 z hzr; omega
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (List.pairwise_cons.mp hpw).2⟩
      have hms := (s5InsertItem_props x tl (List.pairwise_cons.mp (hpw.imp (fun h' => by rcases h' with h' | ⟨h', _⟩ <;> omega))).2).2.1
      have hz' : z ∈ (x ::ₘ (tl : Multiset S5Item)) := by rw [← hms]; exact Multiset.mem_coe.mpr hz
      rcases Multiset.mem_cons.mp hz' with rfl | hzr
      · omega
      · exact (List.pairwise_cons.mp hpw).1 z (Multiset.mem_coe.mp hzr)

private lemma s5SortItems_lex_pw (L : List S5Item) :
    List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) (s5SortItems L) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x r ih => exact s5InsertItem_lex_pw x (s5SortItems r) ih

private lemma s5_pack_co_branch8 {co : List ℕ} {m0 m1 m2 c1 eb0 eb1 eb3 ec0 ec1 ec3 : ℕ}
    (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 2) (hc1 : 1 ≤ c1)
    (heb_sum : eb0 + eb1 + eb3 = co.length + c1)
    (hec_sum : ec0 + ec1 + ec3 + co.sum + c1 = m0 + m1 + m2)
    (hm12 : m1 ≤ m2 + 1) (hm21 : m2 ≤ m1 + 1)
    (hlen_le : co.length ≤ m1 / 2 + m2 / 2)
    (hec1 : ec1 ≤ ec0 + ec3 + (if m2 < m1 then 2 else 1) + m0 ∨ ec1 + m2 ≤ ec0 + ec1 + ec3 + c1)
    (hec3 : ec3 ≤ ec0 + ec1 + (if m1 < m2 then 2 else 1) + m0 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1)
    (hM1 : eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + (if m2 ≤ m1 then 1 else 0) + m0 ∨
      eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3))
    (hM3 : eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + (if m1 ≤ m2 then 1 else 0) + m0 ∨
      eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3))
    (hk1 : eb1 ≤ eb0 + eb3 + 1 ∨ eb1 + m2 / 2 ≤ co.length + c1)
    (hk3 : eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c1) :
    ∃ C0 C1 C2 : Multiset ℕ,
      C0 + C1 + C2 = (co : Multiset ℕ) ∧
      C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
      eb1 + C2.card ≤ co.length + c1 ∧
      eb3 + C1.card ≤ co.length + c1 ∧
      ec1 ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
      ec3 ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
      eb1 + ec1 ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
      eb3 + ec3 ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
  have hco_rep : (co : Multiset ℕ) = Multiset.replicate co.length 2 := by
    have haux : ∀ L : List ℕ, (∀ y ∈ L, 2 ≤ y ∧ y ≤ 2) → (L : Multiset ℕ) = Multiset.replicate L.length 2 := by
      intro L; induction L with | nil => intro _; simp | cons a r ih =>
        intro h; have ha : a = 2 := by have := h a (by simp); clear * - this; omega
        rw [← Multiset.cons_coe, ha, ih (fun z hz => h z (by simp [hz])), List.length_cons, Multiset.replicate_succ]
    exact haux co hco_bd
  have hco_sum : co.sum = 2 * co.length := by
    have h := congrArg Multiset.sum hco_rep; simpa [mul_comm] using h
  have hclose : ∀ k1 : ℕ, k1 ≤ co.length →
      2 * k1 ≤ m1 → 2 * (co.length - k1) ≤ m2 →
      eb1 + (co.length - k1) ≤ co.length + c1 → eb3 + k1 ≤ co.length + c1 →
      ec1 + 2 * k1 ≤ m0 + m1 → ec3 + 2 * (co.length - k1) ≤ m0 + m2 →
      eb1 + ec1 + k1 ≤ m0 + m1 → eb3 + ec3 + (co.length - k1) ≤ m0 + m2 →
      ∃ C0 C1 C2 : Multiset ℕ,
        C0 + C1 + C2 = (co : Multiset ℕ) ∧ C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
        eb1 + C2.card ≤ co.length + c1 ∧ eb3 + C1.card ≤ co.length + c1 ∧
        ec1 ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧ ec3 ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
        eb1 + ec1 ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
        eb3 + ec3 ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
    intro k1 hk_le h1m h2m h1k h3k h1e h3e h1M h3M
    refine ⟨0, Multiset.replicate k1 2, Multiset.replicate (co.length - k1) 2,
      by rw [zero_add, ← Multiset.replicate_add, hco_rep, Nat.add_sub_cancel' hk_le],
      by simp, by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - h1m; omega,
      by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - h2m; omega,
      by simpa using h1k, by simpa using h3k,
      by simp only [Multiset.sum_zero, Multiset.sum_replicate, smul_eq_mul, Nat.sub_zero]; clear * - h1m h1e; omega,
      by simp only [Multiset.sum_zero, Multiset.sum_replicate, smul_eq_mul, Nat.sub_zero]; clear * - h2m h3e; omega,
      by simp only [Multiset.sum_zero, Multiset.card_zero, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, Nat.sub_zero]; clear * - h1m h1M; omega,
      by simp only [Multiset.sum_zero, Multiset.card_zero, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, Nat.sub_zero]; clear * - h2m h3M; omega⟩
  let r := co.length / 2
  by_cases hev : co.length % 2 = 0
  · have hL : co.length = 2 * r := by dsimp only [r]; clear * - hev; omega
    have hsub : co.length - r = r := by clear * - hL; omega
    apply hclose r (by clear * - hL; omega)
      (by clear * - hL hlen_le hm21; omega)
      (by clear * - hL hsub hlen_le hm12; omega)
      (by rcases hk1 with h | h <;> (clear * - h hL hsub heb_sum hc1 hlen_le hm12; omega))
      (by rcases hk3 with h | h <;> (clear * - h hL heb_sum hc1 hlen_le hm21; omega))
    · rcases hec1 with h | h
      · clear * - h hL hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
      · clear * - h hL hec_sum hco_sum hlen_le hm12; omega
    · rcases hec3 with h | h
      · clear * - h hL hsub hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
      · clear * - h hL hsub hec_sum hco_sum hlen_le hm21; omega
    · rcases hM1 with h | h
      · clear * - h hL heb_sum hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
      · clear * - h hL heb_sum hec_sum hco_sum; omega
    · rcases hM3 with h | h
      · clear * - h hL hsub heb_sum hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
      · clear * - h hL hsub heb_sum hec_sum hco_sum; omega
  · have hL : co.length = 2 * r + 1 := by dsimp only [r]; clear * - hev; omega
    have hsub_lo : co.length - r = r + 1 := by clear * - hL; omega
    have hsub_hi : co.length - (r + 1) = r := by clear * - hL; omega
    by_cases hlo : 2 * (r + 1) ≤ m2 ∧ eb1 + (r + 1) ≤ co.length + c1 ∧
        ec3 + 2 * (r + 1) ≤ m0 + m2 ∧ eb3 + ec3 + (r + 1) ≤ m0 + m2
    · apply hclose r (by clear * - hL; omega)
        (by clear * - hL hlen_le hm21; omega) (by rw [hsub_lo]; exact hlo.1)
        (by rw [hsub_lo]; exact hlo.2.1)
        (by rcases hk3 with h | h <;> (clear * - h hL heb_sum hc1 hlen_le hm21; omega))
      · rcases hec1 with h | h
        · clear * - h hL hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
        · clear * - h hL hec_sum hco_sum hlo; omega
      · rw [hsub_lo]; exact hlo.2.2.1
      · rcases hM1 with h | h
        · clear * - h hL heb_sum hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
        · clear * - h hL heb_sum hec_sum hco_sum; omega
      · rw [hsub_lo]; exact hlo.2.2.2
    · have hfail : m2 < 2 * (r + 1) ∨ co.length + c1 < eb1 + (r + 1) ∨
          m0 + m2 < ec3 + 2 * (r + 1) ∨ m0 + m2 < eb3 + ec3 + (r + 1) := by
        clear * - hlo; omega
      have h2r_m1 : 2 * (r + 1) ≤ m1 := by
        rcases hfail with hf | hf | hf | hf
        · clear * - hf hL hlen_le hm12 hm21; omega
        · rcases hk1 with h | h
          · exfalso; clear * - hf h hL heb_sum hc1; omega
          · have hm2_lt : m2 < 2 * (r + 1) := by clear * - hf h hL; omega
            clear * - hm2_lt hL hlen_le hm12 hm21; omega
        · rcases hec3 with h | h
          · clear * - hf h hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · clear * - hf h hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; omega
        · rcases hM3 with h | h
          · clear * - hf h hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · clear * - hf h hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; omega
      have hk3_hi : eb3 + (r + 1) ≤ co.length + c1 := by
        rcases hk3 with h | h
        · clear * - h hL heb_sum hc1; omega
        · clear * - h h2r_m1; omega
      have he1_hi : ec1 + 2 * (r + 1) ≤ m0 + m1 := by
        rcases hec1 with h | h
        · rcases hfail with hf | hf | hf | hf
          · clear * - hf h hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hk1 with hk | hk
            · exfalso; clear * - hf hk hL heb_sum hc1; omega
            · have hm2_lt : m2 < 2 * (r + 1) := by clear * - hf hk hL; omega
              clear * - hm2_lt h hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hec3 with h3 | h3
            · clear * - hf h h3 hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h h3 <;> omega
            · clear * - hf h h3 hL hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hM3 with h3 | h3
            · rcases hk3 with hk | hk <;> (clear * - hf h h3 hk hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h h3 <;> omega)
            · clear * - hf h h3 hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
        · clear * - h hL hec_sum hco_sum hlen_le hm12; omega
      have hM1_hi : eb1 + ec1 + (r + 1) ≤ m0 + m1 := by
        rcases hM1 with h | h
        · rcases hfail with hf | hf | hf | hf
          · clear * - hf h hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hk1 with hk | hk
            · exfalso; clear * - hf hk hL heb_sum hc1; omega
            · have hm2_lt : m2 < 2 * (r + 1) := by clear * - hf hk hL; omega
              clear * - hm2_lt h hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hec3 with h3 | h3
            · rcases hk1 with hk | hk <;> (clear * - hf h h3 hk hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h h3 <;> omega)
            · clear * - hf h h3 hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
          · rcases hM3 with h3 | h3
            · clear * - hf h h3 hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h h3 <;> omega
            · clear * - hf h h3 hL heb_sum hec_sum hco_sum hm12 hm21 hc1 hlen_le; split_ifs at h <;> omega
        · clear * - h hL heb_sum hec_sum hco_sum; omega
      apply hclose (r + 1) (by clear * - hL; omega) h2r_m1 (by rw [hsub_hi]; clear * - hL hlen_le hm12; omega)
        (by rw [hsub_hi]; rcases hk1 with h | h <;> (clear * - h hL heb_sum hc1 hlen_le hm12; omega))
        hk3_hi he1_hi
      · rw [hsub_hi]; rcases hec3 with h | h
        · clear * - h hL hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
        · clear * - h hL hec_sum hco_sum h2r_m1; omega
      · exact hM1_hi
      · rw [hsub_hi]; rcases hM3 with h | h
        · clear * - h hL heb_sum hec_sum hco_sum hm12 hm21 hc1; split_ifs at h <;> omega
        · clear * - h hL heb_sum hec_sum hco_sum; omega

private lemma s5_ec_adj_one_side {na nb ma mb co_len c1 eb0 eba ebb ec0 : ℕ}
    (hnb : 1 ≤ nb) (hco1 : 1 ≤ co_len) (hc1 : 1 ≤ c1)
    (heb_sum : eb0 + eba + ebb = co_len + c1)
    (ec_a ec_b : List ℕ) (hal : ec_a.length = na) (hbl : ec_b.length = nb)
    (hlea : ∀ x ∈ ec_a, x ≤ ec0 + 1)
    (htot1 : 1 ≤ ec0 + ec_a.sum + ec_b.sum)
    (hea : ec_a.sum ≤ ec0 + ec_b.sum + 1 ∨ ec_a.sum + mb ≤ ec0 + ec_a.sum + ec_b.sum + c1)
    (heb : ec_b.sum ≤ ec0 + ec_a.sum + 1 ∨ ec_b.sum + ma ≤ ec0 + ec_a.sum + ec_b.sum + c1)
    (hMa : eba + ec_a.sum ≤ eb0 + ec0 + ebb + ec_b.sum + 1 ∨
      eba + ec_a.sum + mb ≤ (co_len + c1) + (ec0 + ec_a.sum + ec_b.sum))
    (hMb : ebb + ec_b.sum ≤ eb0 + ec0 + eba + ec_a.sum + 1 ∨
      ebb + ec_b.sum + ma ≤ (co_len + c1) + (ec0 + ec_a.sum + ec_b.sum))
    (hMa_eb : eba + ec_a.sum = eb0 + ec0 + ebb + ec_b.sum + 1 →
      ¬ (eba + ec_a.sum + mb ≤ (co_len + c1) + (ec0 + ec_a.sum + ec_b.sum)) → eba ≤ eb0 + ebb + 1)
    (hbound : ec_a.sum + ec_b.sum < 2 * nb ∨ mb ≤ nb + 1) :
    ∃ ec_a' ec_b' : List ℕ,
      ec_a'.length = na ∧ ec_b'.length = nb ∧
      (ec_a' : Multiset ℕ) + (ec_b' : Multiset ℕ) = (ec_a : Multiset ℕ) + (ec_b : Multiset ℕ) ∧
      (ec_a'.sum ≤ ec0 + ec_b'.sum + 1 ∨ ec_a'.sum + mb ≤ ec0 + ec_a'.sum + ec_b'.sum + c1) ∧
      (ec_b'.sum ≤ ec0 + ec_a'.sum + 2 ∨ ec_b'.sum + ma ≤ ec0 + ec_a'.sum + ec_b'.sum + c1) ∧
      (eba + ec_a'.sum ≤ eb0 + ec0 + ebb + ec_b'.sum ∨
        eba + ec_a'.sum + mb ≤ (co_len + c1) + (ec0 + ec_a'.sum + ec_b'.sum)) ∧
      (ebb + ec_b'.sum ≤ eb0 + ec0 + eba + ec_a'.sum + 1 ∨
        ebb + ec_b'.sum + ma ≤ (co_len + c1) + (ec0 + ec_a'.sum + ec_b'.sum)) := by
  by_cases hok : eba + ec_a.sum ≤ eb0 + ec0 + ebb + ec_b.sum ∨
      eba + ec_a.sum + mb ≤ (co_len + c1) + (ec0 + ec_a.sum + ec_b.sum)
  · exact ⟨ec_a, ec_b, hal, hbl, rfl, hea,
      by rcases heb with h | h; exact Or.inl (by clear * - h; omega); exact Or.inr h, hok, hMb⟩
  · have hnot_inr : ¬ (eba + ec_a.sum + mb ≤ (co_len + c1) + (ec0 + ec_a.sum + ec_b.sum)) :=
      fun h => hok (Or.inr h)
    have hMa_eq : eba + ec_a.sum = eb0 + ec0 + ebb + ec_b.sum + 1 := by
      rcases hMa with h | h
      · clear * - h hok; omega
      · exact (hnot_inr h).elim
    have heba_le : eba ≤ eb0 + ebb + 1 := hMa_eb hMa_eq hnot_inr
    have hswap_ex : ∃ a ∈ ec_a, ∃ b ∈ ec_b, b < a := by
      by_contra hnone
      have hle_all : ∀ a ∈ ec_a, ∀ b ∈ ec_b, a ≤ b := fun a ha b hb => by
        by_contra hlt; exact hnone ⟨a, ha, b, hb, by clear * - hlt; omega⟩
      have hmin_ex : ∀ L : List ℕ, L ≠ [] → ∃ v ∈ L, ∀ b ∈ L, v ≤ b := by
        intro L; induction L with
        | nil => intro h; exact (h rfl).elim
        | cons u us ih =>
          intro _; cases us with
          | nil => exact ⟨u, by simp, fun b hb => by simp at hb; subst hb; exact le_rfl⟩
          | cons w ws =>
            rcases ih (by simp) with ⟨v, hv, hle⟩
            by_cases huv : u ≤ v
            · exact ⟨u, by simp, fun b hb => by
                rcases List.mem_cons.mp hb with rfl | hbm
                · exact le_rfl
                · exact le_trans huv (hle b hbm)⟩
            · exact ⟨v, List.mem_cons_of_mem _ hv, fun b hb => by
                rcases List.mem_cons.mp hb with rfl | hbm
                · clear * - huv; omega
                · exact hle b hbm⟩
      have hne_b : ec_b ≠ [] := by intro h; rw [h] at hbl; simp at hbl; clear * - hnb hbl; omega
      rcases hmin_ex ec_b hne_b with ⟨v, hv_mem, hv_min⟩
      have hsum_b : nb * v ≤ ec_b.sum := by
        have haux : ∀ L : List ℕ, (∀ b ∈ L, v ≤ b) → L.length * v ≤ L.sum := by
          intro L; induction L with | nil => intro _; simp | cons u us ih =>
            intro h; simp only [List.length_cons, List.sum_cons]
            have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); rw [Nat.succ_mul]; clear * - h1 h2; omega
        simpa [hbl] using haux ec_b hv_min
      by_cases hv0 : v = 0
      · have hsum_a0 : ec_a.sum = 0 := by
          have haux : ∀ L : List ℕ, (∀ a ∈ L, a = 0) → L.sum = 0 := by
            intro L; induction L with | nil => intro _; simp | cons u us ih =>
              intro h; simp [h u (by simp), ih (fun z hz => h z (by simp [hz]))]
          exact haux ec_a (fun a ha => by have h1 := hle_all a ha v hv_mem; clear * - h1 hv0; omega)
        clear * - hsum_a0 hMa_eq heba_le htot1; omega
      · have hv1 : 1 ≤ v := by clear * - hv0; omega
        have hnb_le : nb ≤ ec_b.sum := le_trans (by simpa using Nat.mul_le_mul_left nb hv1) hsum_b
        rcases hbound with hlt_s | hmb_le
        · clear * - hlt_s hnb_le hMa_eq heba_le; omega
        · apply hnot_inr; clear * - hmb_le hnb_le heb_sum heba_le hco1 hc1; omega
    rcases hswap_ex with ⟨a, ha, b, hb, hba⟩
    rcases List.append_of_mem ha with ⟨la, ra, hsplit_a⟩
    rcases List.append_of_mem hb with ⟨lb, rb, hsplit_b⟩
    let ec_a' := la ++ b :: ra
    let ec_b' := lb ++ a :: rb
    have hal' : ec_a'.length = na := by rw [← hal, hsplit_a]; simp [ec_a']
    have hbl' : ec_b'.length = nb := by rw [← hbl, hsplit_b]; simp [ec_b']
    have hms' : (ec_a' : Multiset ℕ) + (ec_b' : Multiset ℕ) = (ec_a : Multiset ℕ) + (ec_b : Multiset ℕ) := by
      rw [hsplit_a, hsplit_b]; dsimp only [ec_a', ec_b']
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    have ha_le : a ≤ ec0 + 1 := hlea a ha
    have ha_sum : a ≤ ec_a.sum := List.le_sum_of_mem ha
    have hb_sum : b ≤ ec_b.sum := List.le_sum_of_mem hb
    have hsa' : ec_a'.sum + a = ec_a.sum + b := by
      have h1 : ec_a.sum = la.sum + a + ra.sum := by rw [hsplit_a]; simp; omega
      have h2 : ec_a'.sum = la.sum + b + ra.sum := by simp [ec_a']; omega
      clear * - h1 h2; omega
    have hsb' : ec_b'.sum + b = ec_b.sum + a := by
      have h1 : ec_b.sum = lb.sum + b + rb.sum := by rw [hsplit_b]; simp; omega
      have h2 : ec_b'.sum = lb.sum + a + rb.sum := by simp [ec_b']; omega
      clear * - h1 h2; omega
    refine ⟨ec_a', ec_b', hal', hbl', hms', ?_, ?_, ?_, ?_⟩
    · rcases hea with h | h
      · left; clear * - h hsa' hsb' hba ha_sum hb_sum; omega
      · right; clear * - h hsa' hsb' hba ha_sum hb_sum; omega
    · left; clear * - hMa_eq heba_le ha_le hsa' hsb' hba ha_sum hb_sum; omega
    · left; clear * - hMa_eq hsa' hsb' hba ha_sum hb_sum; omega
    · left; clear * - hMa_eq ha_le hsa' hsb' hba ha_sum hb_sum; omega

private lemma s5_ec_adj_m0z {na nb m1 m2 co_len c1 eb0 eb1 eb3 ec0 : ℕ}
    (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hco1 : 1 ≤ co_len) (hc1 : 1 ≤ c1)
    (heb_sum : eb0 + eb1 + eb3 = co_len + c1)
    (ec_p1 ec_p3 : List ℕ) (h1l : ec_p1.length = na) (h3l : ec_p3.length = nb)
    (hle1 : ∀ x ∈ ec_p1, x ≤ ec0 + 1) (hle3 : ∀ x ∈ ec_p3, x ≤ ec0 + 1)
    (htot1 : 1 ≤ ec0 + ec_p1.sum + ec_p3.sum)
    (he1 : ec_p1.sum ≤ ec0 + ec_p3.sum + 1 ∨ ec_p1.sum + m2 ≤ ec0 + ec_p1.sum + ec_p3.sum + c1)
    (he3 : ec_p3.sum ≤ ec0 + ec_p1.sum + 1 ∨ ec_p3.sum + m1 ≤ ec0 + ec_p1.sum + ec_p3.sum + c1)
    (hM1 : eb1 + ec_p1.sum ≤ eb0 + ec0 + eb3 + ec_p3.sum + 1 ∨
      eb1 + ec_p1.sum + m2 ≤ (co_len + c1) + (ec0 + ec_p1.sum + ec_p3.sum))
    (hM3 : eb3 + ec_p3.sum ≤ eb0 + ec0 + eb1 + ec_p1.sum + 1 ∨
      eb3 + ec_p3.sum + m1 ≤ (co_len + c1) + (ec0 + ec_p1.sum + ec_p3.sum))
    (hM1_eb : eb1 + ec_p1.sum = eb0 + ec0 + eb3 + ec_p3.sum + 1 →
      ¬ (eb1 + ec_p1.sum + m2 ≤ (co_len + c1) + (ec0 + ec_p1.sum + ec_p3.sum)) → eb1 ≤ eb0 + eb3 + 1)
    (hM3_eb : eb3 + ec_p3.sum = eb0 + ec0 + eb1 + ec_p1.sum + 1 →
      ¬ (eb3 + ec_p3.sum + m1 ≤ (co_len + c1) + (ec0 + ec_p1.sum + ec_p3.sum)) → eb3 ≤ eb0 + eb1 + 1)
    (hA : m1 < m2 → ec_p1.sum + ec_p3.sum < 2 * nb ∨ m2 ≤ nb + 1)
    (hB : m2 < m1 → ec_p1.sum + ec_p3.sum < 2 * na ∨ m1 ≤ na + 1) :
    ∃ ec_p1' ec_p3' : List ℕ,
      ec_p1'.length = na ∧ ec_p3'.length = nb ∧
      (ec_p1' : Multiset ℕ) + (ec_p3' : Multiset ℕ) = (ec_p1 : Multiset ℕ) + (ec_p3 : Multiset ℕ) ∧
      (ec_p1'.sum ≤ ec0 + ec_p3'.sum + (if m2 < m1 then 2 else 1) ∨
        ec_p1'.sum + m2 ≤ ec0 + ec_p1'.sum + ec_p3'.sum + c1) ∧
      (ec_p3'.sum ≤ ec0 + ec_p1'.sum + (if m1 < m2 then 2 else 1) ∨
        ec_p3'.sum + m1 ≤ ec0 + ec_p1'.sum + ec_p3'.sum + c1) ∧
      (eb1 + ec_p1'.sum ≤ eb0 + ec0 + eb3 + ec_p3'.sum + (if m2 ≤ m1 then 1 else 0) ∨
        eb1 + ec_p1'.sum + m2 ≤ (co_len + c1) + (ec0 + ec_p1'.sum + ec_p3'.sum)) ∧
      (eb3 + ec_p3'.sum ≤ eb0 + ec0 + eb1 + ec_p1'.sum + (if m1 ≤ m2 then 1 else 0) ∨
        eb3 + ec_p3'.sum + m1 ≤ (co_len + c1) + (ec0 + ec_p1'.sum + ec_p3'.sum)) := by
  by_cases h12 : m1 < m2
  · rcases s5_ec_adj_one_side (ma := m1) (mb := m2) hnb hco1 hc1 heb_sum ec_p1 ec_p3 h1l h3l hle1 htot1
      he1 he3 hM1 hM3 hM1_eb (hA h12) with ⟨p1, p3, h1l', h3l', hms', he1', he3', hM1', hM3'⟩
    refine ⟨p1, p3, h1l', h3l', hms', ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by clear * - h12; omega)]; exact he1'
    · rw [if_pos h12]; exact he3'
    · rw [if_neg (by clear * - h12; omega), add_zero]; exact hM1'
    · rw [if_pos (by clear * - h12; omega)]; exact hM3'
  · by_cases h21 : m2 < m1
    · rcases s5_ec_adj_one_side (ma := m2) (mb := m1) hna hco1 hc1 (by clear * - heb_sum; omega) ec_p3 ec_p1 h3l h1l hle3
        (by clear * - htot1; omega)
        (by rcases he3 with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega))
        (by rcases he1 with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega))
        (by rcases hM3 with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega))
        (by rcases hM1 with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega))
        (fun heq hni => hM3_eb heq (fun h => hni (by clear * - h; omega)))
        (by rcases hB h21 with h | h; exact Or.inl (by clear * - h; omega); exact Or.inr h) with
        ⟨p3, p1, h3l', h1l', hms', he3', he1', hM3', hM1'⟩
      refine ⟨p1, p3, h1l', h3l', by rw [add_comm, hms', add_comm], ?_, ?_, ?_, ?_⟩
      · rw [if_pos h21]; rcases he1' with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
      · rw [if_neg (by clear * - h21; omega)]; rcases he3' with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
      · rw [if_pos (by clear * - h21; omega)]; rcases hM1' with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
      · rw [if_neg (by clear * - h21; omega), add_zero]; rcases hM3' with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
    · have heq : m1 = m2 := by clear * - h12 h21; omega
      refine ⟨ec_p1, ec_p3, h1l, h3l, rfl, ?_, ?_, ?_, ?_⟩
      · rw [if_neg (by clear * - heq; omega)]; exact he1
      · rw [if_neg (by clear * - heq; omega)]; exact he3
      · rw [if_pos (by clear * - heq; omega)]; exact hM1
      · rw [if_pos (by clear * - heq; omega)]; exact hM3

private lemma s5_pack_co_balanced {co : List ℕ} {m0 m1 m2 Y c1 eb0 eb1 eb3 ec0 ec1 ec3 : ℕ}
    (hcopw : List.Pairwise (· ≥ ·) co) (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y)
    (hY2 : 2 ≤ Y) (hc1 : 1 ≤ c1)
    (heb_sum : eb0 + eb1 + eb3 = co.length + c1)
    (hec_sum : ec0 + ec1 + ec3 + co.sum + c1 = m0 + m1 + m2)
    (hcond :
      -- (1) allC0
      (co.sum ≤ m0 ∧ ec1 ≤ (m0 - co.sum) + m1 ∧ ec3 ≤ m2 + (m0 - co.sum) ∧
        eb1 + ec1 ≤ (m0 - co.sum + co.length) + m1 ∧
        eb3 + ec3 ≤ m2 + (m0 - co.sum + co.length)) ∨
      -- (2) allC1
      (co.sum ≤ m1 ∧ eb3 + co.length ≤ co.length + c1 ∧
        ec1 ≤ m0 + (m1 - co.sum) ∧ ec3 ≤ m2 + m0 ∧
        eb1 + ec1 ≤ m0 + (m1 - co.sum + co.length) ∧
        eb3 + ec3 ≤ m2 + m0) ∨
      -- (3) allC2
      (co.sum ≤ m2 ∧ eb1 + co.length ≤ co.length + c1 ∧
        ec1 ≤ m0 + m1 ∧ ec3 ≤ (m2 - co.sum) + m0 ∧
        eb1 + ec1 ≤ m0 + m1 ∧
        eb3 + ec3 ≤ (m2 - co.sum + co.length) + m0) ∨
      -- (4) s3_pack_co_ge2_any
      (((3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + m1 + m2 + 2) ∨
          (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2)) ∧
        eb1 + m2 / 2 ≤ co.length + c1 ∧ eb3 + m1 / 2 ≤ co.length + c1 ∧
        ec1 + m2 ≤ ec0 + ec1 + ec3 + c1 ∧ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1 ∧
        eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3) ∧
        eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∨
      -- (5) s3_pack_co_ge2_bal (either orientation)
      (Y - 1 ≤ m0 ∧ m1 ≤ m0 + m2 ∧ m2 ≤ m0 + m1 ∧
        ((3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + m1 + m2 + 2) ∨
          (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2)) ∧
        (ec3 ≤ ec0 + ec1 + 1 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1) ∧
        (ec1 ≤ ec0 + ec3 + 1 ∨ ec1 + m2 ≤ ec0 + ec1 + ec3 + c1) ∧
        (eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + (if co.sum + 2 ≤ m0 + m1 + m2 ∧ m1 + 1 ≤ m0 + m2 then 2 else 1) ∨
          eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
        (eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + (if co.sum + 2 ≤ m0 + m1 + m2 ∧ m2 + 1 ≤ m0 + m1 then 2 else 1) ∨
          eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
        (((eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c1) ∧
            (eb1 ≤ eb0 + eb3 ∨ eb1 + m2 / 2 ≤ co.length + c1)) ∨
          ((eb1 ≤ eb0 + eb3 + 1 ∨ eb1 + m2 / 2 ≤ co.length + c1) ∧
            (eb3 ≤ eb0 + eb1 ∨ eb3 + m1 / 2 ≤ co.length + c1)))) ∨
      -- (6) s3_pack_co_2bin with C1 = 0 (`r1 := min m1 (Y - 1)`)
      (let r1 := min m1 (Y - 1)
       let d1 := m1 - r1
       m2 ≤ m0 + r1 ∧ r1 ≤ m0 + m2 ∧
       ((3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + r1 + m2 + 2) ∨ (Y = 2 ∧ co.length ≤ m0 / 2 + m2 / 2)) ∧
       (ec1 ≤ ec0 + ec3 + 1 + d1 ∨ ec1 + m2 ≤ ec0 + ec1 + ec3 + c1) ∧
       (ec3 + d1 ≤ ec0 + ec1 + 1 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1) ∧
       (eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + d1 + (if co.sum + 2 ≤ m0 + r1 + m2 ∧ m2 + 1 ≤ m0 + r1 then 2 else 1) ∨
         eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
       (eb3 + ec3 + d1 ≤ eb0 + ec0 + eb1 + ec1 + 1 ∨
         eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
       (eb1 ≤ eb0 + eb3 + 1 ∨ eb1 + m2 / 2 ≤ co.length + c1)) ∨
      -- (7) s3_pack_co_2bin with C2 = 0 (`r2 := min m2 (Y - 1)`)
      (let r2 := min m2 (Y - 1)
       let d2 := m2 - r2
       m1 ≤ m0 + r2 ∧ r2 ≤ m0 + m1 ∧
       ((3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + r2 + m1 + 2) ∨ (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2)) ∧
       (ec3 ≤ ec0 + ec1 + 1 + d2 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1) ∧
       (ec1 + d2 ≤ ec0 + ec3 + 1 ∨ ec1 + m2 ≤ ec0 + ec1 + ec3 + c1) ∧
       (eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + d2 + (if co.sum + 2 ≤ m0 + r2 + m1 ∧ m1 + 1 ≤ m0 + r2 then 2 else 1) ∨
         eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
       (eb1 + ec1 + d2 ≤ eb0 + ec0 + eb3 + ec3 + 1 ∨
         eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
       (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c1)) ∨
      -- (8) C0 = 0 (`Y = 2`, `|m1 - m2| ≤ 1`)
      (Y = 2 ∧ m1 ≤ m2 + 1 ∧ m2 ≤ m1 + 1 ∧ co.length ≤ m1 / 2 + m2 / 2 ∧
        (ec1 ≤ ec0 + ec3 + (if m2 < m1 then 2 else 1) + m0 ∨ ec1 + m2 ≤ ec0 + ec1 + ec3 + c1) ∧
        (ec3 ≤ ec0 + ec1 + (if m1 < m2 then 2 else 1) + m0 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c1) ∧
        (eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + (if m2 ≤ m1 then 1 else 0) + m0 ∨
          eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
        (eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + (if m1 ≤ m2 then 1 else 0) + m0 ∨
          eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) ∧
        (eb1 ≤ eb0 + eb3 + 1 ∨ eb1 + m2 / 2 ≤ co.length + c1) ∧
        (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c1))) :
    ∃ C0 C1 C2 : Multiset ℕ,
      C0 + C1 + C2 = (co : Multiset ℕ) ∧
      C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
      eb1 + C2.card ≤ co.length + c1 ∧
      eb3 + C1.card ≤ co.length + c1 ∧
      ec1 ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
      ec3 ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
      eb1 + ec1 ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
      eb3 + ec3 ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
  have h2card : ∀ S : Multiset ℕ, (∀ y ∈ S, 2 ≤ y) → 2 * S.card ≤ S.sum := by
    intro S; induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h; simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha := h a (Multiset.mem_cons_self _ _)
      have hs := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)); omega
  have hsub_ge2 : ∀ {C0 C1 C2 : Multiset ℕ}, C0 + C1 + C2 = (co : Multiset ℕ) →
      (∀ y ∈ C0, 2 ≤ y) ∧ (∀ y ∈ C1, 2 ≤ y) ∧ (∀ y ∈ C2, 2 ≤ y) := by
    intro C0 C1 C2 hms
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · exact (hco_bd y (Multiset.mem_coe.mp (hms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hy)))))).1
    · exact (hco_bd y (Multiset.mem_coe.mp (hms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy)))))).1
    · exact (hco_bd y (Multiset.mem_coe.mp (hms ▸ Multiset.mem_add.mpr (Or.inr hy)))).1
  have hco_2len : 2 * co.length ≤ co.sum := by
    simpa using h2card (co : Multiset ℕ) (fun y hy => (hco_bd y (Multiset.mem_coe.mp hy)).1)
  rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · refine ⟨(co : Multiset ℕ), 0, 0, by simp, h1.1, by simp, by simp,
      by simp; omega, by simp; omega, by simpa using h1.2.1, by simpa using h1.2.2.1,
      ?_, ?_⟩
    · have := h1.2.2.2.1; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero,
        Multiset.sum_coe, Multiset.coe_card]; clear * - this h1 hco_2len; omega
    · have := h1.2.2.2.2; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero,
        Multiset.sum_coe, Multiset.coe_card]; clear * - this h1 hco_2len; omega
  · refine ⟨0, (co : Multiset ℕ), 0, by simp, by simp, h2.1, by simp,
      by simp; omega, by simpa using h2.2.1, by simpa using h2.2.2.1, by simpa using h2.2.2.2.1,
      ?_, by simpa using h2.2.2.2.2.2⟩
    have := h2.2.2.2.2.1; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero,
      Multiset.sum_coe, Multiset.coe_card]; clear * - this h2 hco_2len; omega
  · refine ⟨0, 0, (co : Multiset ℕ), by simp, by simp, by simp, h3.1,
      by simpa using h3.2.1, by simp; omega, by simpa using h3.2.2.1, by simpa using h3.2.2.2.1,
      by simpa using h3.2.2.2.2.1, ?_⟩
    have := h3.2.2.2.2.2; simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero,
      Multiset.sum_coe, Multiset.coe_card]; clear * - this h3 hco_2len; omega
  · rcases h4 with ⟨hpk, hk2, hk1, he1, he3, hM1, hM3⟩
    have hpk' : co.sum + 2 * Y ≤ m0 + m1 + m2 + 2 ∨ (Y = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2) := by
      rcases hpk with ⟨_, h⟩ | h; exacts [Or.inl h, Or.inr h]
    rcases s3_pack_co_ge2_any co hco_bd hpk' with ⟨C0, C1, C2, hms, hS0, hS1, hS2⟩
    rcases hsub_ge2 hms with ⟨hg0, hg1, hg2⟩
    have h2c0 := h2card C0 hg0; have h2c1 := h2card C1 hg1; have h2c2 := h2card C2 hg2
    have hCs : C0.sum + C1.sum + C2.sum = co.sum := by simpa using congrArg Multiset.sum hms
    have hCc : C0.card + C1.card + C2.card = co.length := by simpa using congrArg Multiset.card hms
    refine ⟨C0, C1, C2, hms, hS0, hS1, hS2, by clear * - hk2 h2c2 hS2; omega,
      by clear * - hk1 h2c1 hS1; omega, by clear * - he1 hCs hec_sum hS0 hS1 hS2; omega,
      by clear * - he3 hCs hec_sum hS0 hS1 hS2; omega,
      by clear * - hM1 hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega,
      by clear * - hM3 hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega⟩
  · rcases h5 with ⟨hm0, hm1, hm2, hpk, hec3, hec1, hM3, hM1, hk_or⟩
    have huse_unswapped :
        (eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + 1 ∨
          eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) →
        (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c1) →
        (eb1 ≤ eb0 + eb3 ∨ eb1 + m2 / 2 ≤ co.length + c1 ∨ eb1 + co.length ≤ co.length + c1) →
        ∃ C0 C1 C2 : Multiset ℕ,
          C0 + C1 + C2 = (co : Multiset ℕ) ∧
          C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
          eb1 + C2.card ≤ co.length + c1 ∧
          eb3 + C1.card ≤ co.length + c1 ∧
          ec1 ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
          ec3 ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
          eb1 + ec1 ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
          eb3 + ec3 ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
      intro hM1_ok hk3 hk1
      rcases s3_pack_co_ge2_bal co (rm0 := m0) (rm1 := m1) (rm2 := m2) (k12 := 0) hcopw hco_bd hY2 hc1
        hm0 hm1 hm2 hpk with ⟨C0, C1, C2, hms, hS0, hS1, hS2, he12, he21, hM12, hM12s, hM21, hk12, hk21⟩
      rcases hsub_ge2 hms with ⟨hg0, hg1, hg2⟩
      have h2c0 := h2card C0 hg0; have h2c1 := h2card C1 hg1; have h2c2 := h2card C2 hg2
      have hCs : C0.sum + C1.sum + C2.sum = co.sum := by simpa using congrArg Multiset.sum hms
      have hCc : C0.card + C1.card + C2.card = co.length := by simpa using congrArg Multiset.card hms
      simp only [Nat.zero_add] at hM12 hM12s hM21 hk12 hk21
      refine ⟨C0, C1, C2, hms, hS0, hS1, hS2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hk1 with h | h | h
        · clear * - h hk21 hCc heb_sum; omega
        · clear * - h h2c2 hS2; omega
        · clear * - h hCc; omega
      · rcases hk3 with h | h
        · clear * - h hk12 hCc heb_sum; omega
        · clear * - h h2c1 hS1; omega
      · rcases hec1 with h | h
        · clear * - h he21 hCs hec_sum hS0 hS1 hS2; omega
        · clear * - h hCs hec_sum hS0 hS1 hS2; omega
      · rcases hec3 with h | h
        · clear * - h he12 hCs hec_sum hS0 hS1 hS2; omega
        · clear * - h hCs hec_sum hS0 hS1 hS2; omega
      · rcases hM1_ok with h | h
        · clear * - h hM21 hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
        · clear * - h hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
      · rcases hM3 with h | h
        · split_ifs at h with hs
          · have hst := hM12s hs.1 hs.2
            clear * - h hst hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
          · clear * - h hM12 hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
        · clear * - h hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
    have huse_swapped :
        (eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + 1 ∨
          eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)) →
        (eb1 ≤ eb0 + eb3 + 1 ∨ eb1 + m2 / 2 ≤ co.length + c1) →
        (eb3 ≤ eb0 + eb1 ∨ eb3 + m1 / 2 ≤ co.length + c1 ∨ eb3 + co.length ≤ co.length + c1) →
        ∃ C0 C1 C2 : Multiset ℕ,
          C0 + C1 + C2 = (co : Multiset ℕ) ∧
          C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
          eb1 + C2.card ≤ co.length + c1 ∧
          eb3 + C1.card ≤ co.length + c1 ∧
          ec1 ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
          ec3 ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
          eb1 + ec1 ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
          eb3 + ec3 ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
      intro hM3_ok hk1 hk3
      have hpk_sw : (3 ≤ Y ∧ co.sum + 2 * Y ≤ m0 + m2 + m1 + 2) ∨
          (Y = 2 ∧ co.length ≤ m0 / 2 + m2 / 2 + m1 / 2) := by
        rcases hpk with ⟨h3, h⟩ | ⟨h2, h⟩
        · exact Or.inl ⟨h3, by omega⟩
        · exact Or.inr ⟨h2, by omega⟩
      rcases s3_pack_co_ge2_bal co (rm0 := m0) (rm1 := m2) (rm2 := m1) (k12 := 0) hcopw hco_bd hY2 hc1
        hm0 hm2 hm1 hpk_sw with ⟨C0, C2, C1, hms', hS0, hS2, hS1, he21, he12, hM21, hM21s, hM12, hk21, hk12⟩
      have hms : C0 + C1 + C2 = (co : Multiset ℕ) := by
        rw [← hms']; abel
      rcases hsub_ge2 hms with ⟨hg0, hg1, hg2⟩
      have h2c0 := h2card C0 hg0; have h2c1 := h2card C1 hg1; have h2c2 := h2card C2 hg2
      have hCs : C0.sum + C1.sum + C2.sum = co.sum := by simpa using congrArg Multiset.sum hms
      have hCc : C0.card + C1.card + C2.card = co.length := by simpa using congrArg Multiset.card hms
      simp only [Nat.zero_add] at hM12 hM21 hM21s hk12 hk21
      refine ⟨C0, C1, C2, hms, hS0, hS1, hS2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hk1 with h | h
        · clear * - h hk21 hCc heb_sum; omega
        · clear * - h h2c2 hS2; omega
      · rcases hk3 with h | h | h
        · clear * - h hk12 hCc heb_sum; omega
        · clear * - h h2c1 hS1; omega
        · clear * - h hCc; omega
      · rcases hec1 with h | h
        · clear * - h he21 hCs hec_sum hS0 hS1 hS2; omega
        · clear * - h hCs hec_sum hS0 hS1 hS2; omega
      · rcases hec3 with h | h
        · clear * - h he12 hCs hec_sum hS0 hS1 hS2; omega
        · clear * - h hCs hec_sum hS0 hS1 hS2; omega
      · rcases hM1 with h | h
        · split_ifs at h with hs
          · have hst := hM21s (by omega) hs.2
            clear * - h hst hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
          · clear * - h hM21 hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
        · clear * - h hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
      · rcases hM3_ok with h | h
        · clear * - h hM12 hCs hCc heb_sum hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
        · clear * - h hCs hCc hec_sum hS0 hS1 hS2 h2c0 h2c1 h2c2; omega
    by_cases hM1_strict : eb0 + ec0 + eb3 + ec3 + 2 ≤ eb1 + ec1 ∧
        ¬ (eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3))
    · apply huse_swapped (Or.inl (by clear * - hM1_strict; omega))
      · rcases hk_or with ⟨_, hk1⟩ | ⟨hk1, _⟩
        · rcases hk1 with h | h; exacts [Or.inl (by omega), Or.inr h]
        · exact hk1
      · rcases hk_or with ⟨hk3, _⟩ | ⟨_, hk3⟩
        · by_cases hle : eb3 ≤ eb0 + eb1
          · exact Or.inl hle
          · rcases hk3 with h3_eq | h3_m
            · right; right
              have hec1_big : ec0 + ec3 + 2 ≤ ec1 := by clear * - hM1_strict hle h3_eq; omega
              have hm2_le : ec1 + m2 ≤ ec0 + ec1 + ec3 + c1 := by
                rcases hec1 with h | h; · omega
                · exact h
              clear * - hM1_strict hle h3_eq hm2_le heb_sum; omega
            · exact Or.inr (Or.inl h3_m)
        · rcases hk3 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]
    · have hM1_ok : eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + 1 ∨
          eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3) := by
        by_cases h : eb1 + ec1 + m2 ≤ (co.length + c1) + (ec0 + ec1 + ec3)
        · exact Or.inr h
        · exact Or.inl (by clear * - hM1_strict h; omega)
      by_cases hM3_strict : eb0 + ec0 + eb1 + ec1 + 2 ≤ eb3 + ec3 ∧
          ¬ (eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3))
      · apply huse_unswapped hM1_ok
        · rcases hk_or with ⟨hk3, _⟩ | ⟨_, hk3⟩
          · exact hk3
          · rcases hk3 with h | h; exacts [Or.inl (by omega), Or.inr h]
        · rcases hk_or with ⟨_, hk1⟩ | ⟨hk1, _⟩
          · rcases hk1 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]
          · by_cases hle : eb1 ≤ eb0 + eb3
            · exact Or.inl hle
            · rcases hk1 with h1_eq | h1_m
              · right; right
                have hec3_big : ec0 + ec1 + 2 ≤ ec3 := by clear * - hM3_strict hle h1_eq; omega
                have hm1_le : ec3 + m1 ≤ ec0 + ec1 + ec3 + c1 := by
                  rcases hec3 with h | h; · omega
                  · exact h
                clear * - hM3_strict hle h1_eq hm1_le heb_sum; omega
              · exact Or.inr (Or.inl h1_m)
      · have hM3_ok : eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + 1 ∨
            eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3) := by
          by_cases h : eb3 + ec3 + m1 ≤ (co.length + c1) + (ec0 + ec1 + ec3)
          · exact Or.inr h
          · exact Or.inl (by clear * - hM3_strict h; omega)
        rcases hk_or with ⟨hk3, hk1⟩ | ⟨hk1, hk3⟩
        · exact huse_unswapped hM1_ok hk3 (by rcases hk1 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)])
        · exact huse_swapped hM3_ok hk1 (by rcases hk3 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)])
  · dsimp only at h6
    rcases h6 with ⟨hm2, hr1_le, hpk, hec1, hec3, hM1, hM3, hk1⟩
    let r1 := min m1 (Y - 1)
    have hr1_le_m1 : r1 ≤ m1 := Nat.min_le_left _ _
    have hr1_Y : r1 ≤ Y - 1 := Nat.min_le_right _ _
    rcases s3_pack_co_2bin co (rm0 := m0) (rm1 := r1) (rm2 := m2) (k0 := 0) (k1 := 0) (k2 := 0)
      hcopw hco_bd hY2 hc1 hr1_Y hm2 (by omega) le_rfl le_rfl (by simpa only [Nat.add_zero] using hm2)
      (by simpa only [Nat.add_zero] using hr1_le)
      hpk with ⟨C0, C2, hms02, hS0, hS2, he21, he12, hM21, hM21s, hM12, hk20, _⟩
    have hms : C0 + 0 + C2 = (co : Multiset ℕ) := by simpa using hms02
    rcases hsub_ge2 hms with ⟨hg0, _, hg2⟩
    have h2c0 := h2card C0 hg0; have h2c2 := h2card C2 hg2
    have hCs : C0.sum + C2.sum = co.sum := by simpa using congrArg Multiset.sum hms02
    have hCc : C0.card + C2.card = co.length := by simpa using congrArg Multiset.card hms02
    simp only [Nat.zero_add, Nat.add_zero] at hM21 hM21s hM12 hk20
    refine ⟨C0, 0, C2, hms, hS0, by simp, hS2, ?_, by simp; omega, ?_, ?_, ?_, ?_⟩
    · rcases hk1 with h | h
      · clear * - h hk20 hCc heb_sum hc1; omega
      · clear * - h h2c2 hS2; omega
    · simp only [Multiset.sum_zero, Nat.sub_zero]
      rcases hec1 with h | h
      · clear * - h he21 hCs hec_sum hS0 hS2 hr1_le_m1; omega
      · clear * - h hCs hec_sum hS0 hS2; omega
    · rcases hec3 with h | h
      · clear * - h he12 hCs hec_sum hS0 hS2 hr1_le_m1; omega
      · clear * - h hCs hec_sum hS0 hS2; omega
    · simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]
      rcases hM1 with h | h
      · split_ifs at h with hs
        · have hst := hM21s hs.1 hs.2
          clear * - h hst hCs hCc heb_sum hec_sum hS0 hS2 h2c0 h2c2 hr1_le_m1; omega
        · clear * - h hM21 hCs hCc heb_sum hec_sum hS0 hS2 h2c0 h2c2 hr1_le_m1; omega
      · clear * - h hCs hCc hec_sum hS0 hS2 h2c0 h2c2; omega
    · rcases hM3 with h | h
      · clear * - h hM12 hCs hCc heb_sum hec_sum hS0 hS2 h2c0 h2c2 hr1_le_m1; omega
      · clear * - h hCs hCc hec_sum hS0 hS2 h2c0 h2c2; omega
  · dsimp only at h7
    rcases h7 with ⟨hm1, hr2_le, hpk, hec3, hec1, hM3, hM1, hk3⟩
    let r2 := min m2 (Y - 1)
    have hr2_le_m2 : r2 ≤ m2 := Nat.min_le_left _ _
    have hr2_Y : r2 ≤ Y - 1 := Nat.min_le_right _ _
    rcases s3_pack_co_2bin co (rm0 := m0) (rm1 := r2) (rm2 := m1) (k0 := 0) (k1 := 0) (k2 := 0)
      hcopw hco_bd hY2 hc1 hr2_Y hm1 (by omega) le_rfl le_rfl (by simpa only [Nat.add_zero] using hm1)
      (by simpa only [Nat.add_zero] using hr2_le)
      hpk with ⟨C0, C1, hms01, hS0, hS1, he12, he21, hM12, hM12s, hM21, hk10, _⟩
    have hms : C0 + C1 + 0 = (co : Multiset ℕ) := by simpa using hms01
    rcases hsub_ge2 hms with ⟨hg0, hg1, _⟩
    have h2c0 := h2card C0 hg0; have h2c1 := h2card C1 hg1
    have hCs : C0.sum + C1.sum = co.sum := by simpa using congrArg Multiset.sum hms01
    have hCc : C0.card + C1.card = co.length := by simpa using congrArg Multiset.card hms01
    simp only [Nat.zero_add, Nat.add_zero] at hM12 hM12s hM21 hk10
    refine ⟨C0, C1, 0, hms, hS0, hS1, by simp, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hk3 with h | h
      · clear * - h hk10 hCc heb_sum hc1; omega
      · clear * - h h2c1 hS1; omega
    · rcases hec1 with h | h
      · clear * - h he21 hCs hec_sum hS0 hS1 hr2_le_m2; omega
      · clear * - h hCs hec_sum hS0 hS1; omega
    · simp only [Multiset.sum_zero, Nat.sub_zero]
      rcases hec3 with h | h
      · clear * - h he12 hCs hec_sum hS0 hS1 hr2_le_m2; omega
      · clear * - h hCs hec_sum hS0 hS1; omega
    · rcases hM1 with h | h
      · clear * - h hM21 hCs hCc heb_sum hec_sum hS0 hS1 h2c0 h2c1 hr2_le_m2; omega
      · clear * - h hCs hCc hec_sum hS0 hS1 h2c0 h2c1; omega
    · simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]
      rcases hM3 with h | h
      · split_ifs at h with hs
        · have hst := hM12s hs.1 hs.2
          clear * - h hst hCs hCc heb_sum hec_sum hS0 hS1 h2c0 h2c1 hr2_le_m2; omega
        · clear * - h hM12 hCs hCc heb_sum hec_sum hS0 hS1 h2c0 h2c1 hr2_le_m2; omega
      · clear * - h hCs hCc hec_sum hS0 hS1 h2c0 h2c1; omega
  · rcases h8 with ⟨hYeq2, hm12, hm21, hlen_le, hec1, hec3, hM1, hM3, hk1, hk3⟩
    exact s5_pack_co_branch8 (fun y hy => by have := hco_bd y hy; clear * - this hYeq2; omega)
      hc1 heb_sum hec_sum hm12 hm21 hlen_le hec1 hec3 hM1 hM3 hk1 hk3

private lemma s5_place_ops_3_keep_bal (ops : List S5Op) {D_max : ℕ}
    (hD1 : 1 ≤ D_max) (hpos : ∀ op ∈ ops, 1 ≤ s5OpDF op) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {r0 r1 r2 : ℕ},
      D_max ≤ r0 →
      (ops.map s5OpDF).sum + 2 * D_max ≤ r0 + r1 + r2 →
      r1 ≤ r0 + r2 + (ops.map s5OpDF).sum →
      r2 ≤ r0 + r1 + (ops.map s5OpDF).sum →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        let s0 := (placed.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
        let s1 := (placed.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
        let s2 := (placed.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
        s0 ≤ r0 ∧ s1 ≤ r1 ∧ s2 ≤ r2 ∧
        ((D_max ≤ r0 - s0 ∧ r1 - s1 ≤ (r0 - s0) + (r2 - s2) ∧ r2 - s2 ≤ (r0 - s0) + (r1 - s1) ∧
          (r1 < r0 + r2 + (ops.map s5OpDF).sum → r1 - s1 + 1 ≤ (r0 - s0) + (r2 - s2))) ∨
          (r1 - s1 ≤ D_max - 1 ∧ r2 - s2 ≤ D_max - 1)) := by
  induction ops with
  | nil =>
    intro r0 r1 r2 hr0 _ h1 h2
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h1 h2 ⊢
    exact ⟨[], rfl, by simp, by simp, by simp,
      Or.inl ⟨hr0, by simpa using h1, by simpa using h2, fun hlt => by simp; omega⟩⟩
  | cons op rest ih =>
    intro r0 r1 r2 hr0 hsum h1 h2
    have hxp : 1 ≤ s5OpDF op := hpos op (by simp)
    have hx : s5OpDF op ≤ D_max := hbd op (by simp)
    have hpos_r : ∀ o ∈ rest, 1 ≤ s5OpDF o := fun o ho => hpos o (by simp [ho])
    have hbd_r : ∀ o ∈ rest, s5OpDF o ≤ D_max := fun o ho => hbd o (by simp [ho])
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [List.map_cons, List.sum_cons] at hsum h1 h2 ⊢
    by_cases h1_big : r0 + r2 < r1
    · have hr1_ge : s5OpDF op ≤ r1 := by clear * - h1_big hr0 hx; omega
      rcases ih hpos_r hbd_r (r0 := r0) (r1 := r1 - s5OpDF op) (r2 := r2) hr0
        (by clear * - hsum hr1_ge; omega) (by clear * - h1 hr1_ge; omega)
        (by clear * - h1_big hr0 hx hr1_ge; omega) with ⟨pl, hmap, hs0, hs1, hs2, hres⟩
      refine ⟨(op, 1) :: pl, by simp [hmap], ?_, ?_, ?_, ?_⟩
      · simpa using hs0
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs1 hr1_ge; omega
      · simpa using hs2
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte, h10, h12, zero_add]
        have h1eq : r1 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (r1 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := by
          clear * - hs1 hr1_ge; omega
        rw [h1eq]
        rcases hres with ⟨hA, hB, hC, hD⟩ | hE
        · exact Or.inl ⟨hA, hB, hC, fun hlt => hD (by clear * - hlt hr1_ge; omega)⟩
        · exact Or.inr hE
    · by_cases h2_big : r0 + r1 < r2
      · have hr2_ge : s5OpDF op ≤ r2 := by clear * - h2_big hr0 hx; omega
        rcases ih hpos_r hbd_r (r0 := r0) (r1 := r1) (r2 := r2 - s5OpDF op) hr0
          (by clear * - hsum hr2_ge; omega) (by clear * - h2_big hr0 hx hr2_ge; omega)
          (by clear * - h2 hr2_ge; omega) with ⟨pl, hmap, hs0, hs1, hs2, hres⟩
        refine ⟨(op, 2) :: pl, by simp [hmap], ?_, ?_, ?_, ?_⟩
        · simpa using hs0
        · simpa using hs1
        · simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs2 hr2_ge; omega
        · simp only [List.map_cons, List.sum_cons, ↓reduceIte, h20, h21, zero_add]
          have h2eq : r2 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
              (r2 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := by
            clear * - hs2 hr2_ge; omega
          rw [h2eq]
          rcases hres with ⟨hA, hB, hC, hD⟩ | hE
          · exact Or.inl ⟨hA, hB, hC, fun _ => hD (by clear * - h2_big hr0 hx hr2_ge hD1; omega)⟩
          · exact Or.inr hE
      · -- Both `r1 ≤ r0 + r2` and `r2 ≤ r0 + r1` hold!
        by_cases h12' : r1 < s5OpDF op ∧ r2 < s5OpDF op
        · -- Both `r1, r2 ≤ D_max - 1`: dump `op` and all remaining `rest` into `0`!
          have hr0_all : s5OpDF op + (rest.map s5OpDF).sum ≤ r0 := by
            clear * - hsum h12' hx hD1; omega
          let pl : List (S5Op × Fin 3) := (op :: rest).map (fun o => (o, (0 : Fin 3)))
          have hpl_map : pl.map Prod.fst = op :: rest := by simp [pl, List.map_map, Function.comp_def]
          have hpl_s0 : (pl.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum =
              s5OpDF op + (rest.map s5OpDF).sum := by simp [pl, List.map_map, Function.comp_def]
          have hpl_s1 : (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
            simp [pl, List.map_map, Function.comp_def, h01]
          have hpl_s2 : (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 := by
            simp [pl, List.map_map, Function.comp_def, h02]
          exact ⟨pl, hpl_map, by rw [hpl_s0]; exact hr0_all, by rw [hpl_s1]; exact Nat.zero_le _,
            by rw [hpl_s2]; exact Nat.zero_le _, Or.inr ⟨by rw [hpl_s1]; clear * - h12' hx; omega,
              by rw [hpl_s2]; clear * - h12' hx; omega⟩⟩
        · -- Either `s5OpDF op ≤ r1` or `s5OpDF op ≤ r2`: put `op` into `max(r1, r2)` (ties to `1`)!
          by_cases hge12 : r2 ≤ r1
          · have hr1_ge : s5OpDF op ≤ r1 := by clear * - h12' hge12; omega
            rcases ih hpos_r hbd_r (r0 := r0) (r1 := r1 - s5OpDF op) (r2 := r2) hr0
              (by clear * - hsum hr1_ge; omega) (by clear * - h1_big hr1_ge; omega)
              (by clear * - hge12 hr0 hx hr1_ge; omega) with ⟨pl, hmap, hs0, hs1, hs2, hres⟩
            refine ⟨(op, 1) :: pl, by simp [hmap], by simpa using hs0,
              by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs1 hr1_ge; omega,
              by simpa using hs2, ?_⟩
            simp only [List.map_cons, List.sum_cons, ↓reduceIte, h10, h12, zero_add]
            have h1eq : r1 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
                (r1 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := by
              clear * - hs1 hr1_ge; omega
            rw [h1eq]
            rcases hres with ⟨hA, hB, hC, hD⟩ | hE
            · exact Or.inl ⟨hA, hB, hC, fun _ => hD (by clear * - h1_big hxp hr1_ge; omega)⟩
            · exact Or.inr hE
          · have hr2_ge : s5OpDF op ≤ r2 := by clear * - h12' hge12; omega
            rcases ih hpos_r hbd_r (r0 := r0) (r1 := r1) (r2 := r2 - s5OpDF op) hr0
              (by clear * - hsum hr2_ge; omega) (by clear * - hge12 hr0 hx hr2_ge; omega)
              (by clear * - h2_big hr2_ge; omega) with ⟨pl, hmap, hs0, hs1, hs2, hres⟩
            refine ⟨(op, 2) :: pl, by simp [hmap], by simpa using hs0, by simpa using hs1,
              by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs2 hr2_ge; omega, ?_⟩
            simp only [List.map_cons, List.sum_cons, ↓reduceIte, h20, h21, zero_add]
            have h2eq : r2 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
                (r2 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := by
              clear * - hs2 hr2_ge; omega
            rw [h2eq]
            rcases hres with ⟨hA, hB, hC, hD⟩ | hE
            · exact Or.inl ⟨hA, hB, hC, fun _ => hD (by clear * - hge12 hr0 hx hr2_ge; omega)⟩
            · exact Or.inr hE

private lemma s5_place_ops_2_d1_bal (ops : List S5Op)
    (hbd : ∀ op ∈ ops, s5OpDF op ≤ 1) :
    ∀ {r1 r2 : ℕ},
      (ops.map s5OpDF).sum ≤ r1 + r2 →
      r1 ≤ r2 + (ops.map s5OpDF).sum + 1 →
      r2 ≤ r1 + (ops.map s5OpDF).sum + 1 →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (∀ z ∈ placed, z.2 = 1 ∨ z.2 = 2) ∧
        let s1 := (placed.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
        let s2 := (placed.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
        s1 ≤ r1 ∧ s2 ≤ r2 ∧ (r1 - s1) ≤ (r2 - s2) + 1 ∧ (r2 - s2) ≤ (r1 - s1) + 1 := by
  induction ops with
  | nil =>
    intro r1 r2 _ h1 h2
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h1 h2
    exact ⟨[], rfl, fun _ h => by simp at h, by simp, by simp, by simpa using h1, by simpa using h2⟩
  | cons op rest ih =>
    intro r1 r2 hsum h1 h2
    have hx : s5OpDF op ≤ 1 := hbd op (by simp)
    have hbd_r : ∀ o ∈ rest, s5OpDF o ≤ 1 := fun o ho => hbd o (by simp [ho])
    simp only [List.map_cons, List.sum_cons] at hsum h1 h2
    by_cases hge : r2 ≤ r1
    · have hr1 : s5OpDF op ≤ r1 := by clear * - hsum hge hx; omega
      rcases ih hbd_r (r1 := r1 - s5OpDF op) (r2 := r2)
        (by clear * - hsum hr1; omega) (by clear * - h1 hr1; omega)
        (by clear * - hge hx hr1; omega) with ⟨pl, hmap, ht, hs1, hs2, hb1, hb2⟩
      refine ⟨(op, 1) :: pl, by simp [hmap],
        fun z hz => by rcases List.mem_cons.mp hz with rfl | h; exacts [Or.inl rfl, ht z h],
        by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs1 hr1; omega,
        by simpa using hs2, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have heq : r1 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (r1 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := by
          clear * - hs1 hr1; omega
        simpa [heq] using hb1
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have heq : r1 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (r1 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := by
          clear * - hs1 hr1; omega
        simpa [heq] using hb2
    · have hr2 : s5OpDF op ≤ r2 := by clear * - hsum hge hx; omega
      rcases ih hbd_r (r1 := r1) (r2 := r2 - s5OpDF op)
        (by clear * - hsum hr2; omega) (by clear * - hge hx hr2; omega)
        (by clear * - h2 hr2; omega) with ⟨pl, hmap, ht, hs1, hs2, hb1, hb2⟩
      refine ⟨(op, 2) :: pl, by simp [hmap],
        fun z hz => by rcases List.mem_cons.mp hz with rfl | h; exacts [Or.inr rfl, ht z h],
        by simpa using hs1,
        by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - hs2 hr2; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have heq : r2 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
            (r2 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := by
          clear * - hs2 hr2; omega
        simpa [heq] using hb1
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have heq : r2 - (s5OpDF op + (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
            (r2 - s5OpDF op) - (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := by
          clear * - hs2 hr2; omega
        simpa [heq] using hb2

private lemma s5_build_b_fn_l2_1 {M l₁ l₃ : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl3 : 1 ≤ l₃) (hl13 : l₁ + l₃ = M + 1)
    (b0 : S5Item) (P1 P3 : List S5Item)
    (hP1l : P1.length = l₁ - 1) (hP3l : P3.length = l₃ - 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0 : pl0.map Prod.fst = b0.ops)
    (hpl1 : pl1.map Prod.fst = (P1.map S5Item.ops).flatten)
    (hpl3 : pl3.map Prod.fst = (P3.map S5Item.ops).flatten)
    (hpl1_f : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_f : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) :
    ∃ (b_fn : Fin M → S5Item) (wOps : Fin M → List (S5Op × Fin 3)),
      (List.ofFn b_fn : Multiset S5Item) = b0 ::ₘ ((P1 : Multiset S5Item) + (P3 : Multiset S5Item)) ∧
      b_fn ⟨0, by omega⟩ = b0 ∧
      (∀ i, (wOps i).map Prod.fst = (b_fn i).ops) ∧
      (∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ 1 i op.2) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), ((b_fn i).deg - 2)) =
        (P1.map (fun it : S5Item => it.deg - 2)).sum ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), ((b_fn i).deg - 2)) =
        (P3.map (fun it : S5Item => it.deg - 2)).sum ∧
      (∀ f : Fin 3,
        (∑ i : Fin M, ((wOps i).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
          ((pl0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
           (pl1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
           (pl3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum)) := by
  rcases s5_unflatten_ops P1 pl1 hpl1 with ⟨per1, hper1_l, hper1_g, hper1_f⟩
  rcases s5_unflatten_ops P3 pl3 hpl3 with ⟨per3, hper3_l, hper3_g, hper3_f⟩
  let allB : List S5Item := b0 :: (P1 ++ P3)
  let allO : List (List (S5Op × Fin 3)) := pl0 :: (per1 ++ per3)
  have hallB_l : allB.length = M := by simp [allB, hP1l, hP3l]; omega
  have hallO_l : allO.length = M := by simp [allO, hper1_l, hper3_l, hP1l, hP3l]; omega
  let b_fn : Fin M → S5Item := fun i => allB[i.val]'(by omega)
  let wOps : Fin M → List (S5Op × Fin 3) := fun i => allO[i.val]'(by omega)
  have hofFn_allB : List.ofFn b_fn = allB := by
    apply List.ext_getElem; simp [hallB_l]; intro k h1 h2; simp [b_fn]
  have hofFn_allO : List.ofFn wOps = allO := by
    apply List.ext_getElem; simp [hallO_l]; intro k h1 h2; simp [wOps]
  refine ⟨b_fn, wOps, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hofFn_allB]; simp only [allB, ← Multiset.cons_coe, Multiset.coe_add]
  · intro i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => exact hpl0
    | succ j =>
      simp only [wOps, b_fn, allO, allB, List.getElem_cons_succ]
      by_cases hj : j < l₁ - 1
      · have h1 : (per1 ++ per3)[j]'(by simp [hper1_l, hper3_l, hP1l, hP3l]; omega) =
            per1[j]'(by omega) := List.getElem_append_left (by omega)
        have h2 : (P1 ++ P3)[j]'(by simp [hP1l, hP3l]; omega) =
            P1[j]'(by omega) := List.getElem_append_left (by omega)
        rw [h1, h2]; exact hper1_g j (by omega)
      · have h1 : (per1 ++ per3)[j]'(by simp [hper1_l, hper3_l, hP1l, hP3l]; omega) =
            per3[j - per1.length]'(by omega) := List.getElem_append_right (by omega)
        have h2 : (P1 ++ P3)[j]'(by simp [hP1l, hP3l]; omega) =
            P3[j - P1.length]'(by omega) := List.getElem_append_right (by omega)
        rw [h1, h2]; simpa [hper1_l] using hper3_g (j - P1.length) (by omega)
  · intro i op hop
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ j =>
      simp only [wOps, allO, List.getElem_cons_succ] at hop
      by_cases hj : j < l₁ - 1
      · have h1 : (per1 ++ per3)[j]'(by simp [hper1_l, hper3_l, hP1l, hP3l]; omega) =
            per1[j]'(by omega) := List.getElem_append_left (by omega)
        rw [h1] at hop
        have hmem : op ∈ pl1 := by
          rw [← hper1_f]; exact List.mem_flatten.mpr ⟨per1[j]'(by omega), List.getElem_mem _, hop⟩
        right; left; refine ⟨by dsimp only; omega, ?_⟩
        rcases hpl1_f op hmem with h0 | h1'
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by simp [h1'])
      · have h1 : (per1 ++ per3)[j]'(by simp [hper1_l, hper3_l, hP1l, hP3l]; omega) =
            per3[j - per1.length]'(by omega) := List.getElem_append_right (by omega)
        rw [h1] at hop
        have hmem : op ∈ pl3 := by
          rw [← hper3_f]; exact List.mem_flatten.mpr ⟨per3[j - per1.length]'(by omega), List.getElem_mem _, hop⟩
        right; right; right; refine ⟨by dsimp only; omega, ?_⟩
        rcases hpl3_f op hmem with h0 | h2'
        · exact Or.inr (by simp [h0])
        · exact Or.inl (by simp [h2'])
  · have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), ((b_fn i).deg - 2) =
        ∑ j : Fin (l₁ - 1), ((P1[j.val]'(by omega)).deg - 2) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 hi1 i2 hi2 h
        have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
        have hv := congrArg Fin.val h; exact Fin.ext (by dsimp only at hv; omega)
      · intro j _
        have hj := j.isLt
        refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have hget : b_fn i = P1[i.val - 1]'(by omega) := by
          rcases i with ⟨k, hk⟩
          cases k with
          | zero => simp at h1
          | succ m =>
            simp only [b_fn, allB, List.getElem_cons_succ, Nat.add_sub_cancel]
            exact List.getElem_append_left (by simp at h1; omega)
        rw [hget]
    rw [hbij, Fin.sum_univ_def]
    have hL : (List.finRange (l₁ - 1)).map (fun j : Fin (l₁ - 1) => (P1[j.val]'(by omega)).deg - 2) =
        P1.map (fun it : S5Item => it.deg - 2) := by
      apply List.ext_getElem; simp [hP1l]; intro k h1 h2; simp
    rw [hL]
  · have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val), ((b_fn i).deg - 2) =
        ∑ j : Fin (l₃ - 1), ((P3[j.val]'(by omega)).deg - 2) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val - l₁, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 hi1 i2 hi2 h
        have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
        have hv := congrArg Fin.val h; exact Fin.ext (by dsimp only at hv; omega)
      · intro j _
        have hj := j.isLt
        refine ⟨⟨l₁ + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have hget : b_fn i = P3[i.val - l₁]'(by omega) := by
          rcases i with ⟨k, hk⟩
          cases k with
          | zero => simp at h1; omega
          | succ m =>
            simp only [b_fn, allB, List.getElem_cons_succ]
            have hge : P1.length ≤ m := by simp at h1; omega
            rw [List.getElem_append_right hge]; congr 1; omega
        rw [hget]
    rw [hbij, Fin.sum_univ_def]
    have hL : (List.finRange (l₃ - 1)).map (fun j : Fin (l₃ - 1) => (P3[j.val]'(by omega)).deg - 2) =
        P3.map (fun it : S5Item => it.deg - 2) := by
      apply List.ext_getElem; simp [hP3l]; intro k h1 h2; simp
    rw [hL]
  · intro f
    rw [Fin.sum_univ_def]
    have hmap : (List.finRange M).map (fun i : Fin M => ((wOps i).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        allO.map (fun L => (L.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
      apply List.ext_getElem; simp [hallO_l]; intro k h1 h2; simp [wOps]
    rw [hmap]
    simp only [allO, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    rw [s5_unflatten_face_sum per1 f, s5_unflatten_face_sum per3 f, hper1_f, hper3_f]; omega

private lemma s5_desc_sub_sum_le_take :
    ∀ (L : List ℕ) (k : ℕ) (P Q : List ℕ),
      List.Pairwise (· ≥ ·) L →
      P.length = k →
      (P : Multiset ℕ) + (Q : Multiset ℕ) = (L : Multiset ℕ) →
      P.sum ≤ (L.take k).sum := by
  intro L
  induction L with
  | nil =>
    intro k P Q _ hPl hms
    have hP0 : P = [] := by
      have hc := congrArg Multiset.card hms; simp at hc; exact hc.1
    subst hP0; simp
  | cons a rest ih =>
    intro k P Q hpw hPl hms
    rcases List.pairwise_cons.mp hpw with ⟨ha_ge, hpw_r⟩
    cases k with
    | zero =>
      have hP0 : P = [] := List.eq_nil_of_length_eq_zero hPl
      subst hP0; simp
    | succ k' =>
      simp only [List.take_succ_cons, List.sum_cons]
      have ha_mem : a ∈ (P : Multiset ℕ) + (Q : Multiset ℕ) := by rw [hms]; simp
      rcases Multiset.mem_add.mp ha_mem with haP | haQ
      · have haPl : a ∈ P := Multiset.mem_coe.mp haP
        let P' := P.erase a
        have hP'_len : P'.length = k' := by
          change (P.erase a).length = k'
          rw [List.length_erase_of_mem haPl]; omega
        have hP'_ms : a ::ₘ (P' : Multiset ℕ) = (P : Multiset ℕ) := by
          simpa [P'] using Multiset.cons_erase haP
        have hP'_sum : a + P'.sum = P.sum := by
          have := congrArg Multiset.sum hP'_ms; simpa using this
        have hms' : (P' : Multiset ℕ) + (Q : Multiset ℕ) = (rest : Multiset ℕ) := by
          apply (Multiset.cons_inj_right a).mp
          calc a ::ₘ ((P' : Multiset ℕ) + (Q : Multiset ℕ))
              = (a ::ₘ (P' : Multiset ℕ)) + (Q : Multiset ℕ) := by rw [Multiset.cons_add]
            _ = (P : Multiset ℕ) + (Q : Multiset ℕ) := by rw [hP'_ms]
            _ = a ::ₘ (rest : Multiset ℕ) := by simpa using hms
        have hih := ih k' P' Q hpw_r hP'_len hms'
        omega
      · have haQl : a ∈ Q := Multiset.mem_coe.mp haQ
        cases P with
        | nil => simp at hPl
        | cons x P' =>
          have hx_mem : x ∈ (a :: rest) := by
            have : x ∈ (x :: P' : Multiset ℕ) + (Q : Multiset ℕ) :=
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (by simp)))
            rw [hms] at this; exact Multiset.mem_coe.mp this
          have hxa : x ≤ a := by
            rcases List.mem_cons.mp hx_mem with rfl | hx_r
            · exact le_rfl
            · exact ha_ge x hx_r
          let Q' := x :: Q.erase a
          have haQ_ms : a ::ₘ ((Q.erase a : List ℕ) : Multiset ℕ) = (Q : Multiset ℕ) := by
            simpa using Multiset.cons_erase haQ
          have hms' : (P' : Multiset ℕ) + (Q' : Multiset ℕ) = (rest : Multiset ℕ) := by
            apply (Multiset.cons_inj_right a).mp
            have h1 : a ::ₘ ((P' : Multiset ℕ) + (Q' : Multiset ℕ)) =
                (x ::ₘ (P' : Multiset ℕ)) + (a ::ₘ ((Q.erase a : List ℕ) : Multiset ℕ)) := by
              simp only [Q', ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
            rw [h1, haQ_ms]; simpa [← Multiset.cons_coe] using hms
          have hP'_len : P'.length = k' := by simp at hPl; omega
          have hih := ih k' P' Q' hpw_r hP'_len hms'
          simp only [List.sum_cons]; omega

private lemma s5_desc_drop_le_split {L P1 P3 : List ℕ} {n1 n3 : ℕ}
    (hpw : List.Pairwise (· ≥ ·) L) (h1 : P1.length = n1) (h3 : P3.length = n3)
    (hms : (P1 : Multiset ℕ) + (P3 : Multiset ℕ) = (L : Multiset ℕ)) :
    (L.drop n3).sum ≤ P1.sum ∧ (L.drop n1).sum ≤ P3.sum := by
  have hsum : P1.sum + P3.sum = L.sum := by
    have := congrArg Multiset.sum hms; simpa using this
  have h3le : P3.sum ≤ (L.take n3).sum :=
    s5_desc_sub_sum_le_take L n3 P3 P1 hpw h3 (by rw [add_comm]; exact hms)
  have h1le : P1.sum ≤ (L.take n1).sum :=
    s5_desc_sub_sum_le_take L n1 P1 P3 hpw h1 hms
  have htd3 : (L.take n3).sum + (L.drop n3).sum = L.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have htd1 : (L.take n1).sum + (L.drop n1).sum = L.sum := by
    rw [← List.sum_append, List.take_append_drop]
  exact ⟨by omega, by omega⟩

private lemma s5_pair_bal_split {α : Type*} (w v : α → ℕ) :
    ∀ (L : List α) (n1 n3 : ℕ) {X V : ℕ},
      n1 ≤ n3 → n1 + n3 = L.length →
      List.Pairwise (fun a b => w a ≥ w b) L →
      (∀ a ∈ L, w a ≤ X) →
      (∀ a ∈ L, v a ≤ V) →
      ∃ P1 P3 : List α,
        P1.length = n1 ∧ P3.length = n3 ∧
        (P1 : Multiset α) + (P3 : Multiset α) = (L : Multiset α) ∧
        (P1.map w).sum ≤ (P3.map w).sum + X ∧
        ((n3 ≤ n1 + 1 ∨ ∀ a ∈ L.drop (2 * n1), w a = 0) →
          (P3.map w).sum ≤ (P1.map w).sum + X) ∧
        (P1.map v).sum ≤ (P3.map v).sum + V ∧
        (1 ≤ V → (P1.map v).sum + 1 ≤ (P3.map v).sum + V) ∧
        ((n3 ≤ n1 + 1 ∨ ∀ a ∈ L.drop (2 * n1), v a = 0) →
          (P3.map v).sum ≤ (P1.map v).sum + V) ∧
        (∀ a ∈ P1, a ∈ L.take (2 * n1)) ∧
        (∀ k, k ≤ n1 → ∀ c, (∀ a ∈ L.drop (2 * k), a ∈ L.take (2 * n1) → c ≤ v a) →
          (n1 - k) * c ≤ (P1.map v).sum) := by
  intro L
  induction hLn : L.length using Nat.strong_induction_on generalizing L with
  | h m ih =>
    intro n1 n3 X V hn13 hlen hpw hw hv
    rw [← hLn] at hlen
    cases n1 with
    | zero =>
      refine ⟨[], L, rfl, by omega, by simp, by simp, ?_, by simp, fun hV => by simp; omega, ?_, fun _ h => by simp at h, ?_⟩
      · intro hor
        rcases hor with hle | h0
        · cases L with
          | nil => simp
          | cons a tl =>
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
            subst htl; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
            exact hw a (by simp)
        · have hsum0 : (L.map w).sum = 0 := by
            have : ∀ M : List α, (∀ a ∈ M, w a = 0) → (M.map w).sum = 0 := by
              intro M; induction M with
              | nil => intro _; simp
              | cons u us ihu => intro h; simp [h u (by simp), ihu (fun z hz => h z (by simp [hz]))]
            exact this L (by simpa using h0)
          simp [hsum0]
      · intro hor
        rcases hor with hle | h0
        · cases L with
          | nil => simp
          | cons a tl =>
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
            subst htl; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
            exact hv a (by simp)
        · have hsum0 : (L.map v).sum = 0 := by
            have : ∀ M : List α, (∀ a ∈ M, v a = 0) → (M.map v).sum = 0 := by
              intro M; induction M with
              | nil => intro _; simp
              | cons u us ihu => intro h; simp [h u (by simp), ihu (fun z hz => h z (by simp [hz]))]
            exact this L (by simpa using h0)
          simp [hsum0]
      · intro k hk c _; simp
    | succ n1' =>
      cases L with
      | nil => simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => simp at hlen; omega
        | cons b rest =>
          have hpw_a := (List.pairwise_cons.mp hpw).1
          have hpw_b := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1
          have hpw_r := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
          have hwb_le_wa : w b ≤ w a := hpw_a b (by simp)
          have hwa_X : w a ≤ X := hw a (by simp)
          have hva_V : v a ≤ V := hv a (by simp)
          have hvb_V : v b ≤ V := hv b (by simp)
          have hrest_lt : rest.length < m := by rw [← hLn]; simp
          have hrest_w : ∀ x ∈ rest, w x ≤ w b := fun x hx => hpw_b x hx
          have hrest_v : ∀ x ∈ rest, v x ≤ V := fun x hx => hv x (by simp [hx])
          rcases ih rest.length hrest_lt rest rfl n1' (n3 - 1) (X := w b) (V := V) (by omega)
            (by simp at hlen; omega) hpw_r hrest_w hrest_v with
            ⟨P1', P3', h1l, h3l, hms', hw1', hw3', hv1', hv1_str', hv3', htk', hlb'⟩
          have hdrop_eq : (a :: b :: rest).drop (2 * (n1' + 1)) = rest.drop (2 * n1') := by
            have : 2 * (n1' + 1) = (2 * n1') + 2 := by omega
            rw [this]; rfl
          have htake_eq : (a :: b :: rest).take (2 * (n1' + 1)) = a :: b :: rest.take (2 * n1') := by
            have : 2 * (n1' + 1) = (2 * n1') + 2 := by omega
            rw [this]; rfl
          let swap_ab : Bool :=
            if (P1'.map v).sum < (P3'.map v).sum then decide (v a < v b) else decide (v b ≤ v a)
          let x1 := if swap_ab then b else a
          let x3 := if swap_ab then a else b
          have hx_ms : ({x1, x3} : Multiset α) = {a, b} := by
            dsimp only [x1, x3]; split_ifs
            · exact Multiset.pair_comm b a
            · rfl
          have hx_w : w x1 ≤ w a ∧ w x3 ≤ w a ∧ w b ≤ w x1 ∧ w b ≤ w x3 := by
            dsimp only [x1, x3]; split_ifs
            · exact ⟨hwb_le_wa, le_rfl, le_rfl, hwb_le_wa⟩
            · exact ⟨le_rfl, hwb_le_wa, hwb_le_wa, le_rfl⟩
          have hx_in_tk : x1 ∈ (a :: b :: rest).take (2 * (n1' + 1)) := by
            rw [htake_eq]; dsimp only [x1]; split_ifs <;> simp
          have hx_v_bal :
              (v x1 + (P1'.map v).sum) ≤ (v x3 + (P3'.map v).sum) + V ∧
              (1 ≤ V → (v x1 + (P1'.map v).sum) + 1 ≤ (v x3 + (P3'.map v).sum) + V) ∧
              ((P3'.map v).sum ≤ (P1'.map v).sum + V →
                (v x3 + (P3'.map v).sum) ≤ (v x1 + (P1'.map v).sum) + V) := by
            dsimp only [x1, x3, swap_ab]
            by_cases h13 : (P1'.map v).sum < (P3'.map v).sum
            · simp only [h13, ↓reduceIte]
              by_cases hab : v a < v b
              · simp only [hab, decide_true, ↓reduceIte]
                exact ⟨by clear * - h13 hab hva_V hvb_V; omega,
                  fun _ => by clear * - h13 hab hva_V hvb_V; omega,
                  fun h => by clear * - h h13 hab hva_V hvb_V; omega⟩
              · simp only [decide_eq_false hab, Bool.false_eq_true, ↓reduceIte]
                exact ⟨by clear * - h13 hab hva_V hvb_V; omega,
                  fun _ => by clear * - h13 hab hva_V hvb_V; omega,
                  fun h => by clear * - h h13 hab hva_V hvb_V; omega⟩
            · simp only [h13, ↓reduceIte]
              by_cases hba : v b ≤ v a
              · simp only [hba, decide_true, ↓reduceIte]
                exact ⟨by clear * - h13 hba hv1' hva_V hvb_V; omega,
                  fun hV => by have hs := hv1_str' hV; clear * - h13 hba hs hva_V hvb_V; omega,
                  fun _ => by clear * - h13 hba hva_V hvb_V; omega⟩
              · simp only [decide_eq_false hba, Bool.false_eq_true, ↓reduceIte]
                exact ⟨by clear * - h13 hba hv1' hva_V hvb_V; omega,
                  fun hV => by have hs := hv1_str' hV; clear * - h13 hba hs hva_V hvb_V; omega,
                  fun _ => by clear * - h13 hba hva_V hvb_V; omega⟩
          refine ⟨x1 :: P1', x3 :: P3', by simp [h1l], by simp [h3l]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · calc ((x1 :: P1' : List α) : Multiset α) + ((x3 :: P3' : List α) : Multiset α)
                = ({x1, x3} : Multiset α) + ((P1' : Multiset α) + (P3' : Multiset α)) := by
                    simp only [← Multiset.cons_coe, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
              _ = ({a, b} : Multiset α) + (rest : Multiset α) := by rw [hx_ms, hms']
              _ = ((a :: b :: rest : List α) : Multiset α) := by
                    simp only [← Multiset.cons_coe, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          · simp only [List.map_cons, List.sum_cons]
            clear * - hw1' hx_w hwa_X; omega
          · intro hor
            have hor' : n3 - 1 ≤ n1' + 1 ∨ ∀ z ∈ rest.drop (2 * n1'), w z = 0 := by
              rw [hdrop_eq] at hor; rcases hor with h | h; exacts [Or.inl (by omega), Or.inr h]
            have h3' := hw3' hor'
            simp only [List.map_cons, List.sum_cons]
            clear * - h3' hx_w hwa_X; omega
          · simp only [List.map_cons, List.sum_cons]; exact hx_v_bal.1
          · intro hV; simp only [List.map_cons, List.sum_cons]; exact hx_v_bal.2.1 hV
          · intro hor
            have hor' : n3 - 1 ≤ n1' + 1 ∨ ∀ z ∈ rest.drop (2 * n1'), v z = 0 := by
              rw [hdrop_eq] at hor; rcases hor with h | h; exacts [Or.inl (by omega), Or.inr h]
            simp only [List.map_cons, List.sum_cons]; exact hx_v_bal.2.2 (hv3' hor')
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hx_in_tk
            · rw [htake_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (htk' z hzr))
          · intro k hk c hc
            cases k with
            | zero =>
              have hx1_ge : c ≤ v x1 := by
                have hmem : x1 ∈ (a :: b :: rest).drop 0 := by
                  simp only [List.drop_zero]; dsimp only [x1]; split_ifs <;> simp
                exact hc x1 hmem hx_in_tk
              have hrest_c : ∀ z ∈ rest.drop 0, z ∈ rest.take (2 * n1') → c ≤ v z := by
                intro z hz1 hz2
                exact hc z (by simpa using List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz1))
                  (by rw [htake_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz2))
              have hih_c := hlb' 0 (Nat.zero_le _) c hrest_c
              rw [Nat.sub_zero] at hih_c
              simp only [List.map_cons, List.sum_cons, Nat.sub_zero]
              rw [Nat.succ_mul]; omega
            | succ k' =>
              have hrest_c : ∀ z ∈ rest.drop (2 * k'), z ∈ rest.take (2 * n1') → c ≤ v z := by
                intro z hz1 hz2
                have hdrop_k : (a :: b :: rest).drop (2 * (k' + 1)) = rest.drop (2 * k') := by
                  have : 2 * (k' + 1) = (2 * k') + 2 := by omega
                  rw [this]; rfl
                exact hc z (by rw [hdrop_k]; exact hz1)
                  (by rw [htake_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz2))
              have hih_c := hlb' k' (by omega) c hrest_c
              have hsub : n1' + 1 - (k' + 1) = n1' - k' := by omega
              rw [hsub]; simp only [List.map_cons, List.sum_cons]; omega

private lemma s5_pack_m3y3_bal {c3 c2 m0 m1 m2 eb0 eb1 eb3 : ℕ}
    (hc3 : 1 ≤ c3) (hsum_m : m0 + m1 + m2 = 3 * c3 + 2 * c2 + 3)
    (hsum_eb : eb0 + eb1 + eb3 = c3 + c2 + 1)
    (heb13 : eb3 ≤ eb1) (heb10 : eb1 ≤ eb0 + 1)
    (hbal1 : m1 ≤ m0 + m2) (hbal2 : m2 ≤ m0 + m1)
    (hnot222 : ¬ (m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2))
    (h1m0 : 1 ≤ m0) :
    ∃ a0 a1 a2 bb0 bb1 bb2 : ℕ,
      a0 + a1 + a2 = c3 ∧ bb0 + bb1 + bb2 = c2 ∧
      3 * a0 + 2 * bb0 ≤ m0 ∧ 3 * a1 + 2 * bb1 ≤ m1 ∧ 3 * a2 + 2 * bb2 ≤ m2 ∧
      eb1 + (a2 + bb2) ≤ c3 + c2 + 1 ∧ eb3 + (a1 + bb1) ≤ c3 + c2 + 1 ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + (m1 - 3 * a1 - 2 * bb1) ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + (m2 - 3 * a2 - 2 * bb2) ∧
      eb1 + 1 ≤ (m0 - 2 * a0 - bb0) + (m1 - 2 * a1 - bb1) ∧
      eb3 + 1 ≤ (m0 - 2 * a0 - bb0) + (m2 - 2 * a2 - bb2) := by
  have hdiv3 : c3 ≤ m0 / 3 + m1 / 3 + m2 / 3 := by clear * - hsum_m hnot222; omega
  obtain ⟨a2, ha2_eq⟩ : ∃ x, x = min c3 (m2 / 3) := ⟨_, rfl⟩
  obtain ⟨a1, ha1_eq⟩ : ∃ x, x = min (c3 - a2) (m1 / 3) := ⟨_, rfl⟩
  obtain ⟨a0, ha0_eq⟩ : ∃ x, x = c3 - a2 - a1 := ⟨_, rfl⟩
  have ha2_le_c : a2 ≤ c3 := ha2_eq ▸ Nat.min_le_left _ _
  have h3a2 : 3 * a2 ≤ m2 := by have := ha2_eq ▸ Nat.min_le_right c3 (m2 / 3); clear * - this; omega
  have ha2_sat : a2 = c3 ∨ m2 < 3 * a2 + 3 := by
    have : a2 = c3 ∨ a2 = m2 / 3 := by
      rcases le_total c3 (m2 / 3) with h | h
      · exact Or.inl (by rw [ha2_eq, min_eq_left h])
      · exact Or.inr (by rw [ha2_eq, min_eq_right h])
    rcases this with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
  have ha1_le : a1 ≤ c3 - a2 := ha1_eq ▸ Nat.min_le_left _ _
  have h3a1 : 3 * a1 ≤ m1 := by have := ha1_eq ▸ Nat.min_le_right (c3 - a2) (m1 / 3); clear * - this; omega
  have ha1_sat : a1 = c3 - a2 ∨ m1 < 3 * a1 + 3 := by
    have : a1 = c3 - a2 ∨ a1 = m1 / 3 := by
      rcases le_total (c3 - a2) (m1 / 3) with h | h
      · exact Or.inl (by rw [ha1_eq, min_eq_left h])
      · exact Or.inr (by rw [ha1_eq, min_eq_right h])
    rcases this with h | h; exact Or.inl h; exact Or.inr (by clear * - h; omega)
  have ha_sum : a0 + a1 + a2 = c3 := by clear * - ha2_le_c ha1_le ha0_eq; omega
  have h3a0 : 3 * a0 ≤ m0 := by
    rcases ha2_sat with h2 | h2
    · clear * - ha_sum h2 ha2_le_c; omega
    · rcases ha1_sat with h1 | h1
      · clear * - ha_sum h1 ha2_le_c; omega
      · clear * - hdiv3 ha_sum h2 h1 h3a2 h3a1; omega
  obtain ⟨r0, hr0⟩ : ∃ x, x = m0 - 3 * a0 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, x = m1 - 3 * a1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = m2 - 3 * a2 := ⟨_, rfl⟩
  have hr_sum : r0 + r1 + r2 = 2 * c2 + 3 := by clear * - hsum_m ha_sum h3a0 h3a1 h3a2 hr0 hr1 hr2; omega
  have hdiv2 : c2 ≤ r0 / 2 + r1 / 2 + r2 / 2 := by clear * - hr_sum; omega
  obtain ⟨bb1, hbb1_eq⟩ : ∃ x, x = min c2 (r1 / 2) := ⟨_, rfl⟩
  obtain ⟨bb2, hbb2_eq⟩ : ∃ x, x = min (c2 - bb1) (r2 / 2) := ⟨_, rfl⟩
  obtain ⟨bb0, hbb0_eq⟩ : ∃ x, x = c2 - bb1 - bb2 := ⟨_, rfl⟩
  have hbb1_le : bb1 ≤ c2 := hbb1_eq ▸ Nat.min_le_left _ _
  have h2bb1 : 2 * bb1 ≤ r1 := by have := hbb1_eq ▸ Nat.min_le_right c2 (r1 / 2); clear * - this; omega
  have hbb1_sat : bb1 = c2 ∨ r1 < 2 * bb1 + 2 := by
    rcases le_total c2 (r1 / 2) with h | h
    · exact Or.inl (by rw [hbb1_eq, min_eq_left h])
    · have : bb1 = r1 / 2 := by rw [hbb1_eq, min_eq_right h]
      exact Or.inr (by clear * - this; omega)
  have hbb2_le : bb2 ≤ c2 - bb1 := hbb2_eq ▸ Nat.min_le_left _ _
  have h2bb2 : 2 * bb2 ≤ r2 := by have := hbb2_eq ▸ Nat.min_le_right (c2 - bb1) (r2 / 2); clear * - this; omega
  have hbb2_sat : bb2 = c2 - bb1 ∨ r2 < 2 * bb2 + 2 := by
    rcases le_total (c2 - bb1) (r2 / 2) with h | h
    · exact Or.inl (by rw [hbb2_eq, min_eq_left h])
    · have : bb2 = r2 / 2 := by rw [hbb2_eq, min_eq_right h]
      exact Or.inr (by clear * - this; omega)
  have hbb_sum : bb0 + bb1 + bb2 = c2 := by clear * - hbb1_le hbb2_le hbb0_eq; omega
  have h2bb0 : 2 * bb0 ≤ r0 := by
    rcases hbb1_sat with h1 | h1
    · clear * - hbb_sum h1 hbb1_le; omega
    · rcases hbb2_sat with h2 | h2
      · clear * - hbb_sum h2 hbb1_le; omega
      · clear * - hdiv2 hbb_sum h1 h2 h2bb1 h2bb2; omega
  obtain ⟨e0, he0⟩ : ∃ x, x = r0 - 2 * bb0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x, x = r1 - 2 * bb1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x, x = r2 - 2 * bb2 := ⟨_, rfl⟩
  have he_sum : e0 + e1 + e2 = 3 := by clear * - hr_sum hbb_sum h2bb0 h2bb1 h2bb2 he0 he1 he2; omega
  have he1_le2 : e1 ≤ 2 := by
    by_contra hlt; have he13 : e1 = 3 := by clear * - he_sum hlt; omega
    have hr1_ge3 : 3 ≤ r1 := by clear * - he1 he13; omega
    have hbb1_c2 : bb1 = c2 := by rcases hbb1_sat with h | h; exact h; clear * - h he1 he13; omega
    have ha1_lt : 3 * a1 + 3 ≤ m1 := by clear * - hr1 hr1_ge3 h3a1; omega
    have ha0_0 : a0 = 0 := by
      rcases ha1_sat with h | h
      · clear * - ha_sum h ha2_le_c; omega
      · clear * - h ha1_lt; omega
    clear * - hr0 h3a0 ha0_0 he0 he_sum he13 hbb_sum hbb1_c2 h1m0; omega
  have he2_le2 : e2 ≤ 2 := by
    by_contra hlt; have he23 : e2 = 3 := by clear * - he_sum hlt; omega
    have hr2_ge3 : 3 ≤ r2 := by clear * - he2 he23; omega
    have ha2_lt : 3 * a2 + 3 ≤ m2 := by clear * - hr2 hr2_ge3 h3a2; omega
    have ha2_c3 : a2 = c3 := by rcases ha2_sat with h | h; exact h; clear * - h ha2_lt; omega
    have ha0_0 : a0 = 0 := by clear * - ha_sum ha2_c3; omega
    have hbb0_0 : bb0 = 0 := by
      rcases hbb2_sat with h | h
      · clear * - hbb_sum h hbb1_le; omega
      · clear * - h he2 he23; omega
    clear * - hr0 h3a0 ha0_0 he0 he_sum he23 hbb0_0 h1m0; omega
  have hK := s3_par3_nmod2_K_aux ha_sum hbb_sum hsum_m hbal1 hbal2 h3a0 h3a1 h3a2
    (hr0 ▸ h2bb0) (hr1 ▸ h2bb1) (hr2 ▸ h2bb2)
    (by clear * - he1 he1_le2 hr1; omega) (by clear * - he2 he2_le2 hr2; omega)
    hsum_eb heb13 heb10
  dsimp only at hK
  have h3_bounds : eb3 + (a1 + bb1) ≤ c3 + c2 + 1 ∧
      eb3 + 1 ≤ (m0 - 2 * a0 - bb0) + (m2 - 2 * a2 - bb2) := by
    have hK2 := hK.2.1
    have h1 := le_trans hK2 (Nat.min_le_left _ _)
    have h2 := le_trans hK2 (Nat.min_le_right _ _)
    exact ⟨by clear * - h1 hsum_eb hbb_sum ha_sum; omega,
      by clear * - h2 h3a0 h3a2 hr0 hr2 h2bb0 h2bb2 he_sum he1_le2 he0 he2; omega⟩
  have h2_bounds : eb1 + (a2 + bb2) ≤ c3 + c2 + 1 ∧
      eb1 + 1 ≤ (m0 - 2 * a0 - bb0) + (m1 - 2 * a1 - bb1) := by
    have h2eb1 : 2 * eb1 ≤ c3 + c2 + 2 - eb3 := by clear * - hsum_eb heb10; omega
    have hm2_ineq : 3 * a2 + 2 * bb2 + e2 ≤ 3 * (c3 - a2) + 2 * (c2 - bb2) + (3 - e2) := by
      clear * - hbal2 ha_sum hbb_sum h3a0 h3a1 h3a2 hr0 hr1 hr2 h2bb0 h2bb1 h2bb2 he0 he1 he2 he_sum; omega
    have hM2_eq : (m0 - 2 * a0 - bb0) + (m1 - 2 * a1 - bb1) = (c3 + c2 + 3) - (a2 + bb2 + e2) := by
      clear * - hsum_m ha_sum hbb_sum h3a0 h3a1 h3a2 hr0 hr1 hr2 h2bb0 h2bb1 h2bb2 he0 he1 he2 he_sum; omega
    rw [hM2_eq]
    by_cases hbb2_0 : bb2 = 0
    · rcases ha2_sat with ha2c | ha2m
      · -- `bb2 = 0, a2 = c3`: `3 * c3 + e2 ≤ 2 * c2 + (3 - e2)`!
        clear * - hc3 hsum_eb heb13 heb10 h2eb1 hm2_ineq hbb2_0 ha2c he2_le2; omega
      · clear * - hc3 hsum_eb heb13 heb10 h2eb1 hm2_ineq hbb2_0 he2_le2 ha_sum; omega
    · have he1_le1 : e1 ≤ 1 := by
        rcases hbb1_sat with h | h
        · clear * - h hbb_sum hbb2_0; omega
        · clear * - h he1; omega
      rcases ha2_sat with ha2c | ha2m
      · -- `bb2 ≥ 1, a2 = c3`: `e0 + e2 ≥ 2` and `3*c3 + 2*bb2 + e2 ≤ 2*(c2 - bb2) + (3 - e2)`.
        by_cases he2_2 : e2 = 2
        · have hbb0_0 : bb0 = 0 := by
            rcases hbb2_sat with h | h
            · clear * - h hbb_sum hbb1_le; omega
            · clear * - h he2 he2_2; omega
          have he0_pos : 1 ≤ e0 := by
            have ha0_0 : a0 = 0 := by clear * - ha_sum ha2c; omega
            clear * - h1m0 hr0 h3a0 ha0_0 hbb0_0 he0; omega
          have he1_0 : e1 = 0 := by clear * - he_sum he2_2 he0_pos; omega
          clear * - hc3 hsum_eb heb13 heb10 h2eb1 hm2_ineq hbb2_0 ha2c he2_2; omega
        · clear * - hc3 hsum_eb heb13 heb10 h2eb1 hm2_ineq hbb2_0 ha2c he2_le2 he2_2; omega
      · -- `bb2 ≥ 1, m2 < 3*a2 + 3`: `r2 = 2, bb2 = 1, e2 = 0`!
        have hbb2_1 : bb2 = 1 ∧ e2 = 0 := by
          clear * - hbb2_0 ha2m hr2 h3a2 h2bb2 he2; omega
        clear * - hc3 hsum_eb heb13 heb10 h2eb1 hm2_ineq hbb2_1 ha_sum hbb_sum; omega
  exact ⟨a0, a1, a2, bb0, bb1, bb2, ha_sum, hbb_sum,
    by clear * - h3a0 hr0 h2bb0; omega,
    by clear * - h3a1 hr1 h2bb1; omega,
    by clear * - h3a2 hr2 h2bb2; omega,
    h2_bounds.1, h3_bounds.1,
    by clear * - he_sum he2_le2 hr0 hr1 he0 he1; omega,
    by clear * - he_sum he1_le2 hr0 hr2 he0 he2; omega,
    h2_bounds.2, h3_bounds.2⟩

private lemma s5_move_one_op_face (pl : List (S5Op × Fin 3)) (f f' : Fin 3) (hne : f ≠ f')
    (h12 : ∀ z ∈ pl, 1 ≤ s5OpDF z.1 ∧ s5OpDF z.1 ≤ 2)
    (hpos : 0 < (pl.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) :
    ∃ (pl' : List (S5Op × Fin 3)) (d : ℕ),
      1 ≤ d ∧ d ≤ 2 ∧
      pl'.map Prod.fst = pl.map Prod.fst ∧
      (∀ z ∈ pl', z.2 = f' ∨ ∃ w ∈ pl, w.2 = z.2) ∧
      (∀ g : Fin 3,
        (pl'.map (fun z : S5Op × Fin 3 => if z.2 = g then s5OpDF z.1 else 0)).sum + (if g = f then d else 0) =
        (pl.map (fun z : S5Op × Fin 3 => if z.2 = g then s5OpDF z.1 else 0)).sum + (if g = f' then d else 0)) := by
  induction pl with
  | nil => simp at hpos
  | cons a rest ih =>
    have ha := h12 a (by simp)
    have hr : ∀ z ∈ rest, 1 ≤ s5OpDF z.1 ∧ s5OpDF z.1 ≤ 2 := fun z hz => h12 z (by simp [hz])
    by_cases haf : a.2 = f
    · refine ⟨(a.1, f') :: rest, s5OpDF a.1, ha.1, ha.2, by simp, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Or.inl rfl
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hzr, rfl⟩
      · intro g
        simp only [List.map_cons, List.sum_cons, haf]
        by_cases hgf : g = f
        · subst hgf; simp [hne, hne.symm]; omega
        · by_cases hgf' : g = f'
          · subst hgf'; simp [hne, hne.symm]; omega
          · simp [hgf, hgf', Ne.symm hgf, Ne.symm hgf']
    · have hpos_r : 0 < (rest.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum := by
        simp only [List.map_cons, List.sum_cons, if_neg haf, zero_add] at hpos; exact hpos
      rcases ih hr hpos_r with ⟨pl', d, hd1, hd2, hmap, hfaces, hsums⟩
      refine ⟨a :: pl', d, hd1, hd2, by simp [hmap], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Or.inr ⟨z, by simp, rfl⟩
        · rcases hfaces z hzr with h | ⟨w, hw, hw2⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hw2⟩
      · intro g
        have hg := hsums g
        simp only [List.map_cons, List.sum_cons]; omega

private lemma s5_pack_m3y3_2bin {c3 c2 m0 m_big m_small : ℕ}
    (_hc3 : 1 ≤ c3) (hsum : m0 + m_big + m_small = 3 * c3 + 2 * c2 + 3)
    (hms : m_small ≤ 1) (hm0 : 1 ≤ m0) :
    ∃ a0 ab bb0 bbb : ℕ,
      a0 + ab = c3 ∧ bb0 + bbb = c2 ∧
      3 * a0 + 2 * bb0 ≤ m0 ∧ 3 * ab + 2 * bbb ≤ m_big ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + m_small ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + (m_big - 3 * ab - 2 * bbb) := by
  have hm0b : 3 * c3 + 2 * c2 + 2 ≤ m0 + m_big := by clear * - hsum hms; omega
  have hdiv3 : c3 ≤ m_big / 3 + m0 / 3 ∨ (m0 % 3 = 2 ∧ m_big % 3 = 2 ∧ c2 = 0 ∧ m_small = 1) := by
    clear * - hsum hms; omega
  rcases hdiv3 with h3ok | ⟨hm0_2, hmb_2, hc2_0, hms_1⟩
  · obtain ⟨ab, hab_eq⟩ : ∃ x, x = min c3 (m_big / 3) := ⟨_, rfl⟩
    obtain ⟨a0, ha0_eq⟩ : ∃ x, x = c3 - ab := ⟨_, rfl⟩
    have hab_le : ab ≤ c3 := hab_eq ▸ Nat.min_le_left _ _
    have h3ab : 3 * ab ≤ m_big := by have := hab_eq ▸ Nat.min_le_right c3 (m_big / 3); clear * - this; omega
    have ha_sum : a0 + ab = c3 := by clear * - hab_le ha0_eq; omega
    have h3a0 : 3 * a0 ≤ m0 := by
      rcases le_total c3 (m_big / 3) with h | h
      · have : ab = c3 := by rw [hab_eq, min_eq_left h]
        clear * - ha_sum this; omega
      · have : ab = m_big / 3 := by rw [hab_eq, min_eq_right h]
        clear * - h3ok ha_sum this; omega
    obtain ⟨rb, hrb⟩ : ∃ x, x = m_big - 3 * ab := ⟨_, rfl⟩
    obtain ⟨r0, hr0⟩ : ∃ x, x = m0 - 3 * a0 := ⟨_, rfl⟩
    have hr_sum : r0 + rb + m_small = 2 * c2 + 3 := by clear * - hsum ha_sum h3a0 h3ab hr0 hrb; omega
    have hdiv2 : c2 ≤ rb / 2 + r0 / 2 := by clear * - hr_sum hms; omega
    obtain ⟨bbb, hbbb_eq⟩ : ∃ x, x = min c2 (rb / 2) := ⟨_, rfl⟩
    obtain ⟨bb0, hbb0_eq⟩ : ∃ x, x = c2 - bbb := ⟨_, rfl⟩
    have hbbb_le : bbb ≤ c2 := hbbb_eq ▸ Nat.min_le_left _ _
    have h2bbb : 2 * bbb ≤ rb := by have := hbbb_eq ▸ Nat.min_le_right c2 (rb / 2); clear * - this; omega
    have hbb_sum : bb0 + bbb = c2 := by clear * - hbbb_le hbb0_eq; omega
    have h2bb0 : 2 * bb0 ≤ r0 := by
      rcases le_total c2 (rb / 2) with h | h
      · have : bbb = c2 := by rw [hbbb_eq, min_eq_left h]
        clear * - hbb_sum this; omega
      · have : bbb = rb / 2 := by rw [hbbb_eq, min_eq_right h]
        clear * - hdiv2 hbb_sum this; omega
    obtain ⟨e0, he0⟩ : ∃ x, x = r0 - 2 * bb0 := ⟨_, rfl⟩
    obtain ⟨eb, heb⟩ : ∃ x, x = rb - 2 * bbb := ⟨_, rfl⟩
    have he_sum : e0 + eb + m_small = 3 := by clear * - hr_sum hbb_sum h2bb0 h2bbb he0 heb; omega
    by_cases he0s : 1 ≤ e0 + m_small
    · exact ⟨a0, ab, bb0, bbb, ha_sum, hbb_sum,
        by clear * - h3a0 hr0 h2bb0; omega,
        by clear * - h3ab hrb h2bbb; omega,
        by clear * - he0s hr0 he0; omega,
        by clear * - he_sum hms hr0 hrb he0 heb; omega⟩
    · -- `e0 = 0 ∧ m_small = 0`, so `eb = 3`: shift one `3` (or `2`) from `0` to `big`!
      have he00 : e0 = 0 ∧ m_small = 0 ∧ eb = 3 := by clear * - he0s he_sum; omega
      by_cases hbb0_pos : 1 ≤ bb0
      · exact ⟨a0, ab, bb0 - 1, bbb + 1, ha_sum, by clear * - hbb_sum hbb0_pos; omega,
          by clear * - h3a0 hr0 h2bb0 hbb0_pos; omega,
          by clear * - h3ab hrb h2bbb heb he00; omega,
          by clear * - h3a0 hr0 h2bb0 he0 he00 hbb0_pos; omega,
          by clear * - he_sum hms hr0 hrb he0 heb h3a0 h3ab h2bb0 h2bbb he00 hbb0_pos; omega⟩
      · have ha0_pos : 1 ≤ a0 := by clear * - hm0 hr0 h3a0 he0 he00 hbb0_pos; omega
        exact ⟨a0 - 1, ab + 1, bb0, bbb, by clear * - ha_sum ha0_pos; omega, hbb_sum,
          by clear * - h3a0 hr0 h2bb0 ha0_pos; omega,
          by clear * - h3ab hrb h2bbb heb he00; omega,
          by clear * - h3a0 hr0 h2bb0 he0 he00 ha0_pos; omega,
          by clear * - he_sum hms hr0 hrb he0 heb h3a0 h3ab h2bb0 h2bbb he00 ha0_pos; omega⟩
  · -- Impossible: if `m_small = 1, c2 = 0, m0 % 3 = 2, m_big % 3 = 2`, sum ≡ 5 ≡ 2 (mod 3) ≠ 0!
    clear * - hsum hm0_2 hmb_2 hc2_0 hms_1; omega

private lemma s5_co_23_eq_rep (co : List ℕ) (h23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) :
    (co : Multiset ℕ) = Multiset.replicate (co.count 3) 3 + Multiset.replicate (co.count 2) 2 ∧
    co.length = co.count 3 + co.count 2 ∧
    co.sum = 3 * co.count 3 + 2 * co.count 2 := by
  induction co with
  | nil => simp
  | cons y rest ih =>
    have hy := h23 y (by simp)
    rcases ih (fun z hz => h23 z (by simp [hz])) with ⟨hms, hlen, hsum⟩
    have hy_or : y = 3 ∨ y = 2 := by omega
    rcases hy_or with rfl | rfl
    · refine ⟨?_, by simp [hlen]; omega, by simp [hsum]; omega⟩
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        Nat.add_zero, Multiset.replicate_succ]
      calc ((3 :: rest : List ℕ) : Multiset ℕ) = 3 ::ₘ (rest : Multiset ℕ) := rfl
        _ = 3 ::ₘ (Multiset.replicate (rest.count 3) 3 + Multiset.replicate (rest.count 2) 2) := by rw [hms]
        _ = _ := by simp only [← Multiset.singleton_add]; abel
    · refine ⟨?_, by simp [hlen]; omega, by simp [hsum]; omega⟩
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        Nat.add_zero, Multiset.replicate_succ]
      calc ((2 :: rest : List ℕ) : Multiset ℕ) = 2 ::ₘ (rest : Multiset ℕ) := rfl
        _ = 2 ::ₘ (Multiset.replicate (rest.count 3) 3 + Multiset.replicate (rest.count 2) 2) := by rw [hms]
        _ = _ := by simp only [← Multiset.singleton_add]; abel

private lemma s5_list_map_s5OpDF (ops : List S5Op) :
    (ops.map s5OpDF).sum = s5OpsDF ops := by
  induction ops with
  | nil => rfl
  | cons u us ih => simp [s5OpsDF, ih]

private lemma s5_placed_sum_tot (pl : List (S5Op × Fin 3)) :
    (pl.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum =
    s5OpsDF (pl.map Prod.fst) := by
  induction pl with
  | nil => simp [s5OpsDF]
  | cons u us ih =>
    rcases u with ⟨op, f⟩
    have hfin : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
    simp only [List.map_cons, List.sum_cons, s5OpsDF]
    rcases hfin with rfl | rfl | rfl <;> simp <;> omega

private lemma s5_placed_zero_of_ne (pl : List (S5Op × Fin 3)) (f : Fin 3)
    (hne : ∀ z ∈ pl, z.2 ≠ f) :
    (pl.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum = 0 := by
  induction pl with
  | nil => simp
  | cons u us ih =>
    simp [hne u (by simp), ih (fun z hz => hne z (by simp [hz]))]

private lemma s5_flatten_ops_dF_eq (items : List S5Item) :
    s5OpsDF (items.map S5Item.ops).flatten = (items.map S5Item.dF).sum := by
  rw [← s5_list_map_s5OpDF, s5_flatten_ops_dF]; rfl

private lemma s5_const_face_sum (ops : List S5Op) (f g : Fin 3) :
    ((ops.map (fun op => (op, f))).map (fun z : S5Op × Fin 3 => if z.2 = g then s5OpDF z.1 else 0)).sum =
      if f = g then s5OpsDF ops else 0 := by
  induction ops with
  | nil => simp [s5OpsDF]
  | cons op r ih =>
    simp only [List.map_cons, List.sum_cons, s5OpsDF]
    rw [ih]; split_ifs <;> omega

private lemma s5_place_ops_3_drain120 (ops : List S5Op) {D_max : ℕ}
    (hD1 : 1 ≤ D_max) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {cap0 cap1 cap2 : ℕ},
      (ops.map s5OpDF).sum + 2 * (D_max - 1) ≤ cap0 + cap1 + cap2 →
      ∃ pl : List (S5Op × Fin 3),
        pl.map Prod.fst = ops ∧
        let s0 := (pl.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
        let s1 := (pl.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
        let s2 := (pl.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
        s0 ≤ cap0 ∧ s1 ≤ cap1 ∧ s2 ≤ cap2 ∧
        (s2 + s0 = 0 ∨ cap1 ≤ s1 + (D_max - 1)) ∧
        (s0 = 0 ∨ (cap1 ≤ s1 + (D_max - 1) ∧ cap2 ≤ s2 + (D_max - 1))) := by
  induction ops with
  | nil =>
    intro cap0 cap1 cap2 _
    exact ⟨[], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Or.inl rfl, Or.inl rfl⟩
  | cons op rest ih =>
    intro cap0 cap1 cap2 htot
    have hx := hbd op (by simp)
    have hr : ∀ o ∈ rest, s5OpDF o ≤ D_max := fun o ho => hbd o (by simp [ho])
    simp only [List.map_cons, List.sum_cons] at htot
    by_cases h1 : s5OpDF op ≤ cap1
    · rcases ih hr (cap0 := cap0) (cap1 := cap1 - s5OpDF op) (cap2 := cap2)
        (by clear * - htot h1; omega) with ⟨pl, hm, h0, h1', h2, hdr1, hdr0⟩
      refine ⟨(op, 1) :: pl, by simp [hm], by simpa using h0,
        by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - h1 h1'; omega,
        by simpa using h2, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        rcases hdr1 with h | h; exact Or.inl (by simpa using h); exact Or.inr (by clear * - h h1; omega)
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        rcases hdr0 with h | ⟨ha, hb⟩; exact Or.inl (by simpa using h)
        exact Or.inr ⟨by clear * - ha h1; omega, by simpa using hb⟩
    · by_cases h2 : s5OpDF op ≤ cap2
      · rcases ih hr (cap0 := cap0) (cap1 := cap1) (cap2 := cap2 - s5OpDF op)
          (by clear * - htot h2; omega) with ⟨pl, hm, h0, h1', h2', _, hdr0⟩
        refine ⟨(op, 2) :: pl, by simp [hm], by simpa using h0, by simpa using h1',
          by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - h2 h2'; omega,
          Or.inr (by simp only [List.map_cons, List.sum_cons]; clear * - h1 hx hD1; omega), ?_⟩
        simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        rcases hdr0 with h | ⟨_, hb⟩; exact Or.inl (by simpa using h)
        exact Or.inr ⟨by clear * - h1 hx hD1; omega, by clear * - hb h2; omega⟩
      · have h0 : s5OpDF op ≤ cap0 := by clear * - htot h1 h2 hx hD1; omega
        rcases ih hr (cap0 := cap0 - s5OpDF op) (cap1 := cap1) (cap2 := cap2)
          (by clear * - htot h0; omega) with ⟨pl, hm, h0', h1', h2', _, _⟩
        exact ⟨(op, 0) :: pl, by simp [hm],
          by simp only [List.map_cons, List.sum_cons, ↓reduceIte]; clear * - h0 h0'; omega,
          by simpa using h1', by simpa using h2',
          Or.inr (by simp only [List.map_cons, List.sum_cons]; clear * - h1 hx hD1; omega),
          Or.inr ⟨by simp only [List.map_cons, List.sum_cons]; clear * - h1 hx hD1; omega,
            by simp only [List.map_cons, List.sum_cons]; clear * - h2 hx hD1; omega⟩⟩

private lemma s5_m3y3_flip_not222 {p q t : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (h3t : 3 ≤ t)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hf1 : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3 : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (h12_0 : ∀ z ∈ pl0, 1 ≤ s5OpDF z.1 ∧ s5OpDF z.1 ≤ 2)
    (h12_1 : ∀ z ∈ pl1, 1 ≤ s5OpDF z.1 ∧ s5OpDF z.1 ≤ 2)
    (h12_3 : ∀ z ∈ pl3, 1 ≤ s5OpDF z.1 ∧ s5OpDF z.1 ≤ 2)
    (hDpos : 0 < s5OpsDF (pl0.map Prod.fst) + s5OpsDF (pl1.map Prod.fst) + s5OpsDF (pl3.map Prod.fst))
    {s0 s1 s2 : ℕ}
    (hs0_e : s0 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_e : s1 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs2_e : s2 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0 : s0 ≤ t - 3) (hs1 : s1 ≤ p - 2) (hs2 : s2 ≤ q - 2)
    (h1m0 : 1 ≤ (t - 3) - s0)
    (hb1 : (p - 2) - s1 ≤ ((t - 3) - s0) + ((q - 2) - s2))
    (hb2 : (q - 2) - s2 ≤ ((t - 3) - s0) + ((p - 2) - s1)) :
    ∃ pl0' pl1' pl3' : List (S5Op × Fin 3),
      pl0'.map Prod.fst = pl0.map Prod.fst ∧ pl1'.map Prod.fst = pl1.map Prod.fst ∧
      pl3'.map Prod.fst = pl3.map Prod.fst ∧
      (∀ z ∈ pl1', z.2 = 0 ∨ z.2 = 1) ∧ (∀ z ∈ pl3', z.2 = 0 ∨ z.2 = 2) ∧
      let s0' := (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      let s1' := (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      let s2' := (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
      s0' ≤ t - 3 ∧ s1' ≤ p - 2 ∧ s2' ≤ q - 2 ∧
      1 ≤ (t - 3) - s0' ∧
      (p - 2) - s1' ≤ ((t - 3) - s0') + ((q - 2) - s2') ∧
      (q - 2) - s2' ≤ ((t - 3) - s0') + ((p - 2) - s1') ∧
      ¬ (((t - 3) - s0') % 3 = 2 ∧ ((p - 2) - s1') % 3 = 2 ∧ ((q - 2) - s2') % 3 = 2) := by
  by_cases h222 : ((t - 3) - s0) % 3 = 2 ∧ ((p - 2) - s1) % 3 = 2 ∧ ((q - 2) - s2) % 3 = 2
  · have htot_s : s0 + s1 + s2 =
        s5OpsDF (pl0.map Prod.fst) + s5OpsDF (pl1.map Prod.fst) + s5OpsDF (pl3.map Prod.fst) := by
      have h0 := s5_placed_sum_tot pl0; have h1 := s5_placed_sum_tot pl1; have h3 := s5_placed_sum_tot pl3
      clear * - h0 h1 h3 hs0_e hs1_e hs2_e; omega
    by_cases hs0_pos : 0 < s0
    · by_cases h00 : 0 < (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      · rcases s5_move_one_op_face pl0 0 1 (by decide) h12_0 h00 with ⟨pl0', df, hd1, hd2, hm, _, hs⟩
        have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
        refine ⟨pl0', pl1, pl3, hm, rfl, rfl, hf1, hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e h222 hb1 hb2 hd1 hd2 h0g h1g h2g; omega)
      · by_cases h01 : 0 < (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
        · rcases s5_move_one_op_face pl1 0 1 (by decide) h12_1 h01 with ⟨pl1', df, hd1, hd2, hm, hfs, hs⟩
          have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
          refine ⟨pl0, pl1', pl3, rfl, hm, rfl,
            fun z hz => by rcases hfs z hz with h | ⟨w, hw, hw2⟩; exact Or.inr h; rw [← hw2]; exact hf1 w hw,
            hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e h222 hb1 hb2 hd1 hd2 h0g h1g h2g; omega)
        · have h03 : 0 < (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := by
            clear * - hs0_pos hs0_e h00 h01; omega
          rcases s5_move_one_op_face pl3 0 2 (by decide) h12_3 h03 with ⟨pl3', df, hd1, hd2, hm, hfs, hs⟩
          have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
          refine ⟨pl0, pl1, pl3', rfl, rfl, hm, hf1,
            fun z hz => by rcases hfs z hz with h | ⟨w, hw, hw2⟩; exact Or.inr h; rw [← hw2]; exact hf3 w hw,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e h222 hb1 hb2 hd1 hd2 h0g h1g h2g; omega)
    · have hs0_z : s0 = 0 := by omega
      have h13_z : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
        s5_placed_zero_of_ne pl3 1 (fun z hz => by rcases hf3 z hz with h | h <;> simp [h])
      have h21_z : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
        s5_placed_zero_of_ne pl1 2 (fun z hz => by rcases hf1 z hz with h | h <;> simp [h])
      by_cases h10 : 0 < (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      · rcases s5_move_one_op_face pl0 1 0 (by decide) h12_0 h10 with ⟨pl0', df, hd1, hd2, hm, _, hs⟩
        have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
        refine ⟨pl0', pl1, pl3, hm, rfl, rfl, hf1, hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e hs0_z h222 hb1 hb2 hd1 hd2 h0g h1g h2g hp2 hpq hq3 hqt h3t; omega)
      · by_cases h11 : 0 < (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
        · rcases s5_move_one_op_face pl1 1 0 (by decide) h12_1 h11 with ⟨pl1', df, hd1, hd2, hm, hfs, hs⟩
          have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
          refine ⟨pl0, pl1', pl3, rfl, hm, rfl,
            fun z hz => by rcases hfs z hz with h | ⟨w, hw, hw2⟩; exact Or.inl h; rw [← hw2]; exact hf1 w hw,
            hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e hs0_z h222 hb1 hb2 hd1 hd2 h0g h1g h2g hp2 hpq hq3 hqt h3t; omega)
        · by_cases h20 : 0 < (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
          · rcases s5_move_one_op_face pl0 2 0 (by decide) h12_0 h20 with ⟨pl0', df, hd1, hd2, hm, _, hs⟩
            have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
            refine ⟨pl0', pl1, pl3, hm, rfl, rfl, hf1, hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e hs0_z h222 hb1 hb2 hd1 hd2 h0g h1g h2g hp2 hpq hq3 hqt h3t; omega)
          · have h23 : 0 < (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := by
              clear * - hDpos htot_s hs0_z hs1_e hs2_e h10 h11 h20 h13_z h21_z; omega
            rcases s5_move_one_op_face pl3 2 0 (by decide) h12_3 h23 with ⟨pl3', df, hd1, hd2, hm, hfs, hs⟩
            have h0g := hs 0; have h1g := hs 1; have h2g := hs 2; simp at h0g h1g h2g
            refine ⟨pl0, pl1, pl3', rfl, rfl, hm, hf1,
              fun z hz => by rcases hfs z hz with h | ⟨w, hw, hw2⟩; exact Or.inl h; rw [← hw2]; exact hf3 w hw,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (clear * - hs0 hs1 hs2 hs0_e hs1_e hs2_e hs0_z h222 hb1 hb2 hd1 hd2 h0g h1g h2g hp2 hpq hq3 hqt h3t; omega)
  · exact ⟨pl0, pl1, pl3, rfl, rfl, rfl, hf1, hf3, by rw [← hs0_e]; exact hs0, by rw [← hs1_e]; exact hs1,
      by rw [← hs2_e]; exact hs2, by rw [← hs0_e]; exact h1m0,
      by rw [← hs0_e, ← hs1_e, ← hs2_e]; exact hb1,
      by rw [← hs0_e, ← hs1_e, ← hs2_e]; exact hb2,
      by rw [← hs0_e, ← hs1_e, ← hs2_e]; exact h222⟩

private lemma s5_m3y3_finish {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (h3t : 3 ≤ t)
    (b0 b1' b2' bh bp1 bp3 : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hperm : ({bh, bp1, bp3} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item))
    (hbh3 : 3 ≤ bh.deg)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0 : pl0.map Prod.fst = bh.ops) (hpl1 : pl1.map Prod.fst = bp1.ops) (hpl3 : pl3.map Prod.fst = bp3.ops)
    (hf1 : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3 : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    {s0 s1 s2 : ℕ}
    (hs0_e : s0 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_e : s1 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs2_e : s2 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0 : s0 ≤ t - 3) (hs1 : s1 ≤ p - 2) (hs2 : s2 ≤ q - 2)
    (a0 a1 a2 bb0 bb1 bb2 : ℕ)
    (ha : a0 + a1 + a2 = co.count 3) (hbb : bb0 + bb1 + bb2 = co.count 2)
    (hC0s : 3 * a0 + 2 * bb0 ≤ (t - 3) - s0)
    (hC1s : 3 * a1 + 2 * bb1 ≤ (p - 2) - s1)
    (hC2s : 3 * a2 + 2 * bb2 ≤ (q - 2) - s2)
    (hk2 : (bp1.deg - 2) + (a2 + bb2) ≤ co.length + 1)
    (hk1 : (bp3.deg - 2) + (a1 + bb1) ≤ co.length + 1)
    (he1 : 1 ≤ ((t - 3) - s0 - 3 * a0 - 2 * bb0) + ((p - 2) - s1 - 3 * a1 - 2 * bb1))
    (he2 : 1 ≤ ((t - 3) - s0 - 3 * a0 - 2 * bb0) + ((q - 2) - s2 - 3 * a2 - 2 * bb2))
    (hM1 : (bp1.deg - 2) + 1 ≤ ((t - 3) - s0 - 2 * a0 - bb0) + ((p - 2) - s1 - 2 * a1 - bb1))
    (hM2 : (bp3.deg - 2) + 1 ≤ ((t - 3) - s0 - 2 * a0 - bb0) + ((q - 2) - s2 - 2 * a2 - bb2))
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s5_co_23_eq_rep co hco_23 with ⟨hco_rep, _, _⟩
  rcases s5_build_b_fn_l2_1 (M := 3) (l₁ := 2) (l₃ := 2) le_rfl (by omega) (by omega) rfl
    bh [bp1] [bp3] rfl rfl pl0 pl1 pl3 hpl0 (by simpa using hpl1) (by simpa using hpl3) hf1 hf3 with
    ⟨b_fn, wOps, hbfn_ms, hbfn0, hwops, hwt, heb1_eq, heb3_eq, hface_eq⟩
  have hbfn_perm : (List.ofFn b_fn : Multiset S5Item) = ([b0, b1', b2'] : Multiset S5Item) := by
    rw [hbfn_ms]; simpa [← Multiset.cons_coe, Multiset.insert_eq_cons, Multiset.add_cons, Multiset.cons_add] using hperm
  let C0 := Multiset.replicate a0 3 + Multiset.replicate bb0 2
  let C1 := Multiset.replicate a1 3 + Multiset.replicate bb1 2
  let C2 := Multiset.replicate a2 3 + Multiset.replicate bb2 2
  have hCms : C0 + C1 + C2 = (co : Multiset ℕ) := by
    rw [hco_rep]; dsimp only [C0, C1, C2]
    have h3 : Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3 =
        Multiset.replicate (co.count 3) 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ha]
    have h2 : Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2 =
        Multiset.replicate (co.count 2) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, hbb]
    calc (Multiset.replicate a0 3 + Multiset.replicate bb0 2) +
          (Multiset.replicate a1 3 + Multiset.replicate bb1 2) +
          (Multiset.replicate a2 3 + Multiset.replicate bb2 2)
        = (Multiset.replicate a0 3 + Multiset.replicate a1 3 + Multiset.replicate a2 3) +
          (Multiset.replicate bb0 2 + Multiset.replicate bb1 2 + Multiset.replicate bb2 2) := by abel
      _ = _ := by rw [h3, h2]
  have hC0_s : C0.sum = 3 * a0 + 2 * bb0 := by
    simp only [C0, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hC1_s : C1.sum = 3 * a1 + 2 * bb1 := by
    simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hC2_s : C2.sum = 3 * a2 + 2 * bb2 := by
    simp only [C2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hC0_c : C0.card = a0 + bb0 := by simp [C0]
  have hC1_c : C1.card = a1 + bb1 := by simp [C1]
  have hC2_c : C2.card = a2 + bb2 := by simp [C2]
  have hc_sum9 : (c_in.map S5Item.deg).sum = 9 := by rw [hc_degs]; simp
  have hc0_3 : 3 ≤ (c_in[0]'(by clear * - hclen; omega)).deg := by
    have h0 : (c_in.map S5Item.deg)[0]'(by rw [hc_degs]; simp) = 3 := by simp [hc_degs]
    simpa using h0.ge
  have hc_drop1 : ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop 1).sum = 1 := by
    have htl : c_in.tail.map S5Item.deg = [3, 3] := by
      cases c_in with | nil => simp at hc_degs | cons u us => simp at hc_degs; exact hc_degs.2
    have htl_len : c_in.tail.length = 2 := by
      have := congrArg List.length htl; simpa using this
    rcases List.length_eq_two.mp htl_len with ⟨u1, u2, heq⟩
    rw [heq] at htl ⊢; simp at htl; simp [htl]
  have hs_tot : s0 + s1 + s2 = s5ItemsDF [b0, b1', b2'] := by
    have h0 := s5_placed_sum_tot pl0; have h1 := s5_placed_sum_tot pl1; have h3 := s5_placed_sum_tot pl3
    rw [hpl0] at h0; rw [hpl1] at h1; rw [hpl3] at h3
    have hdf_p : bh.dF + bp1.dF + bp3.dF = b0.dF + b1'.dF + b2'.dF := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hperm
      simpa [Multiset.insert_eq_cons, add_assoc] using this
    simp only [s5ItemsDF, S5Item.dF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hdf_p ⊢
    clear * - h0 h1 h3 hdf_p hs0_e hs1_e hs2_e; omega
  exact s5_originB_core_finish (M := 3) (l₁ := 2) (l₃ := 2)
    (m0 := (t - 3) - s0) (m1 := (p - 2) - s1) (m2 := (q - 2) - s2) le_rfl (by omega) (by omega) rfl
    [b0, b1', b2'] c_in co rfl hclen hb_all hc_all hcpw hc0_3 (fun y hy => (hco_23 y hy).1) le_rfl
    b_fn hbfn_perm (by rw [hbfn0]; exact hbh3) wOps hwops hwt
    (by rw [hface_eq 0, ← hs0_e]; clear * - hs0 h3t; omega)
    (by rw [hface_eq 1, ← hs1_e]; clear * - hs1 hp2; omega)
    (by rw [hface_eq 2, ← hs2_e]; clear * - hs2 hq3; omega)
    C0 C1 C2 hCms (by rw [hC0_s]; exact hC0s) (by rw [hC1_s]; exact hC1s) (by rw [hC2_s]; exact hC2s)
    hsum1 (by rw [hc_sum9]; exact hsum2) (by clear * - hs0 hs1 hs2 hs_tot hsum_f hp2 hq3 h3t; omega)
    (by rw [heb1_eq, hC2_c]; simp; exact hk2)
    (by rw [heb3_eq, hC1_c]; simp; exact hk1)
    (by rw [heb1_eq, hC0_s, hC1_s, hC0_c, hC1_c]; simp; clear * - hM1 hC0s hC1s; omega)
    (by rw [heb3_eq, hC0_s, hC2_s, hC0_c, hC2_c]; simp; clear * - hM2 hC0s hC2s; omega)
    (by rw [hc_drop1, heb1_eq, hC0_s, hC1_s, hC0_c, hC1_c]; simp; refine ⟨?_, ?_⟩ <;> (clear * - he1 hM1 hC0s hC1s; omega))
    (by rw [hc_drop1, heb3_eq, hC0_s, hC2_s, hC0_c, hC2_c]; simp; refine ⟨?_, ?_⟩ <;> (clear * - he2 hM2 hC0s hC2s; omega))
    hd

private lemma s5_m3y3_finish_bal {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (h3t : 3 ≤ t)
    (b0 b1' b2' bh bp1 bp3 : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) (hco_3 : 3 ∈ co)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hDpos : 0 < s5ItemsDF [b0, b1', b2'])
    (hops_12 : ∀ it ∈ [b0, b1', b2'], ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hperm : ({bh, bp1, bp3} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item))
    (hbh3 : 3 ≤ bh.deg)
    (hdom1 : bp1.deg - 2 ≤ (bh.deg - 3) + 1) (hdom3 : bp3.deg - 2 ≤ (bh.deg - 3) + 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0 : pl0.map Prod.fst = bh.ops) (hpl1 : pl1.map Prod.fst = bp1.ops) (hpl3 : pl3.map Prod.fst = bp3.ops)
    (hf1 : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3 : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    {s0 s1 s2 : ℕ}
    (hs0_e : s0 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_e : s1 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs2_e : s2 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0 : s0 ≤ t - 3) (hs1 : s1 ≤ p - 2) (hs2 : s2 ≤ q - 2)
    (h1m0 : 1 ≤ (t - 3) - s0)
    (hb1 : (p - 2) - s1 ≤ ((t - 3) - s0) + ((q - 2) - s2))
    (hb2 : (q - 2) - s2 ≤ ((t - 3) - s0) + ((p - 2) - s1))
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmem : ∀ u, u ∈ ({bh, bp1, bp3} : Multiset S5Item) → u ∈ [b0, b1', b2'] := by
    intro u hu; rw [hperm] at hu; simpa [Multiset.insert_eq_cons] using hu
  have hD_p : s5OpsDF (pl0.map Prod.fst) + s5OpsDF (pl1.map Prod.fst) + s5OpsDF (pl3.map Prod.fst) =
      s5ItemsDF [b0, b1', b2'] := by
    rw [hpl0, hpl1, hpl3]
    have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hperm
    simpa [s5ItemsDF, S5Item.dF, Multiset.insert_eq_cons, add_assoc] using this
  rcases s5_m3y3_flip_not222 hp2 hpq hq3 hqt h3t pl0 pl1 pl3 hf1 hf3
    (fun z hz => hops_12 bh (hmem bh (by simp)) z.1 (hpl0 ▸ List.mem_map.mpr ⟨z, hz, rfl⟩))
    (fun z hz => hops_12 bp1 (hmem bp1 (by simp)) z.1 (hpl1 ▸ List.mem_map.mpr ⟨z, hz, rfl⟩))
    (fun z hz => hops_12 bp3 (hmem bp3 (by simp)) z.1 (hpl3 ▸ List.mem_map.mpr ⟨z, hz, rfl⟩))
    (by rw [hD_p]; exact hDpos) hs0_e hs1_e hs2_e hs0 hs1 hs2 h1m0 hb1 hb2 with
    ⟨pl0', pl1', pl3', hm0, hm1, hm3, hf1', hf3', hs0', hs1', hs2', h1m0', hb1', hb2', hnot222⟩
  rcases s5_co_23_eq_rep co hco_23 with ⟨_, hco_len, hco_sum⟩
  have hc3_pos : 1 ≤ co.count 3 := List.count_pos_iff.mpr hco_3
  have heb_sum : (bh.deg - 3) + (bp1.deg - 2) + (bp3.deg - 2) = co.count 3 + co.count 2 + 1 := by
    have hdeg_s : bh.deg + bp1.deg + bp3.deg = b0.deg + b1'.deg + b2'.deg := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hperm
      simpa [Multiset.insert_eq_cons, add_assoc] using this
    have h12 : 2 ≤ bp1.deg ∧ 2 ≤ bp3.deg :=
      ⟨(hb_all _ (hmem bp1 (by simp))).1, (hb_all _ (hmem bp3 (by simp))).1⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1
    clear * - hdeg_s hbh3 h12 hsum1 hco_len; omega
  obtain ⟨s0', hs0'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s1', hs1'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s2', hs2'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hm_sum : ((t - 3) - s0') + ((p - 2) - s1') + ((q - 2) - s2') = 3 * co.count 3 + 2 * co.count 2 + 3 := by
    have h0 := s5_placed_sum_tot pl0'; have h1 := s5_placed_sum_tot pl1'; have h3 := s5_placed_sum_tot pl3'
    rw [hm0] at h0; rw [hm1] at h1; rw [hm3] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    clear * - h0 h1 h3 hD_p hs0'e hs1'e hs2'e hs0' hs1' hs2' hsum1 hsum2 hsum_f hco_len hco_sum hp2 hq3 h3t; omega
  by_cases h31 : bp3.deg ≤ bp1.deg
  · rcases s5_pack_m3y3_bal hc3_pos hm_sum heb_sum (by clear * - h31; omega) hdom1
      (by rw [hs0'e, hs1'e, hs2'e]; exact hb1') (by rw [hs0'e, hs1'e, hs2'e]; exact hb2')
      (by rw [hs0'e, hs1'e, hs2'e]; exact hnot222) (by rw [hs0'e]; exact h1m0') with
      ⟨a0, a1, a2, bb0, bb1, bb2, hp1, hp2', hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩
    exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' bh bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
      hco_23 hsum1 hsum2 hsum_f hperm hbh3 pl0' pl1' pl3' (hm0.trans hpl0) (hm1.trans hpl1)
      (hm3.trans hpl3) hf1' hf3' hs0'e hs1'e hs2'e (by rw [hs0'e]; exact hs0')
      (by rw [hs1'e]; exact hs1') (by rw [hs2'e]; exact hs2')
      a0 a1 a2 bb0 bb1 bb2 hp1 hp2' hp3 hp4 hp5
      (by clear * - hp6 hco_len; omega) (by clear * - hp7 hco_len; omega)
      hp8 hp9 hp10 hp11 hd
  · rcases s5_pack_m3y3_bal hc3_pos (c2 := co.count 2) (m0 := (t - 3) - s0') (m1 := (q - 2) - s2') (m2 := (p - 2) - s1')
      (eb0 := bh.deg - 3) (eb1 := bp3.deg - 2) (eb3 := bp1.deg - 2)
      (by clear * - hm_sum; omega) (by clear * - heb_sum; omega) (by clear * - h31; omega) hdom3
      (by rw [hs0'e, hs1'e, hs2'e]; exact hb2') (by rw [hs0'e, hs1'e, hs2'e]; exact hb1')
      (by intro h; apply hnot222; rw [← hs0'e, ← hs1'e, ← hs2'e]; exact ⟨h.1, h.2.2, h.2.1⟩)
      (by rw [hs0'e]; exact h1m0') with ⟨a0, a2, a1, bb0, bb2, bb1, hp1, hp2', hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩
    exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' bh bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
      hco_23 hsum1 hsum2 hsum_f hperm hbh3 pl0' pl1' pl3' (hm0.trans hpl0) (hm1.trans hpl1)
      (hm3.trans hpl3) hf1' hf3' hs0'e hs1'e hs2'e (by rw [hs0'e]; exact hs0')
      (by rw [hs1'e]; exact hs1') (by rw [hs2'e]; exact hs2')
      a0 a1 a2 bb0 bb1 bb2 (by clear * - hp1; omega) (by clear * - hp2'; omega)
      hp3 hp5 hp4
      (by clear * - hp7 hco_len; omega) (by clear * - hp6 hco_len; omega)
      hp9 hp8 hp11 hp10 hd

private lemma s5_pack_m3y3_c1z_aux {c3 c2 m0 m1 m2 eb0 eb1 eb3 : ℕ}
    (hc3 : 1 ≤ c3) (hm_sum : m0 + m2 + m1 = 3 * c3 + 2 * c2 + 3)
    (heb_sum : eb0 + eb1 + eb3 = c3 + c2 + 1)
    (hm0 : 1 ≤ m0) (hm1 : m1 ≤ 1) (hm2 : m2 ≤ m0 + m1 + 1) (hdeg : eb1 ≤ eb3) :
    ∃ a0 a2 bb0 bb2 : ℕ,
      a0 + a2 = c3 ∧ bb0 + bb2 = c2 ∧
      3 * a0 + 2 * bb0 ≤ m0 ∧ 3 * a2 + 2 * bb2 ≤ m2 ∧
      eb1 + (a2 + bb2) ≤ c3 + c2 + 1 ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + m1 ∧
      1 ≤ (m0 - 3 * a0 - 2 * bb0) + (m2 - 3 * a2 - 2 * bb2) ∧
      eb1 + 1 ≤ (m0 - 2 * a0 - bb0) + m1 ∧
      eb3 + 1 ≤ (m0 - 2 * a0 - bb0) + (m2 - 2 * a2 - bb2) := by
  have h2eb1 : 2 * eb1 ≤ c3 + c2 + 1 := by omega
  obtain ⟨a2, ha2⟩ : ∃ x, x = min c3 (m2 / 3) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, x = c3 - a2 := ⟨_, rfl⟩
  have ha2_le : a2 ≤ c3 := ha2 ▸ Nat.min_le_left _ _
  have h3a2 : 3 * a2 ≤ m2 := by have := ha2 ▸ Nat.min_le_right c3 (m2 / 3); omega
  have ha2_sat : a2 = c3 ∨ m2 < 3 * a2 + 3 := by
    rcases le_total c3 (m2 / 3) with h | h
    · exact Or.inl (by rw [ha2, min_eq_left h])
    · have h' : a2 = m2 / 3 := by rw [ha2, min_eq_right h]
      exact Or.inr (by omega)
  have h3a0 : 3 * a0 ≤ m0 := by rcases ha2_sat with h | h <;> omega
  obtain ⟨u0, hu0⟩ : ∃ x, x = m0 - 3 * a0 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x, x = m2 - 3 * a2 := ⟨_, rfl⟩
  obtain ⟨bb0, hbb0⟩ : ∃ x, x = min c2 (u0 / 2) := ⟨_, rfl⟩
  obtain ⟨bb2, hbb2⟩ : ∃ x, x = c2 - bb0 := ⟨_, rfl⟩
  have hbb0_le : bb0 ≤ c2 := hbb0 ▸ Nat.min_le_left _ _
  have h2bb0 : 2 * bb0 ≤ u0 := by have := hbb0 ▸ Nat.min_le_right c2 (u0 / 2); omega
  have hbb0_sat : bb0 = c2 ∨ u0 < 2 * bb0 + 2 := by
    rcases le_total c2 (u0 / 2) with h | h
    · exact Or.inl (by rw [hbb0, min_eq_left h])
    · have h' : bb0 = u0 / 2 := by rw [hbb0, min_eq_right h]
      exact Or.inr (by omega)
  have h2bb2 : 2 * bb2 ≤ u2 := by rcases hbb0_sat with h | h <;> omega
  by_cases he01 : 1 ≤ (u0 - 2 * bb0) + m1
  · refine ⟨a0, a2, bb0, bb2, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_, by omega⟩
    · rcases ha2_sat with h | h <;> rcases hbb0_sat with hb | hb <;> omega
    · rcases ha2_sat with h | h <;> rcases hbb0_sat with hb | hb <;> omega
  · have hu0_0 : u0 - 2 * bb0 = 0 ∧ m1 = 0 ∧ u2 - 2 * bb2 = 3 := by omega
    have ha2_eq : a2 = c3 ∧ a0 = 0 := by rcases ha2_sat with h | h <;> omega
    have hbb0_p : 1 ≤ bb0 := by omega
    exact ⟨a0, a2, bb0 - 1, bb2 + 1, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

private lemma s5_m3y3_finish_c1_zero {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (h3t : 3 ≤ t)
    (b0 b1' b2' bh bp1 bp3 : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) (hco_3 : 3 ∈ co)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hperm : ({bh, bp1, bp3} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item))
    (hbh3 : 3 ≤ bh.deg)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0 : pl0.map Prod.fst = bh.ops) (hpl1 : pl1.map Prod.fst = bp1.ops) (hpl3 : pl3.map Prod.fst = bp3.ops)
    (hf1 : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3 : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    {s0 s1 s2 : ℕ}
    (hs0_e : s0 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_e : s1 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs2_e : s2 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0 : s0 ≤ t - 3) (hs1 : s1 ≤ p - 2) (hs2 : s2 ≤ q - 2)
    (h1m0 : 1 ≤ (t - 3) - s0) (hm1_1 : (p - 2) - s1 ≤ 1)
    (hside : bp1.deg = 2 ∨
      ((q - 2) - s2 ≤ ((t - 3) - s0) + ((p - 2) - s1) + 1 ∧ bp1.deg ≤ bp3.deg))
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s5_co_23_eq_rep co hco_23 with ⟨_, hco_len, hco_sum⟩
  let c3 := co.count 3; let c2 := co.count 2
  have hc3_pos : 1 ≤ c3 := List.count_pos_iff.mpr hco_3
  have hmem : ∀ u, u ∈ ({bh, bp1, bp3} : Multiset S5Item) → u ∈ [b0, b1', b2'] := by
    intro u hu; rw [hperm] at hu; simpa [Multiset.insert_eq_cons] using hu
  have heb_sum : (bh.deg - 3) + (bp1.deg - 2) + (bp3.deg - 2) = c3 + c2 + 1 := by
    have hdeg_s : bh.deg + bp1.deg + bp3.deg = b0.deg + b1'.deg + b2'.deg := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hperm
      simpa [Multiset.insert_eq_cons, add_assoc] using this
    have h12 : 2 ≤ bp1.deg ∧ 2 ≤ bp3.deg :=
      ⟨(hb_all _ (hmem bp1 (by simp))).1, (hb_all _ (hmem bp3 (by simp))).1⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1
    clear * - hdeg_s hbh3 h12 hsum1 hco_len; omega
  have hm_sum : ((t - 3) - s0) + ((q - 2) - s2) + ((p - 2) - s1) = 3 * c3 + 2 * c2 + 3 := by
    have h0 := s5_placed_sum_tot pl0; have h1 := s5_placed_sum_tot pl1; have h3 := s5_placed_sum_tot pl3
    rw [hpl0] at h0; rw [hpl1] at h1; rw [hpl3] at h3
    have hdf_p : bh.dF + bp1.dF + bp3.dF = b0.dF + b1'.dF + b2'.dF := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hperm
      simpa [Multiset.insert_eq_cons, add_assoc] using this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, s5ItemsDF, S5Item.dF] at hsum1 hsum2 hsum_f hdf_p
    clear * - h0 h1 h3 hdf_p hs0_e hs1_e hs2_e hs0 hs1 hs2 hsum1 hsum2 hsum_f hco_len hco_sum hp2 hq3 h3t; omega
  rcases hside with h2 | ⟨hm2_le, hdeg_le⟩
  · rcases s5_pack_m3y3_2bin hc3_pos hm_sum hm1_1 h1m0 with ⟨a0, a2, bb0, bb2, ha, hbb, h0s, h2s, he1, he2⟩
    exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' bh bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
      hco_23 hsum1 hsum2 hsum_f hperm hbh3 pl0 pl1 pl3 hpl0 hpl1 hpl3 hf1 hf3 hs0_e hs1_e hs2_e
      hs0 hs1 hs2 a0 0 a2 bb0 0 bb2 (by clear * - ha; omega) (by clear * - hbb; omega)
      h0s (by simp) h2s (by rw [h2]; clear * - ha hbb hco_len; omega)
      (by clear * - heb_sum hco_len; omega) (by clear * - he1; omega) (by clear * - he2; omega)
      (by rw [h2]; clear * - he1 h0s; omega)
      (by clear * - heb_sum hm_sum hm1_1 h0s h2s ha hbb; omega) hd
  · rcases s5_pack_m3y3_c1z_aux hc3_pos hm_sum heb_sum h1m0 hm1_1 hm2_le (by clear * - hdeg_le; omega) with
      ⟨a0, a2, bb0, bb2, ha, hbb, h0s, h2s, hk2, he1, he2, hM1, hM2⟩
    exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' bh bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
      hco_23 hsum1 hsum2 hsum_f hperm hbh3 pl0 pl1 pl3 hpl0 hpl1 hpl3 hf1 hf3 hs0_e hs1_e hs2_e
      hs0 hs1 hs2 a0 0 a2 bb0 0 bb2 (by clear * - ha; omega) (by clear * - hbb; omega)
      h0s (by simp) h2s (by clear * - hk2 hco_len; omega) (by clear * - heb_sum hco_len; omega)
      (by clear * - he1; omega) (by clear * - he2; omega)
      (by clear * - hM1; omega) (by clear * - hM2; omega) hd

private lemma s5_originB_M3Y3_sw {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (h3t : 3 ≤ t)
    (b0 b1' b2' : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true) (hb0_3 : 3 ≤ b0.deg)
    (hb_ord : b0.deg ≥ b1'.deg ∧ b1'.deg ≥ b2'.deg)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) (hco_3 : 3 ∈ co)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hDpos : 0 < s5ItemsDF [b0, b1', b2'])
    (hops_12 : ∀ it ∈ [b0, b1', b2'], ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hBU_sum : (t - 3) + (p - 2) + (q - 2) = (b0.dF + b1'.dF + b2'.dF) + (3 * co.count 3 + 2 * co.count 2 + 3))
    (hB0_ge2 : 2 ≤ t - 3) (hc3_pos : 1 ≤ co.count 3)
    (hsw : (3 ≤ b1'.deg ∧ b0.dF < b1'.dF ∧ b2'.dF ≤ b1'.dF) ∨
      (3 ≤ b2'.deg ∧ b0.dF < b2'.dF ∧ b1'.dF < b2'.dF))
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hops0 : ∀ op ∈ b0.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b0 (by simp) op hop).2
  have hops1 : ∀ op ∈ b1'.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b1' (by simp) op hop).2
  have hops2 : ∀ op ∈ b2'.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b2' (by simp) op hop).2
  let bh := if 3 ≤ b1'.deg ∧ b0.dF < b1'.dF ∧ b2'.dF ≤ b1'.dF then b1' else b2'
  let bp1 := if 3 ≤ b1'.deg ∧ b0.dF < b1'.dF ∧ b2'.dF ≤ b1'.dF then b2' else b1'
  have hbh_p : 3 ≤ bh.deg ∧ ({bh, bp1, b0} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item) ∧
      bp1.deg ≤ b0.deg ∧ b0.dF < bh.dF ∧ bp1.dF ≤ bh.dF := by
    dsimp only [bh, bp1]; split_ifs with h1
    · exact ⟨h1.1, by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel, by omega, h1.2.1, h1.2.2⟩
    · have h2 : 3 ≤ b2'.deg ∧ b0.dF < b2'.dF ∧ b1'.dF < b2'.dF := by
        rcases hsw with h | h; exact (h1 h).elim; exact h
      exact ⟨h2.1, by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel, hb_ord.1, h2.2.1, by omega⟩
  rcases hbh_p with ⟨hbh_3, hbh_perm, hbp1_le_b0, hb0_lt_bh, hbp1_le_bh⟩
  have hdf_p : bh.dF + bp1.dF + b0.dF = b0.dF + b1'.dF + b2'.dF := by
    have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hbh_perm
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  have hops_h : ∀ op ∈ bh.ops, s5OpDF op ≤ 2 := by dsimp only [bh]; split_ifs <;> assumption
  have hops_p1 : ∀ op ∈ bp1.ops, s5OpDF op ≤ 2 := by dsimp only [bp1]; split_ifs <;> assumption
  rcases s5_place_ops_2 bp1.ops (f_pref := 1) (f_alt := 0) (by decide) (D_max := 2) (by omega) hops_p1
    (cap_pref := p - 2) (cap_alt := t - 3)
    (by rw [s5_list_map_s5OpDF]; change bp1.dF + 1 ≤ (p - 2) + (t - 3); clear * - hBU_sum hdf_p hb0_lt_bh hbp1_le_bh hpq hqt hp2 hq3 h3t hc3_pos; omega) with
    ⟨pl1, hpl1_m, hpl1_f, hs1_1, hs0_1, hsp1⟩
  obtain ⟨s1_1, hs1_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_1, hs0_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs2_1 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl1 2 (fun z hz => by rcases hpl1_f z hz with h | h <;> simp [h])
  have htot1 : s1_1 + s0_1 = bp1.dF := by
    have := s5_placed_sum_tot pl1; rw [hpl1_m, hs2_1] at this; rw [hs1_1e, hs0_1e]; simp [S5Item.dF] at this ⊢; omega
  have hfit3 : (b0.ops.map s5OpDF).sum + 1 ≤ (q - 2) + ((t - 3) - s0_1) := by
    rw [s5_list_map_s5OpDF]; change b0.dF + 1 ≤ (q - 2) + ((t - 3) - s0_1)
    rcases hsp1 with h0 | hsp
    · rw [← hs0_1e] at h0; rw [h0, Nat.sub_zero]; clear * - hBU_sum hdf_p hb0_lt_bh hbp1_le_bh hpq hqt hp2 hq3 h3t hc3_pos; omega
    · rw [← hs1_1e] at hsp; clear * - hBU_sum hdf_p hsp htot1 hs1_1 hs1_1e hs0_1 hs0_1e hc3_pos; omega
  rcases s5_place_ops_2 b0.ops (f_pref := 2) (f_alt := 0) (by decide) (D_max := 2) (by omega) hops0
    (cap_pref := q - 2) (cap_alt := (t - 3) - s0_1) hfit3 with ⟨pl3, hpl3_m, hpl3_f, hs2_3, hs0_3, hsp3⟩
  obtain ⟨s2_3, hs2_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_3, hs0_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs1_3 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl3 1 (fun z hz => by rcases hpl3_f z hz with h | h <;> simp [h])
  have htot3 : s2_3 + s0_3 = b0.dF := by
    have := s5_placed_sum_tot pl3; rw [hpl3_m, hs1_3] at this; rw [hs2_3e, hs0_3e]; simp [S5Item.dF] at this ⊢; omega
  rcases s5_place_ops_3_drain120 bh.ops (D_max := 2) (by omega) hops_h
    (cap0 := (t - 3) - s0_1 - s0_3) (cap1 := (p - 2) - s1_1) (cap2 := (q - 2) - s2_3)
    (by rw [s5_list_map_s5OpDF]; change bh.dF + 2 * (2 - 1) ≤ ((t - 3) - s0_1 - s0_3) + ((p - 2) - s1_1) + ((q - 2) - s2_3); clear * - hBU_sum hdf_p htot1 htot3 hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e hc3_pos; omega) with
    ⟨pl0, hpl0_m, hs0_0, hs1_0, hs2_0, hdr1, hdr0⟩
  obtain ⟨s0_0, hs0_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s1_0, hs1_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s2_0, hs2_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have htot0 : s0_0 + s1_0 + s2_0 = bh.dF := by
    have := s5_placed_sum_tot pl0; rw [hpl0_m] at this; rw [hs0_0e, hs1_0e, hs2_0e]; exact this
  have hf1' : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1 := fun z hz => (hpl1_f z hz).symm
  have hf3' : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2 := fun z hz => (hpl3_f z hz).symm
  by_cases hm1_le1 : (p - 2) - (s1_0 + s1_1) ≤ 1
  · have hm0_1 : 1 ≤ (t - 3) - (s0_0 + s0_1 + s0_3) := by
      rcases hdr0 with h0z | ⟨h1d, h2d⟩
      · rw [← hs0_0e] at h0z
        rcases hsp1 with h01 | hsp1'
        · rcases hsp3 with h03 | hsp3'
          · rw [← hs0_1e] at h01; rw [← hs0_3e] at h03; clear * - h0z h01 h03 hB0_ge2; omega
          · rw [← hs0_1e] at h01; rw [← hs2_3e] at hsp3'
            clear * - h0z h01 hsp3' htot3 hs2_3 hs2_3e hs0_3 hs0_3e hBU_sum hdf_p hb0_lt_bh hbp1_le_bh hpq hqt hp2 hq3 h3t hc3_pos; omega
        · rcases hsp3 with h03 | hsp3'
          · rw [← hs0_3e] at h03; rw [← hs1_1e] at hsp1'
            clear * - h0z h03 hsp1' htot1 hs1_1 hs1_1e hs0_1 hs0_1e hBU_sum hdf_p hb0_lt_bh hbp1_le_bh hpq hqt hp2 hq3 h3t hc3_pos; omega
          · rw [← hs1_1e] at hsp1'; rw [← hs2_3e] at hsp3'
            clear * - h0z hsp1' hsp3' htot1 htot3 hs1_1 hs1_1e hs2_3 hs2_3e hs0_1 hs0_1e hs0_3 hs0_3e hBU_sum hdf_p hc3_pos; omega
      · rw [← hs1_0e] at h1d; rw [← hs2_0e] at h2d
        clear * - hBU_sum hdf_p htot0 htot1 htot3 h1d h2d hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e hc3_pos; omega
    by_cases hm2_le : (q - 2) - (s2_0 + s2_3) ≤ ((t - 3) - (s0_0 + s0_1 + s0_3)) + ((p - 2) - (s1_0 + s1_1)) + 1
    · exact s5_m3y3_finish_c1_zero hp2 hq3 h3t b0 b1' b2' bh bp1 b0 c_in co hclen hb_all hcpw hc_all
        hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hbh_perm hbh_3 pl0 pl1 pl3 hpl0_m hpl1_m hpl3_m
        hf1' hf3' (by rw [hs0_0e, hs0_1e, hs0_3e]) (by rw [hs1_0e, hs1_1e, hs1_3, add_zero])
        (by rw [hs2_0e, hs2_1, hs2_3e]; omega)
        (by clear * - hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega)
        (by clear * - hs1_0 hs1_0e hs1_1 hs1_1e; omega)
        (by clear * - hs2_0 hs2_0e hs2_3 hs2_3e; omega)
        hm0_1 hm1_le1 (Or.inr ⟨hm2_le, hbp1_le_b0⟩) hd
    · have hcase_alt : s0_0 = 0 ∧ s0_3 = 0 ∧ s1_1 = 0 ∧ s1_0 = 1 ∧ p - 2 = 1 ∧ bh.dF + s2_3 ≤ q - 2 := by
        rcases hdr0 with h0z | ⟨_, h2d⟩
        · rw [← hs0_0e] at h0z
          rcases hsp1 with h01 | hsp1'
          · rcases hsp3 with h03 | hsp3'
            · rw [← hs0_1e] at h01; rw [← hs0_3e] at h03; clear * - hm2_le h0z h01 h03 hqt hq3 h3t; omega
            · rw [← hs2_3e] at hsp3'; clear * - hm2_le hsp3' hs2_3 hs2_3e hm0_1; omega
          · rw [← hs1_1e] at hsp1'
            rcases hsp3 with h03 | hsp3'
            · rw [← hs0_3e] at h03
              clear * - hm2_le h0z h03 hsp1' htot0 htot1 htot3 hbp1_le_bh hqt hq3 h3t hpq hp2 hs0_1 hs0_1e hs1_1 hs1_1e hs1_0 hs1_0e hs2_0 hs2_0e hs2_3 hs2_3e hm0_1; omega
            · rw [← hs2_3e] at hsp3'; clear * - hm2_le hsp3' hs2_3 hs2_3e hm0_1; omega
        · rw [← hs2_0e] at h2d; clear * - hm2_le h2d hs2_0 hs2_0e hm0_1; omega
      let pl0_alt : List (S5Op × Fin 3) := bh.ops.map (fun op => (op, (2 : Fin 3)))
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      have ha_m : pl0_alt.map Prod.fst = bh.ops := by simp [pl0_alt, List.map_map, Function.comp_def]
      have ha_s0 : (pl0_alt.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
        simp [pl0_alt, List.map_map, Function.comp_def, h20]
      have ha_s1 : (pl0_alt.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
        simp [pl0_alt, List.map_map, Function.comp_def, h21]
      have ha_s2 : (pl0_alt.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = bh.dF := by
        simp only [pl0_alt, List.map_map, Function.comp_def, ↓reduceIte, s5_list_map_s5OpDF]; rfl
      exact s5_m3y3_finish_c1_zero hp2 hq3 h3t b0 b1' b2' bh bp1 b0 c_in co hclen hb_all hcpw hc_all
        hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hbh_perm hbh_3 pl0_alt pl1 pl3 ha_m hpl1_m hpl3_m
        hf1' hf3' (s0 := s0_1) (s1 := 0) (s2 := bh.dF + s2_3)
        (by rw [ha_s0, ← hs0_1e, ← hs0_3e]; clear * - hcase_alt; omega)
        (by rw [ha_s1, ← hs1_1e, hs1_3]; clear * - hcase_alt; omega)
        (by rw [ha_s2, hs2_1, ← hs2_3e]; omega)
        (by clear * - hs0_1 hs0_1e hcase_alt; omega)
        (by clear * - hcase_alt; omega)
        hcase_alt.2.2.2.2.2
        (by clear * - hm0_1 hcase_alt; omega)
        (by clear * - hcase_alt; omega)
        (Or.inr ⟨by clear * - hcase_alt htot1 hbp1_le_bh hqt hq3 h3t; omega, hbp1_le_b0⟩) hd
  · have hs20_z : s2_0 + s0_0 = 0 := by
      rcases hdr1 with h | h
      · rw [← hs2_0e, ← hs0_0e] at h; exact h
      · rw [← hs1_0e] at h; clear * - hm1_le1 h hs1_0 hs1_0e hs1_1 hs1_1e; omega
    have hs0_1_z : s0_1 = 0 := by
      rcases hsp1 with h | h
      · rw [← hs0_1e] at h; exact h
      · rw [← hs1_1e] at h; clear * - hm1_le1 h hs1_1 hs1_1e; omega
    have hp_ge : bh.dF + bp1.dF + 2 ≤ p - 2 := by
      clear * - hm1_le1 hs20_z hs0_1_z htot0 htot1 hs1_0 hs1_0e hs1_1 hs1_1e; omega
    let pl1' : List (S5Op × Fin 3) := bp1.ops.map (fun op => (op, (1 : Fin 3)))
    let pl3' : List (S5Op × Fin 3) := bh.ops.map (fun op => (op, (2 : Fin 3)))
    have h1s : (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = bp1.dF := by
      simpa [pl1', S5Item.dF] using s5_const_face_sum bp1.ops 1 1
    have h3s : (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = bh.dF := by
      simpa [pl3', S5Item.dF] using s5_const_face_sum bh.ops 2 2
    have h1z0 : (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have h1z2 : (pl1'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have h3z0 : (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have h3z1 : (pl3'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hperm' : ({b0, bp1, bh} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item) := by
      rw [← hbh_perm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    have hdom_bh : bh.deg - 2 ≤ (b0.deg - 3) + 1 := by
      have : bh.deg ≤ b0.deg := by dsimp only [bh]; split_ifs <;> omega
      clear * - this hb0_3; omega
    have hops0_pos : ∀ op ∈ b0.ops, 1 ≤ s5OpDF op := fun op hop => (hops_12 b0 (by simp) op hop).1
    rcases s5_place_ops_3_keep_bal b0.ops (D_max := 2) (r0 := t - 3) (r1 := (p - 2) - bp1.dF)
      (r2 := (q - 2) - bh.dF) (by omega) hops0_pos hops0 hB0_ge2
      (by rw [s5_list_map_s5OpDF]; change b0.dF + 2 * 2 ≤ (t - 3) + ((p - 2) - bp1.dF) + ((q - 2) - bh.dF)
          clear * - hBU_sum hdf_p hp_ge hpq hp2 hc3_pos; omega)
      (by rw [s5_list_map_s5OpDF]; change (p - 2) - bp1.dF ≤ (t - 3) + ((q - 2) - bh.dF) + b0.dF
          clear * - hp_ge hpq hqt hp2 hq3 h3t; omega)
      (by rw [s5_list_map_s5OpDF]; change (q - 2) - bh.dF ≤ (t - 3) + ((p - 2) - bp1.dF) + b0.dF
          clear * - hp_ge hpq hqt hp2 hq3 h3t; omega) with
      ⟨pl0', hpl0'_m, hs0_0', hs1_0', hs2_0', hkeep'⟩
    obtain ⟨s0_0', hs0_0'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    obtain ⟨s1_0', hs1_0'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    obtain ⟨s2_0', hs2_0'e⟩ : ∃ x, x = (pl0'.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    rcases hkeep' with ⟨hm0_2, hm1_b, hm2_b, _⟩ | ⟨hm1_1, hm2_1⟩
    · exact s5_m3y3_finish_bal hp2 hpq hq3 hqt h3t b0 b1' b2' b0 bp1 bh c_in co hclen hb_all hcpw
        hc_all hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hDpos hops_12 hperm' hb0_3
        (by clear * - hbp1_le_b0 hb0_3; omega) hdom_bh pl0' pl1' pl3' hpl0'_m
        (by simp [pl1', List.map_map, Function.comp_def])
        (by simp [pl3', List.map_map, Function.comp_def])
        (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
        (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
        (s0 := s0_0') (s1 := s1_0' + bp1.dF) (s2 := s2_0' + bh.dF)
        (by rw [← hs0_0'e, h1z0, h3z0]; omega)
        (by rw [← hs1_0'e, h1s, h3z1]; omega)
        (by rw [← hs2_0'e, h1z2, h3s]; omega)
        (by clear * - hs0_0' hs0_0'e; omega)
        (by clear * - hp_ge hs1_0' hs1_0'e; omega)
        (by clear * - hp_ge hpq hp2 hs2_0' hs2_0'e; omega)
        (by clear * - hm0_2 hs0_0'e; omega)
        (by clear * - hm1_b hp_ge hpq hp2 hs0_0' hs0_0'e hs1_0' hs1_0'e hs2_0' hs2_0'e; omega)
        (by clear * - hm2_b hp_ge hpq hp2 hs0_0' hs0_0'e hs1_0' hs1_0'e hs2_0' hs2_0'e; omega) hd
    · rcases s5_co_23_eq_rep co hco_23 with ⟨_, hco_len, _⟩
      have htot0' : s0_0' + s1_0' + s2_0' = b0.dF := by
        have := s5_placed_sum_tot pl0'; rw [hpl0'_m] at this; rw [hs0_0'e, hs1_0'e, hs2_0'e]; exact this
      have hm0_all : 3 * co.count 3 + 2 * co.count 2 + 1 ≤ (t - 3) - s0_0' := by
        clear * - hBU_sum hdf_p htot0' hp_ge hpq hp2 hm1_1 hm2_1 hs0_0' hs0_0'e hs1_0' hs1_0'e hs2_0' hs2_0'e; omega
      have hm01_all : 3 * co.count 3 + 2 * co.count 2 + 2 ≤ ((t - 3) - s0_0') + ((p - 2) - (s1_0' + bp1.dF)) := by
        clear * - hBU_sum hdf_p htot0' hp_ge hpq hp2 hm2_1 hs0_0' hs0_0'e hs1_0' hs1_0'e hs2_0' hs2_0'e; omega
      have hm02_all : 3 * co.count 3 + 2 * co.count 2 + 2 ≤ ((t - 3) - s0_0') + ((q - 2) - (s2_0' + bh.dF)) := by
        clear * - hBU_sum hdf_p htot0' hp_ge hpq hp2 hm1_1 hs0_0' hs0_0'e hs1_0' hs1_0'e hs2_0' hs2_0'e; omega
      have heb_all : (b0.deg - 3) + (bp1.deg - 2) + (bh.deg - 2) = co.count 3 + co.count 2 + 1 := by
        have hdeg_s : b0.deg + bp1.deg + bh.deg = b0.deg + b1'.deg + b2'.deg := by
          have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hperm'
          simpa [Multiset.insert_eq_cons, add_assoc] using this
        have h12' : 2 ≤ bp1.deg ∧ 2 ≤ bh.deg := by
          have hm1 : bp1 ∈ [b0, b1', b2'] := by dsimp only [bp1]; split_ifs <;> simp
          have hm3 : bh ∈ [b0, b1', b2'] := by dsimp only [bh]; split_ifs <;> simp
          exact ⟨(hb_all _ hm1).1, (hb_all _ hm3).1⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1
        clear * - hdeg_s hb0_3 h12' hsum1 hco_len; omega
      exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' b0 bp1 bh c_in co hclen hb_all hcpw hc_all hc_degs
        hco_23 hsum1 hsum2 hsum_f hperm' hb0_3 pl0' pl1' pl3' hpl0'_m
        (by simp [pl1', List.map_map, Function.comp_def])
        (by simp [pl3', List.map_map, Function.comp_def])
        (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
        (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
        (s0 := s0_0') (s1 := s1_0' + bp1.dF) (s2 := s2_0' + bh.dF)
        (by rw [← hs0_0'e, h1z0, h3z0, add_zero, add_zero])
        (by rw [← hs1_0'e, h1s, h3z1, add_zero])
        (by rw [← hs2_0'e, h1z2, h3s, add_zero])
        (by clear * - hs0_0' hs0_0'e; omega)
        (by clear * - hp_ge hs1_0' hs1_0'e; omega)
        (by clear * - hp_ge hpq hp2 hs2_0' hs2_0'e; omega)
        (co.count 3) 0 0 (co.count 2) 0 0 (by clear * -; omega) (by clear * -; omega)
        (by clear * - hm0_all; omega) (Nat.zero_le _) (Nat.zero_le _)
        (by clear * - heb_all hco_len; omega) (by clear * - heb_all hco_len; omega)
        (by clear * - hm0_all; omega) (by clear * - hm0_all; omega)
        (by clear * - hm0_all hm01_all heb_all; omega) (by clear * - hm0_all hm02_all heb_all; omega) hd

private lemma s5_originB_M3Y3_nosw_r1 {d p q t b₁ s0_1 s1_1 s0_3 s2_3 r0 r1 r2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (h3t : 3 ≤ t)
    (b0 b1' b2' bp1 bp3 : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true) (hb0_3 : 3 ≤ b0.deg)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hco_len : co.length = co.count 3 + co.count 2)
    (hS_eq : b₁ + 1 + co.length = 3 * co.count 3 + 2 * co.count 2 + 3)
    (hBU_sum : (t - 3) + (p - 2) + (q - 2) = (b0.dF + b1'.dF + b2'.dF) + (3 * co.count 3 + 2 * co.count 2 + 3))
    (hc3_pos : 1 ≤ co.count 3)
    (hbp_perm : ({b0, bp1, bp3} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item))
    (_hbp13_dF : bp1.dF ≤ bp3.dF)
    (hdf_p : b0.dF + bp1.dF + bp3.dF = b0.dF + b1'.dF + b2'.dF)
    (hbp3_bd : 2 * bp3.dF ≤ (b0.dF + b1'.dF + b2'.dF) + (b₁ + 2))
    (hbp3_ge3_le : 3 ≤ bp3.deg → bp3.dF ≤ b0.dF)
    (pl1 pl3 : List (S5Op × Fin 3))
    (hpl1_m : pl1.map Prod.fst = bp1.ops) (hpl3_m : pl3.map Prod.fst = bp3.ops)
    (hf1' : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3' : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hs1_1e : s1_1 = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs0_1e : s0_1 = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs2_1 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0)
    (hs1_1 : s1_1 ≤ p - 2) (hs0_1 : s0_1 ≤ t - 3)
    (hsp1 : s0_1 = 0 ∨ p - 2 ≤ s1_1 + 1) (htot1 : s1_1 + s0_1 = bp1.dF)
    (hs2_3e : s2_3 = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0_3e : s0_3 = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_3 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0)
    (hs2_3 : s2_3 ≤ q - 2) (hs0_3 : s0_3 ≤ (t - 3) - s0_1)
    (hsp3 : s0_3 = 0 ∨ q - 2 ≤ s2_3 + 1) (htot3 : s2_3 + s0_3 = bp3.dF)
    (hr0 : r0 = (t - 3) - s0_1 - s0_3) (hr1 : r1 = (p - 2) - s1_1) (hr2 : r2 = (q - 2) - s2_3)
    (hr1_big : r0 + r2 + b0.dF < r1)
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmem : ∀ u, u ∈ ({b0, bp1, bp3} : Multiset S5Item) → u ∈ [b0, b1', b2'] := by
    intro u hu; rw [hbp_perm] at hu; simpa [Multiset.insert_eq_cons] using hu
  have hs0_1_z : s0_1 = 0 := by
    rcases hsp1 with h0 | hsp
    · exact h0
    · clear * - hr1_big hr0 hr1 hr2 hsp htot1 htot3 hBU_sum hdf_p hc3_pos hs1_1 hs0_1 hs2_3 hs0_3; omega
  have hbp3_2 : bp3.deg = 2 := by
    by_contra hne2
    have h3 : 3 ≤ bp3.deg := by
      have h2 := (hb_all bp3 (hmem bp3 (by simp))).1; clear * - h2 hne2; omega
    have hle0 := hbp3_ge3_le h3
    clear * - hr1_big hr0 hr1 hr2 hs0_1_z htot1 htot3 hle0 hpq hqt hp2 hq3 h3t hs1_1 hs0_1 hs2_3 hs0_3; omega
  have hr2_1 : r2 ≤ 1 := by
    rcases hsp3 with h0 | hsp
    · clear * - hr1_big hr0 hr1 hr2 hs0_1_z h0 htot1 htot3 hpq hqt hp2 hq3 h3t hs1_1 hs0_1 hs2_3; omega
    · clear * - hr2 hsp hs2_3; omega
  have hr0_1 : 1 ≤ r0 := by
    clear * - hr1_big hr0 hr1 hr2 hs0_1_z hr2_1 htot1 htot3 hbp3_bd hBU_sum hdf_p hS_eq hco_len hc3_pos hpq hqt hp2 hq3 h3t hs1_1 hs0_1 hs2_3 hs0_3; omega
  let pl0 : List (S5Op × Fin 3) := b0.ops.map (fun op => (op, (1 : Fin 3)))
  have hpl0_m : pl0.map Prod.fst = b0.ops := by simp [pl0, List.map_map, Function.comp_def]
  have hs0_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
    rw [s5_const_face_sum, if_neg (by decide)]
  have hs1_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = b0.dF := by
    simpa [pl0, S5Item.dF] using s5_const_face_sum b0.ops 1 1
  have hs2_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 := by
    rw [s5_const_face_sum, if_neg (by decide)]
  have hm_sum : r0 + (r1 - b0.dF) + r2 = 3 * co.count 3 + 2 * co.count 2 + 3 := by
    clear * - hr1_big hr0 hr1 hr2 htot1 htot3 hBU_sum hdf_p hs1_1 hs0_1 hs2_3 hs0_3; omega
  rcases s5_pack_m3y3_2bin hc3_pos hm_sum hr2_1 hr0_1 with ⟨a0, a1, bb0, bb1, ha, hbb, h0s, h1s, he2, he1⟩
  have heb_all : (b0.deg - 3) + (bp1.deg - 2) + (bp3.deg - 2) = co.count 3 + co.count 2 + 1 := by
    have hdeg_s : b0.deg + bp1.deg + bp3.deg = b0.deg + b1'.deg + b2'.deg := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hbp_perm
      simpa [Multiset.insert_eq_cons, add_assoc] using this
    have h12' : 2 ≤ bp1.deg := (hb_all bp1 (hmem bp1 (by simp))).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1
    clear * - hdeg_s hb0_3 h12' hbp3_2 hsum1 hco_len; omega
  exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' b0 bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
    hco_23 hsum1 hsum2 hsum_f hbp_perm hb0_3 pl0 pl1 pl3 hpl0_m hpl1_m hpl3_m hf1' hf3'
    (s0 := s0_1 + s0_3) (s1 := b0.dF + s1_1) (s2 := s2_3)
    (by rw [hs0_0, ← hs0_1e, ← hs0_3e, zero_add])
    (by rw [hs1_0, ← hs1_1e, hs1_3, add_zero])
    (by rw [hs2_0, hs2_1, ← hs2_3e, zero_add, zero_add])
    (by clear * - hr0 hs0_1 hs0_3; omega)
    (by clear * - hr1 hr1_big hs1_1; omega) (by clear * - hr2 hs2_3; omega)
    a0 a1 0 bb0 bb1 0 (by clear * - ha; omega) (by clear * - hbb; omega)
    (by have : (t - 3) - (s0_1 + s0_3) = r0 := by clear * - hr0 hs0_1 hs0_3; omega
        rw [this]; exact h0s)
    (by have : (p - 2) - (b0.dF + s1_1) = r1 - b0.dF := by clear * - hr1 hs1_1; omega
        rw [this]; exact h1s)
    (Nat.zero_le _)
    (by clear * - heb_all hco_len; omega) (by rw [hbp3_2]; clear * - ha hbb hco_len; omega)
    (by have h0 : (t - 3) - (s0_1 + s0_3) = r0 := by clear * - hr0 hs0_1 hs0_3; omega
        have h1 : (p - 2) - (b0.dF + s1_1) = r1 - b0.dF := by clear * - hr1 hs1_1; omega
        rw [h0, h1]; clear * - he1; omega)
    (by have h0 : (t - 3) - (s0_1 + s0_3) = r0 := by clear * - hr0 hs0_1 hs0_3; omega
        rw [h0, ← hr2]; clear * - he2; omega)
    (by have h0 : (t - 3) - (s0_1 + s0_3) = r0 := by clear * - hr0 hs0_1 hs0_3; omega
        have h1 : (p - 2) - (b0.dF + s1_1) = r1 - b0.dF := by clear * - hr1 hs1_1; omega
        rw [h0, h1]; clear * - h0s h1s ha hbb hm_sum heb_all hr2_1; omega)
    (by rw [hbp3_2]
        have h0 : (t - 3) - (s0_1 + s0_3) = r0 := by clear * - hr0 hs0_1 hs0_3; omega
        rw [h0, ← hr2]; clear * - he2 h0s; omega) hd

private lemma s5_originB_M3Y3_nosw {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (h3t : 3 ≤ t)
    (b0 b1' b2' : S5Item) (c_in : List S5Item) (co : List ℕ)
    (hclen : c_in.length = 3)
    (hb_all : ∀ it ∈ [b0, b1', b2'], it.valid true) (hb0_3 : 3 ≤ b0.deg)
    (hb_ord : b0.deg ≥ b1'.deg ∧ b1'.deg ≥ b2'.deg)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) (hco_3 : 3 ∈ co)
    (hsum1 : ([b0, b1', b2'].map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : ([b0, b1', b2'].map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF [b0, b1', b2'] + b₁ + 1 + co.length)
    (hDpos : 0 < s5ItemsDF [b0, b1', b2'])
    (hops_12 : ∀ it ∈ [b0, b1', b2'], ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hdeg2 : ∀ it ∈ [b0, b1', b2'], it.deg = 2 → it.dF = 0 ∨ 2 * it.dF ≤ s5ItemsDF [b0, b1', b2'] + (b₁ + 2))
    (hco_len : co.length = co.count 3 + co.count 2)
    (hS_eq : b₁ + 1 + co.length = 3 * co.count 3 + 2 * co.count 2 + 3)
    (hD_eq : s5ItemsDF [b0, b1', b2'] = b0.dF + b1'.dF + b2'.dF)
    (hBU_sum : (t - 3) + (p - 2) + (q - 2) = (b0.dF + b1'.dF + b2'.dF) + (3 * co.count 3 + 2 * co.count 2 + 3))
    (hB0_ge2 : 2 ≤ t - 3) (hc3_pos : 1 ≤ co.count 3)
    (hsw : ¬ ((3 ≤ b1'.deg ∧ b0.dF < b1'.dF ∧ b2'.dF ≤ b1'.dF) ∨
      (3 ≤ b2'.deg ∧ b0.dF < b2'.dF ∧ b1'.dF < b2'.dF)))
    (hd : d = p + q + t + s5ItemsDS [b0, b1', b2']) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS [b0, b1', b2']) 1 ∧
      fullCycleType y = s5ItemsWMs [b0, b1', b2'] + s5ItemsBExt [b0, b1', b2'] + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt [b0, b1', b2'] + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let c3 := co.count 3; let c2 := co.count 2
  have hops0 : ∀ op ∈ b0.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b0 (by simp) op hop).2
  have hops1 : ∀ op ∈ b1'.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b1' (by simp) op hop).2
  have hops2 : ∀ op ∈ b2'.ops, s5OpDF op ≤ 2 := fun op hop => (hops_12 b2' (by simp) op hop).2
  let bp1 := if b1'.dF < b2'.dF then b1' else b2'
  let bp3 := if b1'.dF < b2'.dF then b2' else b1'
  have hbp_p : ({b0, bp1, bp3} : Multiset S5Item) = ({b0, b1', b2'} : Multiset S5Item) ∧
      bp1.dF ≤ bp3.dF ∧ (bp1.dF = bp3.dF → bp1.deg ≤ bp3.deg) ∧
      bp1.deg - 2 ≤ (b0.deg - 3) + 1 ∧ bp3.deg - 2 ≤ (b0.deg - 3) + 1 := by
    dsimp only [bp1, bp3]; split_ifs with h12
    · exact ⟨rfl, by omega, fun h => by omega, by clear * - hb_ord hb0_3; omega, by clear * - hb_ord hb0_3; omega⟩
    · exact ⟨by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel, by omega,
        fun _ => hb_ord.2, by clear * - hb_ord hb0_3; omega, by clear * - hb_ord hb0_3; omega⟩
  rcases hbp_p with ⟨hbp_perm, hbp13_dF, hbp13_tie, hbp1_dom, hbp3_dom⟩
  have hdf_p : b0.dF + bp1.dF + bp3.dF = b0.dF + b1'.dF + b2'.dF := by
    have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hbp_perm
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  have hbp3_bd : 2 * bp3.dF ≤ (b0.dF + b1'.dF + b2'.dF) + (b₁ + 2) := by
    by_cases h3 : 3 ≤ bp3.deg
    · have hle : bp3.dF ≤ b0.dF := by
        dsimp only [bp3] at h3 ⊢; split_ifs at h3 ⊢ with h12 <;> (clear * - hsw h3 h12; omega)
      clear * - hle hdf_p; omega
    · have h2 : bp3.deg = 2 := by
        have hm : bp3 ∈ [b0, b1', b2'] := by dsimp only [bp3]; split_ifs <;> simp
        have := (hb_all bp3 hm).1; omega
      rcases hdeg2 bp3 (by dsimp only [bp3]; split_ifs <;> simp) h2 with h0 | hle
      · omega
      · rw [← hD_eq]; exact hle
  have hops_p1 : ∀ op ∈ bp1.ops, s5OpDF op ≤ 2 := by dsimp only [bp1]; split_ifs <;> assumption
  have hops_p3 : ∀ op ∈ bp3.ops, s5OpDF op ≤ 2 := by dsimp only [bp3]; split_ifs <;> assumption
  rcases s5_place_ops_2 bp1.ops (f_pref := 1) (f_alt := 0) (by decide) (D_max := 2) (by omega) hops_p1
    (cap_pref := p - 2) (cap_alt := t - 3)
    (by rw [s5_list_map_s5OpDF]; change bp1.dF + 1 ≤ (p - 2) + (t - 3); clear * - hBU_sum hdf_p hbp13_dF hpq hqt hp2 hq3 h3t hc3_pos; omega) with
    ⟨pl1, hpl1_m, hpl1_f, hs1_1, hs0_1, hsp1⟩
  obtain ⟨s1_1, hs1_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_1, hs0_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs2_1 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl1 2 (fun z hz => by rcases hpl1_f z hz with h | h <;> simp [h])
  have htot1 : s1_1 + s0_1 = bp1.dF := by
    have := s5_placed_sum_tot pl1; rw [hpl1_m, hs2_1] at this; rw [hs1_1e, hs0_1e]; simp [S5Item.dF] at this ⊢; omega
  have hfit3 : (bp3.ops.map s5OpDF).sum + 1 ≤ (q - 2) + ((t - 3) - s0_1) := by
    rw [s5_list_map_s5OpDF]; change bp3.dF + 1 ≤ (q - 2) + ((t - 3) - s0_1)
    rcases hsp1 with h0 | hsp
    · rw [← hs0_1e] at h0; rw [h0, Nat.sub_zero]
      clear * - hBU_sum hdf_p hbp3_bd hS_eq hco_len hpq hqt hp2 hq3 h3t hc3_pos; omega
    · rw [← hs1_1e] at hsp; clear * - hBU_sum hdf_p hsp htot1 hs1_1 hs1_1e hs0_1 hs0_1e hc3_pos; omega
  rcases s5_place_ops_2 bp3.ops (f_pref := 2) (f_alt := 0) (by decide) (D_max := 2) (by omega) hops_p3
    (cap_pref := q - 2) (cap_alt := (t - 3) - s0_1) hfit3 with ⟨pl3, hpl3_m, hpl3_f, hs2_3, hs0_3, hsp3⟩
  obtain ⟨s2_3, hs2_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_3, hs0_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs1_3 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl3 1 (fun z hz => by rcases hpl3_f z hz with h | h <;> simp [h])
  have htot3 : s2_3 + s0_3 = bp3.dF := by
    have := s5_placed_sum_tot pl3; rw [hpl3_m, hs1_3] at this; rw [hs2_3e, hs0_3e]; simp [S5Item.dF] at this ⊢; omega
  obtain ⟨r0, hr0⟩ : ∃ x, x = (t - 3) - s0_1 - s0_3 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, x = (p - 2) - s1_1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = (q - 2) - s2_3 := ⟨_, rfl⟩
  have hf1' : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1 := fun z hz => (hpl1_f z hz).symm
  have hf3' : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2 := fun z hz => (hpl3_f z hz).symm
  by_cases hr1_big : r0 + r2 + b0.dF < r1
  · exact s5_originB_M3Y3_nosw_r1 hp2 hpq hq3 hqt h3t b0 b1' b2' bp1 bp3 c_in co hclen hb_all hb0_3
      hcpw hc_all hc_degs hco_23 hsum1 hsum2 hsum_f hco_len hS_eq hBU_sum hc3_pos hbp_perm hbp13_dF
      hdf_p hbp3_bd
      (fun h3 => by dsimp only [bp3] at h3 ⊢; split_ifs at h3 ⊢ with h12 <;> (clear * - hsw h3 h12; omega))
      pl1 pl3 hpl1_m hpl3_m hf1' hf3' hs1_1e hs0_1e hs2_1
      (by rw [hs1_1e]; exact hs1_1) (by rw [hs0_1e]; exact hs0_1)
      (by rw [hs0_1e, hs1_1e]; exact hsp1) htot1 hs2_3e hs0_3e hs1_3
      (by rw [hs2_3e]; exact hs2_3) (by rw [hs0_3e]; exact hs0_3)
      (by rw [hs0_3e, hs2_3e]; exact hsp3) htot3 hr0 hr1 hr2 hr1_big hd
  · by_cases hr2_big : r0 + r1 + b0.dF < r2
    · have hs0_3_z : s0_3 = 0 := by
        rcases hsp3 with h0 | hsp
        · rw [← hs0_3e] at h0; exact h0
        · rw [← hs2_3e] at hsp
          clear * - hr2_big hr0 hr1 hr2 hsp htot1 htot3 hBU_sum hdf_p hc3_pos hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e; omega
      have hbp13_eq : bp1.dF = bp3.dF := by
        clear * - hr2_big hr0 hr1 hr2 hs0_3_z htot1 htot3 hbp13_dF hqt hq3 h3t hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e; omega
      have hbp13_deg : bp1.deg ≤ bp3.deg := hbp13_tie hbp13_eq
      have hr1_1 : r1 ≤ 1 := by
        rcases hsp1 with h0 | hsp
        · rw [← hs0_1e] at h0; clear * - hr2_big hr0 hr1 hr2 hs0_3_z hbp13_eq h0 htot1 htot3 hpq hqt hp2 hq3 h3t hs1_1 hs1_1e hs2_3 hs2_3e; omega
        · rw [← hs1_1e] at hsp; clear * - hr1 hsp hs1_1 hs1_1e; omega
      have hr0_1 : 1 ≤ r0 := by
        clear * - hr2_big hr0 hr1 hr2 hs0_3_z hbp13_eq hr1_1 htot1 htot3 hBU_sum hdf_p hpq hqt hp2 hq3 h3t hc3_pos hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e; omega
      have hm2_eq : r2 - b0.dF ≤ r0 + r1 + 1 := by
        clear * - hr2_big hr0 hr1 hr2 hs0_3_z htot1 htot3 hbp13_dF hpq hqt hp2 hq3 h3t hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e; omega
      let pl0 : List (S5Op × Fin 3) := b0.ops.map (fun op => (op, (2 : Fin 3)))
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      have hpl0_m : pl0.map Prod.fst = b0.ops := by simp [pl0, List.map_map, Function.comp_def]
      have hs0_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
        simp [pl0, List.map_map, Function.comp_def, h20]
      have hs1_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
        simp [pl0, List.map_map, Function.comp_def, h21]
      have hs2_0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = b0.dF := by
        simp only [pl0, List.map_map, Function.comp_def, ↓reduceIte, s5_list_map_s5OpDF]; rfl
      exact s5_m3y3_finish_c1_zero hp2 hq3 h3t b0 b1' b2' b0 bp1 bp3 c_in co hclen hb_all hcpw
        hc_all hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hbp_perm hb0_3 pl0 pl1 pl3 hpl0_m hpl1_m
        hpl3_m hf1' hf3' (s0 := s0_1 + s0_3) (s1 := s1_1) (s2 := b0.dF + s2_3)
        (by rw [hs0_0, ← hs0_1e, ← hs0_3e]; omega)
        (by rw [hs1_0, ← hs1_1e, hs1_3]; omega)
        (by rw [hs2_0, hs2_1, ← hs2_3e]; omega)
        (by clear * - hr0 hs0_1 hs0_1e hs0_3 hs0_3e; omega) (by clear * - hr1 hs1_1 hs1_1e; omega)
        (by clear * - hr2 hr2_big hs2_3 hs2_3e; omega)
        (by clear * - hr0 hr0_1; omega) (by clear * - hr1 hr1_1; omega)
        (Or.inr ⟨by clear * - hr0 hr1 hr2 hm2_eq hs2_3 hs2_3e; omega, hbp13_deg⟩) hd
    · have hr0_ge2 : 2 ≤ r0 := by
        by_contra hlt
        rcases hsp1 with h01 | hsp1'
        · rcases hsp3 with h03 | hsp3'
          · rw [← hs0_1e] at h01; rw [← hs0_3e] at h03; clear * - hr0 hlt h01 h03 hB0_ge2; omega
          · rw [← hs2_3e] at hsp3'
            clear * - hr0 hr1 hr2 hlt hr1_big hsp3' htot1 htot3 hBU_sum hdf_p hc3_pos hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
        · rw [← hs1_1e] at hsp1'
          clear * - hr0 hr1 hr2 hlt hr2_big hsp1' htot1 htot3 hBU_sum hdf_p hc3_pos hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
      have hops0_pos : ∀ op ∈ b0.ops, 1 ≤ s5OpDF op := fun op hop => (hops_12 b0 (by simp) op hop).1
      rcases s5_place_ops_3_keep_bal b0.ops (D_max := 2) (r0 := r0) (r1 := r1) (r2 := r2)
        (by omega) hops0_pos hops0 hr0_ge2
        (by rw [s5_list_map_s5OpDF]; change b0.dF + 2 * 2 ≤ r0 + r1 + r2; clear * - hr0 hr1 hr2 htot1 htot3 hBU_sum hdf_p hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e hs0_3 hs0_3e hc3_pos; omega)
        (by rw [s5_list_map_s5OpDF]; change r1 ≤ r0 + r2 + b0.dF; clear * - hr1_big; exact Nat.le_of_not_lt hr1_big)
        (by rw [s5_list_map_s5OpDF]; change r2 ≤ r0 + r1 + b0.dF; clear * - hr2_big; exact Nat.le_of_not_lt hr2_big) with
        ⟨pl0, hpl0_m, hs0_0, hs1_0, hs2_0, hkeep⟩
      obtain ⟨s0_0, hs0_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
      obtain ⟨s1_0, hs1_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
      obtain ⟨s2_0, hs2_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
      rcases hkeep with ⟨hm0_2, hm1_b, hm2_b, _⟩ | ⟨hm1_1, hm2_1⟩
      · exact s5_m3y3_finish_bal hp2 hpq hq3 hqt h3t b0 b1' b2' b0 bp1 bp3 c_in co hclen hb_all hcpw
          hc_all hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hDpos hops_12 hbp_perm hb0_3
          hbp1_dom hbp3_dom pl0 pl1 pl3 hpl0_m hpl1_m hpl3_m hf1' hf3'
          (s0 := s0_0 + s0_1 + s0_3) (s1 := s1_0 + s1_1) (s2 := s2_0 + s2_3)
          (by rw [← hs0_0e, ← hs0_1e, ← hs0_3e])
          (by rw [← hs1_0e, ← hs1_1e, hs1_3, add_zero])
          (by rw [← hs2_0e, hs2_1, ← hs2_3e, add_zero])
          (by clear * - hr0 hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega)
          (by clear * - hr1 hs1_0 hs1_0e hs1_1 hs1_1e; omega)
          (by clear * - hr2 hs2_0 hs2_0e hs2_3 hs2_3e; omega)
          (by clear * - hr0 hm0_2 hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega)
          (by clear * - hr0 hr1 hr2 hm1_b hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs0_3 hs0_3e hs1_1 hs1_1e hs2_3 hs2_3e; omega)
          (by clear * - hr0 hr1 hr2 hm2_b hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs0_3 hs0_3e hs1_1 hs1_1e hs2_3 hs2_3e; omega) hd
      · have htot0 : s0_0 + s1_0 + s2_0 = b0.dF := by
          have := s5_placed_sum_tot pl0; rw [hpl0_m] at this; rw [hs0_0e, hs1_0e, hs2_0e]; exact this
        have hm0_all : 3 * c3 + 2 * c2 + 1 ≤ (t - 3) - (s0_0 + s0_1 + s0_3) := by
          clear * - hBU_sum hdf_p htot0 htot1 htot3 hr0 hr1 hr2 hm1_1 hm2_1 hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
        have hm01_all : 3 * c3 + 2 * c2 + 2 ≤ ((t - 3) - (s0_0 + s0_1 + s0_3)) + ((p - 2) - (s1_0 + s1_1)) := by
          clear * - hBU_sum hdf_p htot0 htot1 htot3 hr0 hr1 hr2 hm2_1 hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
        have hm02_all : 3 * c3 + 2 * c2 + 2 ≤ ((t - 3) - (s0_0 + s0_1 + s0_3)) + ((q - 2) - (s2_0 + s2_3)) := by
          clear * - hBU_sum hdf_p htot0 htot1 htot3 hr0 hr1 hr2 hm1_1 hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
        have heb_all : (b0.deg - 3) + (bp1.deg - 2) + (bp3.deg - 2) = c3 + c2 + 1 := by
          have hdeg_s : b0.deg + bp1.deg + bp3.deg = b0.deg + b1'.deg + b2'.deg := by
            have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hbp_perm
            simpa [Multiset.insert_eq_cons, add_assoc] using this
          have h12' : 2 ≤ bp1.deg ∧ 2 ≤ bp3.deg := by
            have hm1 : bp1 ∈ [b0, b1', b2'] := by dsimp only [bp1]; split_ifs <;> simp
            have hm3 : bp3 ∈ [b0, b1', b2'] := by dsimp only [bp3]; split_ifs <;> simp
            exact ⟨(hb_all _ hm1).1, (hb_all _ hm3).1⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1
          clear * - hdeg_s hb0_3 h12' hsum1 hco_len; omega
        exact s5_m3y3_finish hp2 hq3 h3t b0 b1' b2' b0 bp1 bp3 c_in co hclen hb_all hcpw hc_all hc_degs
          hco_23 hsum1 hsum2 hsum_f hbp_perm hb0_3 pl0 pl1 pl3 hpl0_m hpl1_m hpl3_m hf1' hf3'
          (s0 := s0_0 + s0_1 + s0_3) (s1 := s1_0 + s1_1) (s2 := s2_0 + s2_3)
          (by rw [← hs0_0e, ← hs0_1e, ← hs0_3e])
          (by rw [← hs1_0e, ← hs1_1e, hs1_3, add_zero])
          (by rw [← hs2_0e, hs2_1, ← hs2_3e, add_zero])
          (by clear * - hr0 hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega)
          (by clear * - hr1 hs1_0 hs1_0e hs1_1 hs1_1e; omega)
          (by clear * - hr2 hs2_0 hs2_0e hs2_3 hs2_3e; omega)
          c3 0 0 c2 0 0 (by clear * -; omega) (by clear * -; omega) (by clear * - hm0_all; omega) (Nat.zero_le _) (Nat.zero_le _)
          (by clear * - heb_all hco_len; omega) (by clear * - heb_all hco_len; omega)
          (by clear * - hm0_all; omega) (by clear * - hm0_all; omega)
          (by clear * - hm0_all hm01_all heb_all; omega) (by clear * - hm0_all hm02_all heb_all; omega) hd

private lemma s5_originB_M3Y3 {d p q t b₁ : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (h3t : 3 ≤ t) (_hb1 : 1 ≤ b₁)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_degs : c_in.map S5Item.deg = [3, 3, 3])
    (_hco_ne : co ≠ []) (hco_23 : ∀ y ∈ co, 2 ≤ y ∧ y ≤ 3) (hco_3 : 3 ∈ co)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + co.length + 1)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = 9 + co.sum + 1)
    (hsum_f : p + q + t = 7 + s5ItemsDF b_cur + b₁ + 1 + co.length)
    (hDpos : 0 < s5ItemsDF b_cur)
    (hops_12 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hdeg2 : ∀ it ∈ b_cur, it.deg = 2 → it.dF = 0 ∨ 2 * it.dF ≤ s5ItemsDF b_cur + (b₁ + 2))
    (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases List.length_eq_three.mp hblen with ⟨b0, b1', b2', hb_eq⟩
  subst hb_eq
  have hb_ord : b0.deg ≥ b1'.deg ∧ b1'.deg ≥ b2'.deg := by
    rcases List.pairwise_cons.mp hbpw with ⟨h0, h1⟩
    exact ⟨h0 b1' (by simp), (List.pairwise_cons.mp h1).1 b2' (by simp)⟩
  have hb0_3 : 3 ≤ b0.deg := by simpa using hb0
  rcases s5_co_23_eq_rep co hco_23 with ⟨_, hco_len, hco_sum⟩
  have hc3_pos : 1 ≤ co.count 3 := List.count_pos_iff.mpr hco_3
  have hS_eq : b₁ + 1 + co.length = 3 * co.count 3 + 2 * co.count 2 + 3 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    clear * - hsum1 hsum2 hco_len hco_sum; omega
  have hD_eq : s5ItemsDF [b0, b1', b2'] = b0.dF + b1'.dF + b2'.dF := by simp [s5ItemsDF, add_assoc]
  have hBU_sum : (t - 3) + (p - 2) + (q - 2) = (b0.dF + b1'.dF + b2'.dF) + (3 * co.count 3 + 2 * co.count 2 + 3) := by
    clear * - hsum_f hS_eq hD_eq hp2 hq3 h3t; omega
  have hB0_ge2 : 2 ≤ t - 3 := by clear * - hBU_sum hpq hqt hDpos hD_eq hc3_pos; omega
  by_cases hsw : (3 ≤ b1'.deg ∧ b0.dF < b1'.dF ∧ b2'.dF ≤ b1'.dF) ∨
      (3 ≤ b2'.deg ∧ b0.dF < b2'.dF ∧ b1'.dF < b2'.dF)
  · exact s5_originB_M3Y3_sw hp2 hpq hq3 hqt h3t b0 b1' b2' c_in co hclen hb_all hb0_3 hb_ord
      hcpw hc_all hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hDpos hops_12 hBU_sum hB0_ge2 hc3_pos hsw hd
  · exact s5_originB_M3Y3_nosw hp2 hpq hq3 hqt h3t b0 b1' b2' c_in co hclen hb_all hb0_3 hb_ord
      hcpw hc_all hc_degs hco_23 hco_3 hsum1 hsum2 hsum_f hDpos hops_12 hdeg2 hco_len hS_eq hD_eq
      hBU_sum hB0_ge2 hc3_pos hsw hd

private lemma s5_originB_finish_bal {d M p q t b₁ c₁ l₁ l₃ Y_co : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl3 : 1 ≤ l₃) (hl13 : l₁ + l₃ = M + 1)
    (hMt : M ≤ t) (hl1p : l₁ ≤ p) (hl3q : l₃ ≤ q) (hc1 : 1 ≤ c₁) (hY2 : 2 ≤ Y_co)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hcopw : List.Pairwise (· ≥ ·) co) (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_co)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁ + co.length)
    (bh : S5Item) (P1 P3 : List S5Item)
    (hP1l : P1.length = l₁ - 1) (hP3l : P3.length = l₃ - 1)
    (hperm : bh ::ₘ ((P1 : Multiset S5Item) + (P3 : Multiset S5Item)) = (b_cur : Multiset S5Item))
    (hbh3 : 3 ≤ bh.deg)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0 : pl0.map Prod.fst = bh.ops)
    (hpl1 : pl1.map Prod.fst = (P1.map S5Item.ops).flatten)
    (hpl3 : pl3.map Prod.fst = (P3.map S5Item.ops).flatten)
    (hf1 : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) (hf3 : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    {s0 s1 s2 ec1 ec3 : ℕ}
    (hs0_e : s0 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hs1_e : s1 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hs2_e : s2 = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hs0 : s0 ≤ t - M) (hs1 : s1 ≤ p - l₁) (hs2 : s2 ≤ q - l₃)
    (hec_sum : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec1 + ec3 =
      ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + (c_in.tail.map (fun it : S5Item => it.deg - 2)).sum)
    (hec1_ge : ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (l₃ - 1)).sum ≤ ec1)
    (hec3_ge : ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (l₁ - 1)).sum ≤ ec3)
    (C0 C1 C2 : Multiset ℕ)
    (hC_ms : C0 + C1 + C2 = (co : Multiset ℕ))
    (hS0 : C0.sum ≤ (t - M) - s0) (hS1 : C1.sum ≤ (p - l₁) - s1) (hS2 : C2.sum ≤ (q - l₃) - s2)
    (hk2 : (P1.map (fun it : S5Item => it.deg - 2)).sum + C2.card ≤ co.length + c₁)
    (hk1 : (P3.map (fun it : S5Item => it.deg - 2)).sum + C1.card ≤ co.length + c₁)
    (he1 : ec1 ≤ ((t - M) - s0 - C0.sum) + ((p - l₁) - s1 - C1.sum))
    (he3 : ec3 ≤ ((q - l₃) - s2 - C2.sum) + ((t - M) - s0 - C0.sum))
    (hM1 : (P1.map (fun it : S5Item => it.deg - 2)).sum + ec1 ≤
      ((t - M) - s0 - (C0.sum - C0.card)) + ((p - l₁) - s1 - (C1.sum - C1.card)))
    (hM3 : (P3.map (fun it : S5Item => it.deg - 2)).sum + ec3 ≤
      ((q - l₃) - s2 - (C2.sum - C2.card)) + ((t - M) - s0 - (C0.sum - C0.card)))
    (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM3_ge : 3 ≤ M := by assumption
  have _ := hY2; have _ := hcopw; have _ := hec_sum
  rcases s5_build_b_fn_l2_1 hM3_ge hl1 hl3 hl13 bh P1 P3 hP1l hP3l pl0 pl1 pl3 hpl0 hpl1 hpl3 hf1 hf3 with
    ⟨b_fn, wOps, hbfn_ms, hbfn0, hwops, hwt, heb1_eq, heb3_eq, hface_eq⟩
  have hbfn_perm : (List.ofFn b_fn : Multiset S5Item) = (b_cur : Multiset S5Item) := hbfn_ms.trans hperm
  have hs_tot : s0 + s1 + s2 = s5ItemsDF b_cur := by
    have h0 := s5_placed_sum_tot pl0; have h1 := s5_placed_sum_tot pl1; have h3 := s5_placed_sum_tot pl3
    rw [hpl0] at h0; rw [hpl1, s5_flatten_ops_dF_eq] at h1; rw [hpl3, s5_flatten_ops_dF_eq] at h3
    change _ = bh.dF at h0
    have hdf_p : bh.dF + (P1.map S5Item.dF).sum + (P3.map S5Item.dF).sum = s5ItemsDF b_cur := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hperm
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_coe, Multiset.sum_coe] at this
      exact (add_assoc _ _ _).trans this
    clear * - h0 h1 h3 hdf_p hs0_e hs1_e hs2_e; omega
  exact s5_originB_core_finish (m0 := (t - M) - s0) (m1 := (p - l₁) - s1) (m2 := (q - l₃) - s2)
    hM3_ge hl1 hl3 hl13 b_cur c_in co hblen hclen hb_all hc_all hcpw hc0
    (fun y hy => (hco_bd y hy).1) hc1 b_fn hbfn_perm (by rw [hbfn0]; exact hbh3) wOps hwops hwt
    (by rw [hface_eq 0, ← hs0_e]; clear * - hs0 hMt; omega)
    (by rw [hface_eq 1, ← hs1_e]; clear * - hs1 hl1p; omega)
    (by rw [hface_eq 2, ← hs2_e]; clear * - hs2 hl3q; omega)
    C0 C1 C2 hC_ms hS0 hS1 hS2 hsum1 hsum2
    (by clear * - hs0 hs1 hs2 hs_tot hsum_f hMt hl1p hl3q hl13; omega)
    (by rw [heb1_eq]; exact hk2) (by rw [heb3_eq]; exact hk1)
    (by rw [heb1_eq]; exact le_trans (Nat.le_add_right _ _) hM1)
    (by rw [heb3_eq]; exact le_trans (Nat.le_add_right _ _) hM3)
    (by rw [heb1_eq]; exact le_min (le_trans hec1_ge he1) (Nat.le_sub_of_add_le' (le_trans (Nat.add_le_add_left hec1_ge _) hM1)))
    (by rw [heb3_eq]; exact le_min (le_trans hec3_ge he3) (Nat.le_sub_of_add_le' (le_trans (Nat.add_le_add_left hec3_ge _) hM3))) hd

private lemma s5_originB_surplus_bounds {M p q t b₁ c₁ Y Y_co : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (_hMt : M ≤ t)
    (_hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY2 : 2 ≤ Y) (_hYco2 : 2 ≤ Y_co) (hYco_le : Y_co ≤ Y)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_ge_Y : ∀ z ∈ c_in, Y ≤ z.deg)
    (hc_nu3 : 4 ≤ (c_in[0]'(by omega)).deg ∨ 3 ≤ (c_in[1]'(by omega)).deg)
    (hco_ne : co ≠ []) (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_co) (hYco_mem : Y_co ∈ co)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁ + co.length)
    (hDpos : 0 < s5ItemsDF b_cur)
    (hnot_m3y3 : ¬ (M = 3 ∧ Y_co = 3 ∧ c₁ = 1 ∧ (c_in.map S5Item.deg).sum = 9)) :
    let S := b₁ + c₁ + co.length
    let D_max := max 1 (Y - 1)
    2 * D_max ≤ S ∧
    (3 ≤ Y → D_max ≤ t - M) ∧
    (3 ≤ Y_co → co.sum + 2 * Y_co ≤ S + 2) ∧
    (Y_co = 2 → co.sum = 2 * co.length ∧ 2 * co.length + 2 ≤ S) := by
  have hcin_ge : M * Y ≤ (c_in.map S5Item.deg).sum := by
    have : ∀ L : List S5Item, (∀ z ∈ L, Y ≤ z.deg) → L.length * Y ≤ (L.map S5Item.deg).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz]))
        rw [Nat.succ_mul]; omega
    simpa [hclen] using this c_in hc_ge_Y
  have hco_ge_Yco : Y_co ≤ co.sum := List.le_sum_of_mem hYco_mem
  have hco_2len : 2 * co.length ≤ co.sum := by
    have : ∀ L : List ℕ, (∀ y ∈ L, 2 ≤ y) → 2 * L.length ≤ L.sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro h; simp only [List.length_cons, List.sum_cons]
        have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); omega
    exact this co (fun y hy => (hco_bd y hy).1)
  have hco_pos : 1 ≤ co.length := by cases co with | nil => exact (hco_ne rfl).elim | cons _ _ => simp
  have hcin_2M2 : 2 * M + 2 ≤ (c_in.map S5Item.deg).sum := by
    have h2 : ∀ z ∈ c_in, 2 ≤ z.deg := fun z hz => le_trans hY2 (hc_ge_Y z hz)
    cases c_in with
    | nil => simp at hclen; omega
    | cons c0 tl =>
      cases tl with
      | nil => simp at hclen; omega
      | cons c1' rest =>
        have hrest : 2 * rest.length ≤ (rest.map S5Item.deg).sum := by
          have : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg) → 2 * L.length ≤ (L.map S5Item.deg).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons u us ih =>
              intro h; simp only [List.length_cons, List.sum_cons, List.map_cons]
              have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); omega
          exact this rest (fun z hz => h2 z (by simp [hz]))
        have h0 := h2 c0 (by simp); have h1 := h2 c1' (by simp)
        have h01 : c0.deg ≥ c1'.deg := (List.pairwise_cons.mp hcpw).1 c1' (by simp)
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hclen ⊢
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc_nu3
        clear * - hclen hrest h0 h1 h01 hc_nu3; omega
  have hS_eq : b₁ + c₁ + co.length = ((c_in.map S5Item.deg).sum - (2 * M + 1)) + co.sum + c₁ := by
    clear * - hsum1 hsum2 hcin_2M2; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hY3 : 3 ≤ Y
    · have hMY2 : M * Y = 2 * M + M * (Y - 2) := by
        rw [Nat.mul_comm 2 M, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      have h3Y2 : 3 * (Y - 2) ≤ M * (Y - 2) := Nat.mul_le_mul_right (Y - 2) hM3
      have hDmax : max 1 (Y - 1) = Y - 1 := max_eq_right (by omega)
      rw [hDmax]; clear * - hS_eq hcin_ge hMY2 h3Y2 hco_2len hco_pos hc1 hM3 hY3; omega
    · have hDmax : max 1 (Y - 1) = 1 := by clear * - hY2 hY3; omega
      rw [hDmax]; clear * - hS_eq hcin_2M2 hco_2len hco_pos hc1; omega
  · intro hY3
    have hDmax : max 1 (Y - 1) = Y - 1 := max_eq_right (by omega)
    rw [hDmax]
    have h3t : (2 * M + 1) + s5ItemsDF b_cur + (b₁ + c₁ + co.length) ≤ 3 * t := by
      clear * - hsum_f hpq hqt; omega
    have hMY_diff : 3 * (Y - 3) ≤ M * (Y - 3) := Nat.mul_le_mul_right (Y - 3) hM3
    have hMY_eq : M * Y = 3 * M + M * (Y - 3) := by
      have : Y = 3 + (Y - 3) := by omega
      (conv_lhs => rw [this]); rw [Nat.mul_add, Nat.mul_comm M 3]
    clear * - h3t hS_eq hcin_ge hMY_eq hMY_diff hco_2len hco_pos hDpos hc1 hM3 hY3; omega
  · intro hYco3
    have hMY_sub : (M - 2) * (Y_co - 2) ≤ M * (Y_co - 2) - 2 * (Y_co - 2) := by
      have : M = (M - 2) + 2 := by omega
      (conv_rhs => rw [this]); rw [Nat.add_mul]; omega
    have hcin_Yco : M * Y_co ≤ (c_in.map S5Item.deg).sum :=
      le_trans (Nat.mul_le_mul_left M hYco_le) hcin_ge
    by_cases hM4 : 4 ≤ M
    · have hmul : 2 * (Y_co - 2) ≤ (M - 2) * (Y_co - 2) := Nat.mul_le_mul_right _ (by omega)
      have hMY_exp : M * Y_co = 2 * M + M * (Y_co - 2) := by
        have : Y_co = 2 + (Y_co - 2) := by omega
        (conv_lhs => rw [this]); rw [Nat.mul_add, Nat.mul_comm M 2]
      clear * - hS_eq hcin_Yco hMY_exp hMY_sub hmul hc1 hM4 hYco3; omega
    · have hM_eq3 : M = 3 := by clear * - hM3 hM4; omega
      by_cases hYco4 : 4 ≤ Y_co
      · rw [hM_eq3] at hcin_Yco hS_eq; clear * - hS_eq hcin_Yco hc1 hYco4; omega
      · have hYco_eq3 : Y_co = 3 := by clear * - hYco3 hYco4; omega
        rw [hM_eq3] at hS_eq
        rw [hM_eq3, hYco_eq3] at hcin_Yco hnot_m3y3
        by_cases hc1_2 : 2 ≤ c₁
        · clear * - hS_eq hcin_Yco hc1_2 hYco_eq3; omega
        · have hc1_eq1 : c₁ = 1 := by clear * - hc1 hc1_2; omega
          have hsum_ge10 : 10 ≤ (c_in.map S5Item.deg).sum := by
            by_contra hlt; apply hnot_m3y3; exact ⟨rfl, rfl, hc1_eq1, by clear * - hcin_Yco hlt; omega⟩
          clear * - hS_eq hsum_ge10 hc1_eq1 hYco_eq3; omega
  · intro hYco2_eq
    have hsum_eq : co.sum = 2 * co.length := by
      have hle : co.sum ≤ 2 * co.length := by
        have : ∀ L : List ℕ, (∀ y ∈ L, y ≤ 2) → L.sum ≤ 2 * L.length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons u us ih =>
            intro h; simp only [List.sum_cons, List.length_cons]
            have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); omega
        exact this co (fun y hy => hYco2_eq ▸ (hco_bd y hy).2)
      omega
    exact ⟨hsum_eq, by clear * - hS_eq hcin_2M2 hsum_eq hc1; omega⟩

private lemma s5_ec_alt_split_le :
    ∀ (L : List ℕ) (n1 n3 : ℕ) (big1 : Bool) {X : ℕ},
      n1 ≤ n3 → n1 + n3 = L.length →
      List.Pairwise (· ≥ ·) L → (∀ x ∈ L, x ≤ X) →
      ∃ P1 P3 : List ℕ,
        P1.length = n1 ∧ P3.length = n3 ∧
        (P1 : Multiset ℕ) + (P3 : Multiset ℕ) = (L : Multiset ℕ) ∧
        (big1 = false → P1.sum ≤ P3.sum) ∧
        P1.sum ≤ P3.sum + X ∧
        ((n3 ≤ n1 + 1 ∨ ∀ x ∈ L.drop (2 * n1), x = 0) → P3.sum ≤ P1.sum + X) ∧
        (big1 = true → n3 = n1 + 1 → (∀ x ∈ L.drop (2 * n1), x + 1 ≤ X) → P3.sum + 1 ≤ P1.sum + X) ∧
        (big1 = true → (n1 = n3 ∨ ∀ x ∈ L.drop (2 * n1), x = 0) → P3.sum ≤ P1.sum) ∧
        ((∃ x ∈ L.drop (2 * n1), 1 ≤ x) → n1 ≤ P1.sum) := by
  intro L
  induction hLn : L.length using Nat.strong_induction_on generalizing L with
  | h m ih =>
    intro n1 n3 big1 X hn13 hlen hpw hle
    rw [← hLn] at hlen
    cases n1 with
    | zero =>
      refine ⟨[], L, rfl, by omega, by simp, fun _ => Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, fun _ => Nat.zero_le _⟩
      · intro hor; rcases hor with h1 | h0
        · cases L with
          | nil => simp
          | cons a tl =>
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
            subst htl; simp [hle a (by simp)]
        · have : ∀ M : List ℕ, (∀ x ∈ M, x = 0) → M.sum = 0 := by
            intro M; induction M with | nil => intro _; simp | cons u us ihu =>
              intro h; simp [h u (by simp), ihu (fun z hz => h z (by simp [hz]))]
          rw [this L (by simpa using h0)]; exact Nat.zero_le _
      · intro _ h1 hlt
        cases L with
        | nil => simp at hlen; omega
        | cons a tl =>
          have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          subst htl; have := hlt a (by simp); simp; omega
      · intro _ hor
        rcases hor with h0 | h0
        · have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hL0; simp
        · have : ∀ M : List ℕ, (∀ x ∈ M, x = 0) → M.sum = 0 := by
            intro M; induction M with | nil => intro _; simp | cons u us ihu =>
              intro h; simp [h u (by simp), ihu (fun z hz => h z (by simp [hz]))]
          rw [this L (by simpa using h0)]; exact Nat.zero_le _
    | succ n1' =>
      cases L with
      | nil => simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => simp at hlen; omega
        | cons b rest =>
          have hpw_a := (List.pairwise_cons.mp hpw).1
          have hpw_b := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1
          have hpw_r := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
          have hba : b ≤ a := hpw_a b (by simp)
          have haX : a ≤ X := hle a (by simp)
          have hdrop_eq : (a :: b :: rest).drop (2 * (n1' + 1)) = rest.drop (2 * n1') := by
            have : 2 * (n1' + 1) = (2 * n1') + 2 := by omega
            rw [this]; rfl
          rcases ih rest.length (by rw [← hLn]; simp) rest rfl n1' (n3 - 1) big1 (X := b) (by omega)
            (by simp at hlen; omega) hpw_r (fun x hx => hpw_b x hx) with
            ⟨P1', P3', h1l, h3l, hms', hf_le, h1_le, h3_le, hstrict, heq_t, hlb⟩
          cases big1 with
          | false =>
            refine ⟨b :: P1', a :: P3', by simp [h1l], by simp [h3l]; omega, ?_, ?_, ?_, ?_,
              fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, ?_⟩
            · calc ((b :: P1' : List ℕ) : Multiset ℕ) + ((a :: P3' : List ℕ) : Multiset ℕ)
                  = a ::ₘ b ::ₘ ((P1' : Multiset ℕ) + (P3' : Multiset ℕ)) := by
                    simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
                _ = ((a :: b :: rest : List ℕ) : Multiset ℕ) := by rw [hms']; rfl
            · intro _; have := hf_le rfl; simp only [List.sum_cons]; omega
            · have := hf_le rfl; simp only [List.sum_cons]; omega
            · intro hor; rw [hdrop_eq] at hor
              have h3' := h3_le (by rcases hor with h | h; exact Or.inl (by omega); exact Or.inr h)
              simp only [List.sum_cons]; omega
            · intro ⟨x, hx, hx1⟩; rw [hdrop_eq] at hx
              have hb1 : 1 ≤ b := le_trans hx1 (hpw_b x (List.mem_of_mem_drop hx))
              have hlb' := hlb ⟨x, hx, hx1⟩; simp only [List.sum_cons]; omega
          | true =>
            refine ⟨a :: P1', b :: P3', by simp [h1l], by simp [h3l]; omega, ?_,
              fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_, ?_⟩
            · calc ((a :: P1' : List ℕ) : Multiset ℕ) + ((b :: P3' : List ℕ) : Multiset ℕ)
                  = a ::ₘ b ::ₘ ((P1' : Multiset ℕ) + (P3' : Multiset ℕ)) := by
                    simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
                _ = ((a :: b :: rest : List ℕ) : Multiset ℕ) := by rw [hms']; rfl
            · simp only [List.sum_cons]; omega
            · intro hor; rw [hdrop_eq] at hor
              have h3' := h3_le (by rcases hor with h | h; exact Or.inl (by omega); exact Or.inr h)
              simp only [List.sum_cons]; omega
            · intro _ h1 hlt; rw [hdrop_eq] at hlt
              by_cases hba_lt : b + 1 ≤ X
              · have h3' := h3_le (Or.inl (by omega))
                simp only [List.sum_cons]; omega
              · have hb_eq_X : b = X := by omega
                have h3' := hstrict rfl (by omega) (fun x hx => by rw [hb_eq_X]; exact hlt x hx)
                simp only [List.sum_cons]; omega
            · intro _ hor; rw [hdrop_eq] at hor
              have h3' := heq_t rfl (by rcases hor with h | h; exact Or.inl (by omega); exact Or.inr h)
              simp only [List.sum_cons]; omega
            · intro ⟨x, hx, hx1⟩; rw [hdrop_eq] at hx
              have ha1 : 1 ≤ a := le_trans hx1 (hpw_a x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx)))
              have hlb' := hlb ⟨x, hx, hx1⟩; simp only [List.sum_cons]; omega

private lemma s5_originB_cin_drop_lt {M l₁ l₃ : ℕ}
    (hM3 : 3 ≤ M) (_hl1_ge2 : 2 ≤ l₁) (hl13 : l₁ + l₃ = M + 1) (hl3p : l₃ = l₁ + 1)
    (c_in : List S5Item) (hclen : c_in.length = M)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hnot_all : ¬ ∀ z ∈ c_in, z.deg = (c_in[0]'(by clear * - hM3 hclen; omega)).deg) :
    ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)),
      x + 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1 := by
  have hdrop_len : ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1))).length = 1 := by
    rw [List.length_drop, List.length_map, List.length_tail, hclen]; clear * - hl13 hl3p hM3; omega
  have hlast_lt : (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg <
      (c_in[0]'(by clear * - hM3 hclen; omega)).deg := by
    by_contra hge; apply hnot_all; intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
    have hi0 : (c_in[i]'hi).deg ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg := by
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hcpw 0 i (by clear * - hM3 hclen; omega) hi hip
    have hiM : (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg ≤ (c_in[i]'hi).deg := by
      by_cases he : i = M - 1
      · subst he; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hcpw i (M - 1) hi (by clear * - hM3 hclen; omega) (by clear * - hi hclen he; omega)
    clear * - hge hi0 hiM; omega
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  have hj0 : j = 0 := by clear * - hj hdrop_len; omega
  subst hj0
  rw [List.getElem_drop, List.getElem_map, List.getElem_tail]
  have hidx : 2 * (l₁ - 1) + 0 + 1 = M - 1 := by clear * - hl13 hl3p hM3; omega
  simp only [hidx]; clear * - hlast_lt hc0; omega

private lemma s5_originB_hub0_split_bounds_nat {M l₁ l₃ c₁ m1 bonus co_len eb0 eb1 eb3 ec0 ec1 ec3 : ℕ}
    {b_drop0 c_drop0 all_c_eq : Prop}
    (hl1_ge2 : 2 ≤ l₁) (hl13 : l₁ + l₃ = M + 1) (hl1_le_l3 : l₁ ≤ l₃) (hbon1 : 1 ≤ bonus)
    (heb1_bal : eb1 ≤ eb3 + (eb0 + 1))
    (heb3_bal : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨ b_drop0) → eb3 ≤ eb1 + (eb0 + 1))
    (hP1_eb_lb : l₁ + 2 ≤ l₃ → ¬ b_drop0 → l₁ - 1 ≤ eb1)
    (heb_sum_tot : eb0 + eb1 + eb3 = co_len + c₁)
    (hecp_fle : ¬ (eb1 ≤ eb3) → ec1 ≤ ec3)
    (hecp_1le : ec1 ≤ ec3 + (ec0 + 1))
    (hecp_3le : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨ c_drop0) → ec3 ≤ ec1 + (ec0 + 1))
    (hecp_str : eb1 ≤ eb3 → l₃ = l₁ + 1 → ¬ all_c_eq → ec3 + 1 ≤ ec1 + (ec0 + 1))
    (hecp_eq : eb1 ≤ eb3 → (l₁ - 1 = l₃ - 1 ∨ c_drop0) → ec3 ≤ ec1)
    (hecp_lb : ¬ c_drop0 → l₁ - 1 ≤ ec1)
    (hm1_lt_l1 : l₁ < (M + 1) / 2 → m1 ≤ l₁ - 1)
    (hconst : l₃ = l₁ + 1 → all_c_eq → eb3 = eb0 + eb1 + 1 → bonus = 2 ∨ c_drop0) :
    (ec1 ≤ ec0 + ec3 + 1) ∧
    (ec3 ≤ ec0 + ec1 + 1 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c₁) ∧
    (eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + 1) ∧
    (eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + bonus ∨
      eb3 + ec3 + m1 ≤ (co_len + c₁) + (ec0 + ec1 + ec3)) ∧
    (eb1 ≤ eb0 + eb3 + 1) ∧
    (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co_len + c₁) ∧
    ((((eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co_len + c₁) ∧ eb1 ≤ eb0 + eb3) ∨
      (eb1 ≤ eb0 + eb3 + 1 ∧ (eb3 ≤ eb0 + eb1 ∨ eb3 + m1 / 2 ≤ co_len + c₁))) ∧
      (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + ec3 + m1 ≤ (co_len + c₁) + (ec0 + ec1 + ec3))) := by
  have heb3_ok : eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co_len + c₁ := by
    by_cases hor : l₃ - 1 ≤ (l₁ - 1) + 1 ∨ b_drop0
    · left; have := heb3_bal hor; clear * - this; omega
    · right
      have hlb := hP1_eb_lb (by clear * - hor hl1_ge2 hl1_le_l3; omega) (fun hb => hor (Or.inr hb))
      have hm1l := hm1_lt_l1 (by clear * - hor hl13 hl1_le_l3 hl1_ge2; omega)
      clear * - hlb hm1l heb_sum_tot; omega
  have hec3_ok : ec3 ≤ ec0 + ec1 + 1 ∨ ec3 + m1 ≤ ec0 + ec1 + ec3 + c₁ := by
    by_cases hor : l₃ - 1 ≤ (l₁ - 1) + 1 ∨ c_drop0
    · left; have := hecp_3le hor; clear * - this; omega
    · right
      have hlb := hecp_lb (fun hc => hor (Or.inr hc))
      have hm1l := hm1_lt_l1 (by clear * - hor hl13 hl1_le_l3 hl1_ge2; omega)
      clear * - hlb hm1l; omega
  have hM1_ok : eb1 + ec1 ≤ eb0 + ec0 + eb3 + ec3 + 1 := by
    by_cases h13 : eb1 ≤ eb3
    · clear * - h13 hecp_1le; omega
    · have hfl := hecp_fle h13; clear * - heb1_bal hfl; omega
  have hM3_ok : eb3 + ec3 ≤ eb0 + ec0 + eb1 + ec1 + bonus ∨
      eb3 + ec3 + m1 ≤ (co_len + c₁) + (ec0 + ec1 + ec3) := by
    by_cases h13 : eb1 ≤ eb3
    · by_cases hmid : l₁ = (M + 1) / 2
      · left
        have h3b := heb3_bal (Or.inl (by clear * - hmid hl13 hl1_le_l3 hl1_ge2; omega))
        by_cases heq13 : l₁ = l₃
        · have hce := hecp_eq h13 (Or.inl (by clear * - heq13; omega)); clear * - h3b hce hbon1; omega
        · have hl3p : l₃ = l₁ + 1 := by clear * - hmid hl13 hl1_le_l3 heq13; omega
          by_cases hall : all_c_eq
          · by_cases heb3_lt : eb3 ≤ eb0 + eb1
            · have h3c := hecp_3le (Or.inl (by clear * - hl3p hl1_ge2; omega))
              clear * - heb3_lt h3c hbon1; omega
            · have heb3_eq : eb3 = eb0 + eb1 + 1 := by clear * - h3b heb3_lt; omega
              rcases hconst hl3p hall heb3_eq with hbon2 | hd0
              · have h3c := hecp_3le (Or.inl (by clear * - hl3p hl1_ge2; omega))
                clear * - h3b h3c hbon2; omega
              · have hce := hecp_eq h13 (Or.inr hd0); clear * - h3b hce hbon1; omega
          · have hcs := hecp_str h13 hl3p hall; clear * - h3b hcs hbon1; omega
      · have hm1l := hm1_lt_l1 (by clear * - hmid hl13 hl1_le_l3 hl1_ge2; omega)
        by_cases hbd0 : b_drop0
        · by_cases hcd0 : c_drop0
          · left
            have h3b := heb3_bal (Or.inr hbd0); have hce := hecp_eq h13 (Or.inr hcd0)
            clear * - h3b hce hbon1; omega
          · right; have hlb := hecp_lb hcd0; clear * - hlb hm1l heb_sum_tot; omega
        · right
          have hlb := hP1_eb_lb (by clear * - hmid hl13 hl1_le_l3 hl1_ge2; omega) hbd0
          clear * - hlb hm1l heb_sum_tot; omega
    · by_cases hor : l₃ - 1 ≤ (l₁ - 1) + 1 ∨ c_drop0
      · left; have h3c := hecp_3le hor; clear * - h13 h3c hbon1; omega
      · right
        have hlb := hecp_lb (fun hc => hor (Or.inr hc))
        have hm1l := hm1_lt_l1 (by clear * - hor hl13 hl1_le_l3 hl1_ge2; omega)
        clear * - hlb hm1l heb_sum_tot; omega
  have heb_disj : ((eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co_len + c₁) ∧ eb1 ≤ eb0 + eb3) ∨
      (eb1 ≤ eb0 + eb3 + 1 ∧ (eb3 ≤ eb0 + eb1 ∨ eb3 + m1 / 2 ≤ co_len + c₁)) := by
    by_cases h13 : eb1 ≤ eb3
    · exact Or.inl ⟨heb3_ok, by clear * - h13; omega⟩
    · exact Or.inr ⟨by clear * - heb1_bal; omega, Or.inl (by clear * - h13; omega)⟩
  have heb3_or_M3 : eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + ec3 + m1 ≤ (co_len + c₁) + (ec0 + ec1 + ec3) := by
    by_cases hor : l₃ - 1 ≤ (l₁ - 1) + 1 ∨ b_drop0
    · left; have := heb3_bal hor; clear * - this; omega
    · right
      have hlb := hP1_eb_lb (by clear * - hor hl1_ge2 hl1_le_l3; omega) (fun hb => hor (Or.inr hb))
      have hm1l := hm1_lt_l1 (by clear * - hor hl13 hl1_le_l3 hl1_ge2; omega)
      clear * - hlb hm1l heb_sum_tot; omega
  exact ⟨by clear * - hecp_1le; omega, hec3_ok, hM1_ok, hM3_ok, by clear * - heb1_bal; omega, heb3_ok, heb_disj, heb3_or_M3⟩

private lemma s5_originB_hub0_split_bounds {M l₁ l₃ c₁ m1 bonus : ℕ}
    (hM3 : 3 ≤ M) (hl1_ge2 : 2 ≤ l₁) (hl13 : l₁ + l₃ = M + 1) (hl1_le_l3 : l₁ ≤ l₃)
    (hc1 : 1 ≤ c₁) (hbon1 : 1 ≤ bonus)
    (b0 : S5Item) (hb0 : 3 ≤ b0.deg) (tail_s P1 P3 : List S5Item) (c_in : List S5Item)
    (co : List ℕ) (ec_p1 ec_p3 : List ℕ)
    (hclen : c_in.length = M) (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hP1l : P1.length = l₁ - 1) (htl_deg_pw : List.Pairwise (fun a b : S5Item => (a.deg - 2) ≥ (b.deg - 2)) tail_s)
    (heb1_bal : (P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum + ((b0.deg - 3) + 1))
    (heb3_bal : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨ ∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.deg - 2 = 0) →
      (P3.map (fun it : S5Item => it.deg - 2)).sum ≤ (P1.map (fun it : S5Item => it.deg - 2)).sum + ((b0.deg - 3) + 1))
    (hP1_tk : l₁ + 2 ≤ l₃ → ∀ a ∈ P1, a ∈ tail_s.take (2 * (l₁ - 1)))
    (heb_sum_tot : (b0.deg - 3) + (P1.map (fun it : S5Item => it.deg - 2)).sum +
      (P3.map (fun it : S5Item => it.deg - 2)).sum = co.length + c₁)
    (hecp_fle : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = false →
      ec_p1.sum ≤ ec_p3.sum)
    (hecp_1le : ec_p1.sum ≤ ec_p3.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_3le : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨
        ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0) →
      ec_p3.sum ≤ ec_p1.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_str : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = true →
      l₃ - 1 = (l₁ - 1) + 1 →
      (∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)),
        x + 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1) →
      ec_p3.sum + 1 ≤ ec_p1.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_eq : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = true →
      (l₁ - 1 = l₃ - 1 ∨ ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0) →
      ec_p3.sum ≤ ec_p1.sum)
    (hecp_lb : (∃ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), 1 ≤ x) →
      l₁ - 1 ≤ ec_p1.sum)
    (hm1_lt_l1 : l₁ < (M + 1) / 2 → m1 ≤ l₁ - 1)
    (hconst : l₃ = l₁ + 1 →
      (∀ z ∈ c_in, z.deg = (c_in[0]'(by clear * - hM3 hclen; omega)).deg) →
      (P3.map (fun it : S5Item => it.deg - 2)).sum = (b0.deg - 3) + (P1.map (fun it : S5Item => it.deg - 2)).sum + 1 →
      bonus = 2 ∨ ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0) :
    let eb0 := b0.deg - 3
    let eb1 := (P1.map (fun it : S5Item => it.deg - 2)).sum
    let eb3 := (P3.map (fun it : S5Item => it.deg - 2)).sum
    let ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3
    (ec_p1.sum ≤ ec0 + ec_p3.sum + 1) ∧
    (ec_p3.sum ≤ ec0 + ec_p1.sum + 1 ∨ ec_p3.sum + m1 ≤ ec0 + ec_p1.sum + ec_p3.sum + c₁) ∧
    (eb1 + ec_p1.sum ≤ eb0 + ec0 + eb3 + ec_p3.sum + 1) ∧
    (eb3 + ec_p3.sum ≤ eb0 + ec0 + eb1 + ec_p1.sum + bonus ∨
      eb3 + ec_p3.sum + m1 ≤ (co.length + c₁) + (ec0 + ec_p1.sum + ec_p3.sum)) ∧
    (eb1 ≤ eb0 + eb3 + 1) ∧
    (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c₁) ∧
    ((((eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + m1 / 2 ≤ co.length + c₁) ∧ eb1 ≤ eb0 + eb3) ∨
      (eb1 ≤ eb0 + eb3 + 1 ∧ (eb3 ≤ eb0 + eb1 ∨ eb3 + m1 / 2 ≤ co.length + c₁))) ∧
      (eb3 ≤ eb0 + eb1 + 1 ∨ eb3 + ec_p3.sum + m1 ≤ (co.length + c₁) + (ec0 + ec_p1.sum + ec_p3.sum))) := by
  have _ := hb0; have _ := hc1
  have hP1_eb_lb : l₁ + 2 ≤ l₃ → ¬ (∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.deg - 2 = 0) →
      l₁ - 1 ≤ (P1.map (fun it : S5Item => it.deg - 2)).sum := by
    intro hlt2 hnb
    have hex : ∃ a ∈ tail_s.drop (2 * (l₁ - 1)), 3 ≤ a.deg := by
      by_contra hnone; apply hnb; intro a ha; by_contra hne0
      exact hnone ⟨a, ha, by clear * - hne0; omega⟩
    rcases hex with ⟨a, ha_d, ha3⟩
    have hall1 : ∀ u ∈ P1, 1 ≤ u.deg - 2 := by
      intro u hu
      have hut : u ∈ tail_s.take (2 * (l₁ - 1)) := hP1_tk hlt2 u hu
      have hpw_sp := List.pairwise_append.mp (by rw [List.take_append_drop]; exact htl_deg_pw :
        List.Pairwise (fun x y => (x.deg - 2) ≥ (y.deg - 2))
          (tail_s.take (2 * (l₁ - 1)) ++ tail_s.drop (2 * (l₁ - 1))))
      have := hpw_sp.2.2 u hut a ha_d; clear * - this ha3; omega
    have hlen_le : ∀ L : List S5Item, (∀ u ∈ L, 1 ≤ u.deg - 2) → L.length ≤ (L.map (fun it : S5Item => it.deg - 2)).sum := by
      intro L; induction L with | nil => intro _; simp | cons u us ih =>
        intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
    rw [← hP1l]; exact hlen_le P1 hall1
  dsimp only
  exact s5_originB_hub0_split_bounds_nat
    (eb0 := b0.deg - 3)
    (eb1 := (P1.map (fun it : S5Item => it.deg - 2)).sum)
    (eb3 := (P3.map (fun it : S5Item => it.deg - 2)).sum)
    (ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3)
    (ec1 := ec_p1.sum) (ec3 := ec_p3.sum) (co_len := co.length)
    (b_drop0 := ∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.deg - 2 = 0)
    (c_drop0 := ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0)
    (all_c_eq := ∀ z ∈ c_in, z.deg = (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    hl1_ge2 hl13 hl1_le_l3 hbon1 heb1_bal heb3_bal hP1_eb_lb heb_sum_tot
    (fun h13 => hecp_fle (decide_eq_false h13)) hecp_1le hecp_3le
    (fun h13 hl3p hna => hecp_str (decide_eq_true h13) (by clear * - hl3p hl1_ge2; omega)
      (s5_originB_cin_drop_lt hM3 hl1_ge2 hl13 hl3p c_in hclen hcpw hc0 hna))
    (fun h13 hor => hecp_eq (decide_eq_true h13) hor)
    (fun hnc => hecp_lb (by by_contra hnone; apply hnc; intro x hx; by_contra hne0; exact hnone ⟨x, hx, by clear * - hne0; omega⟩))
    hm1_lt_l1 hconst

private lemma s5_originB_hub0_allC0 {M l₁ l₃ c₁ Y Y_co D_max m0 m1 m2 eb0 eb1 eb3 : ℕ}
    (hM3 : 3 ≤ M) (hl1_ge2 : 2 ≤ l₁) (hl1_le_l3 : l₁ ≤ l₃) (hc1 : 1 ≤ c₁)
    (hY2 : 2 ≤ Y) (hYco2 : 2 ≤ Y_co) (hYco_le : Y_co ≤ Y) (hDmax_eq : D_max = max 1 (Y - 1))
    (c_in : List S5Item) (co : List ℕ) (ec_p1 ec_p3 : List ℕ)
    (hclen : c_in.length = M) (hc_ge_Y : ∀ z ∈ c_in, Y ≤ z.deg)
    (hcopw : List.Pairwise (· ≥ ·) co) (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_co)
    (hecp1_l : ec_p1.length = l₁ - 1) (hecp3_l : ec_p3.length = l₃ - 1)
    (hecp_ms : (ec_p1 : Multiset ℕ) + (ec_p3 : Multiset ℕ) = (c_in.tail.map (fun it : S5Item => it.deg - 2) : Multiset ℕ))
    (heb_sum : eb0 + eb1 + eb3 = co.length + c₁)
    (hec_sum : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum + co.sum + c₁ =
      m0 + m1 + m2)
    (hm1_sm : m1 ≤ D_max - 1) (hm2_sm : m2 ≤ D_max - 1) :
    ∃ C0 C1 C2 : Multiset ℕ,
      C0 + C1 + C2 = (co : Multiset ℕ) ∧
      C0.sum ≤ m0 ∧ C1.sum ≤ m1 ∧ C2.sum ≤ m2 ∧
      eb1 + C2.card ≤ co.length + c₁ ∧ eb3 + C1.card ≤ co.length + c₁ ∧
      ec_p1.sum ≤ (m0 - C0.sum) + (m1 - C1.sum) ∧
      ec_p3.sum ≤ (m2 - C2.sum) + (m0 - C0.sum) ∧
      eb1 + ec_p1.sum ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) ∧
      eb3 + ec_p3.sum ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) := by
  have hc0_Y : Y ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg :=
    hc_ge_Y _ (List.getElem_mem (by clear * - hM3 hclen; omega))
  have hall_ge : ∀ x ∈ (ec_p1 : Multiset ℕ) + (ec_p3 : Multiset ℕ), Y - 2 ≤ x := by
    intro x hx; rw [hecp_ms, Multiset.mem_coe] at hx
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    have := hc_ge_Y it (List.mem_of_mem_tail hit); omega
  have hlen_mul : ∀ L : List ℕ, (∀ x ∈ L, Y - 2 ≤ x) → L.length * (Y - 2) ≤ L.sum := by
    intro L; induction L with | nil => intro _; simp | cons u us ih =>
      intro h; simp only [List.length_cons, List.sum_cons]
      have := h u (by simp); have := ih (fun z hz => h z (by simp [hz])); rw [Nat.succ_mul]; omega
  have hec1_lb : Y - 2 ≤ ec_p1.sum := by
    have h1 := hlen_mul ec_p1 (fun x hx => hall_ge x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
    rw [hecp1_l] at h1
    have h1l : 1 * (Y - 2) ≤ (l₁ - 1) * (Y - 2) := Nat.mul_le_mul_right _ (by clear * - hl1_ge2; omega)
    clear * - h1 h1l; omega
  have hec3_lb : Y - 2 ≤ ec_p3.sum := by
    have h3 := hlen_mul ec_p3 (fun x hx => hall_ge x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
    rw [hecp3_l] at h3
    have h3l : 1 * (Y - 2) ≤ (l₃ - 1) * (Y - 2) := Nat.mul_le_mul_right _ (by clear * - hl1_ge2 hl1_le_l3; omega)
    clear * - h3 h3l; omega
  have hco_le_m0 : co.sum ≤ m0 := by
    by_cases hY3 : 3 ≤ Y
    · have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
      clear * - hec_sum hc0_Y hec1_lb hec3_lb hc1 hm1_sm hm2_sm hD hY3; omega
    · have hD : D_max = 1 := by clear * - hDmax_eq hY2 hY3; omega
      clear * - hec_sum hm1_sm hm2_sm hD; omega
  have hD_le_ec : D_max - 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + c₁ ∧
      D_max - 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum ∧
      D_max - 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p3.sum := by
    by_cases hY3 : 3 ≤ Y
    · have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
      exact ⟨by clear * - hD hc0_Y hc1 hY3; omega,
        by clear * - hD hc0_Y hec1_lb hY3; omega,
        by clear * - hD hc0_Y hec3_lb hY3; omega⟩
    · have hD : D_max = 1 := by clear * - hDmax_eq hY2 hY3; omega
      exact ⟨by omega, by omega, by omega⟩
  have hco_2l : co.length ≤ co.sum := by
    have : ∀ L : List ℕ, (∀ y ∈ L, 2 ≤ y) → L.length ≤ L.sum := by
      intro L; induction L with | nil => intro _; simp | cons u us ih =>
        intro h; simp only [List.length_cons, List.sum_cons]
        have := h u (by simp); have := ih (fun z hz => h z (by simp [hz])); omega
    exact this co (fun y hy => (hco_bd y hy).1)
  exact s5_pack_co_balanced (Y := Y_co) (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
    (eb0 := eb0) (eb1 := eb1) (eb3 := eb3)
    (ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) (ec1 := ec_p1.sum) (ec3 := ec_p3.sum)
    hcopw hco_bd hYco2 hc1 heb_sum hec_sum
    (Or.inl ⟨hco_le_m0,
      by clear * - hec_sum hco_le_m0 hm2_sm hD_le_ec; omega,
      by clear * - hec_sum hco_le_m0 hm1_sm hD_le_ec; omega,
      by clear * - hec_sum heb_sum hco_le_m0 hco_2l hm2_sm hD_le_ec; omega,
      by clear * - hec_sum heb_sum hco_le_m0 hco_2l hm1_sm hD_le_ec; omega⟩)

private lemma s5_originB_hub0_dom_gt {d M p q t b₁ c₁ Y Y_co l₁ l₃ D_max : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hc1 : 1 ≤ c₁) (hY2 : 2 ≤ Y) (hYco2 : 2 ≤ Y_co) (hYco_le : Y_co ≤ Y)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_ge_Y : ∀ z ∈ c_in, Y ≤ z.deg)
    (hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg)
    (hcopw : List.Pairwise (· ≥ ·) co) (hco_ne : co ≠ [])
    (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_co)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁ + co.length)
    (hDpos : 0 < s5ItemsDF b_cur)
    (hops_bd : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ max 1 (Y - 1))
    (hDmax_eq : D_max = max 1 (Y - 1)) (hDmax1 : 1 ≤ D_max) (hDmax_Yco : Y_co - 1 ≤ D_max)
    (h2Dmax_S : 2 * D_max ≤ b₁ + c₁ + co.length)
    (hsurp21 : 3 ≤ Y → max 1 (Y - 1) ≤ t - M)
    (hsurp222 : Y_co = 2 → co.sum = 2 * co.length ∧ 2 * co.length + 2 ≤ b₁ + c₁ + co.length)
    (hpack3 : ∀ m0 m1 m2 : ℕ, m0 + m1 + m2 = b₁ + c₁ + co.length →
      (3 ≤ Y_co ∧ co.sum + 2 * Y_co ≤ m0 + m1 + m2 + 2) ∨
      (Y_co = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2))
    (hl1_bounds : 2 ≤ l₁ ∧ l₁ ≤ p ∧ l₁ ≤ (M + 1) / 2 ∧ 2 * l₁ ≤ t + p - q + 2 ∧
      l₁ ≤ l₃ ∧ 2 ≤ l₃ ∧ l₃ ≤ q ∧ l₁ + l₃ = M + 1)
    (hB0U_sum : (t - M) + (p - l₁) + (q - l₃) = s5ItemsDF b_cur + (b₁ + c₁ + co.length))
    (hU2_le : q - l₃ ≤ (t - M) + (p - l₁) + 1)
    (hU1_le_lt : l₁ < (M + 1) / 2 → p - l₁ ≤ l₁ - 1)
    (hU1_le : t > M → p - l₁ ≤ (t - M) + (q - l₃))
    (b0 : S5Item) (hb0 : 3 ≤ b0.deg) (hb0_mem : b0 ∈ b_cur)
    (tail_s P1 P3 : List S5Item)
    (hb_cons_ms : b0 ::ₘ (tail_s : Multiset S5Item) = (b_cur : Multiset S5Item))
    (htl_deg_pw : List.Pairwise (fun a b : S5Item => (a.deg - 2) ≥ (b.deg - 2)) tail_s)
    (hP1l : P1.length = l₁ - 1) (hP3l : P3.length = l₃ - 1)
    (hP_ms : (P1 : Multiset S5Item) + (P3 : Multiset S5Item) = (tail_s : Multiset S5Item))
    (heb1_bal : (P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum + ((b0.deg - 3) + 1))
    (heb3_bal : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨ ∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.deg - 2 = 0) →
      (P3.map (fun it : S5Item => it.deg - 2)).sum ≤ (P1.map (fun it : S5Item => it.deg - 2)).sum + ((b0.deg - 3) + 1))
    (hO1_strict : (P1.map S5Item.dF).sum + 1 ≤ (P3.map S5Item.dF).sum + b0.dF)
    (hO3_bal : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨ ∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.dF = 0) →
      (P3.map S5Item.dF).sum ≤ (P1.map S5Item.dF).sum + b0.dF)
    (hP1_tk : ∀ a ∈ P1, a ∈ tail_s.take (2 * (l₁ - 1)))
    (ec_p1 ec_p3 : List ℕ) (hecp1_l : ec_p1.length = l₁ - 1) (hecp3_l : ec_p3.length = l₃ - 1)
    (hecp_ms : (ec_p1 : Multiset ℕ) + (ec_p3 : Multiset ℕ) = (c_in.tail.map (fun it : S5Item => it.deg - 2) : Multiset ℕ))
    (hecp_fle : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = false →
      ec_p1.sum ≤ ec_p3.sum)
    (hecp_1le : ec_p1.sum ≤ ec_p3.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_3le : (l₃ - 1 ≤ (l₁ - 1) + 1 ∨
        ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0) →
      ec_p3.sum ≤ ec_p1.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_str : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = true →
      l₃ - 1 = (l₁ - 1) + 1 →
      (∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)),
        x + 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1) →
      ec_p3.sum + 1 ≤ ec_p1.sum + (((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1))
    (hecp_eq : decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum) = true →
      (l₁ - 1 = l₃ - 1 ∨ ∀ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), x = 0) →
      ec_p3.sum ≤ ec_p1.sum)
    (hecp_lb : (∃ x ∈ (c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (2 * (l₁ - 1)), 1 ≤ x) →
      l₁ - 1 ≤ ec_p1.sum)
    (hec_drop : ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (l₃ - 1)).sum ≤ ec_p1.sum ∧
      ((c_in.tail.map (fun it : S5Item => it.deg - 2)).drop (l₁ - 1)).sum ≤ ec_p3.sum)
    (hec_tot_eq : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum =
      ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + (c_in.tail.map (fun it : S5Item => it.deg - 2)).sum)
    (hec_sum_S : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum + co.sum + c₁ =
      b₁ + c₁ + co.length)
    (heb_sum_tot : (b0.deg - 3) + (P1.map (fun it : S5Item => it.deg - 2)).sum +
      (P3.map (fun it : S5Item => it.deg - 2)).sum = co.length + c₁)
    (hO_sum_D : b0.dF + (P1.map S5Item.dF).sum + (P3.map S5Item.dF).sum = s5ItemsDF b_cur)
    (hS_MY_lb : 3 ≤ Y → M * (Y - 2) + 2 ≤ b₁ + c₁ + co.length)
    (hO3_and_r1 :
      (P3.map S5Item.dF).sum + (D_max - 1) ≤ (q - l₃) + (t - M) ∧
      2 * (p - l₁) ≤ (b₁ + c₁ + co.length) + 2 * (b0.dF + (P1.map S5Item.dF).sum) + (if t = M then 1 else 0) ∧
      (3 ≤ Y → l₁ < (M + 1) / 2 → (P3.map S5Item.dF).sum + (2 * D_max - 1) ≤ (q - l₃) + (t - M)))
    (hB0_zero : t ≠ M) (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgt : t > M := by clear * - hMt hB0_zero; omega
  have hO3_r1_gt : 2 * (p - l₁) ≤ (b₁ + c₁ + co.length) + 2 * (b0.dF + (P1.map S5Item.dF).sum) := by
    have h := hO3_and_r1.2.1; rw [if_neg hB0_zero, add_zero] at h; exact h
  have hB0_Dmax : D_max ≤ t - M := by
    by_cases hY3 : 3 ≤ Y
    · exact hDmax_eq ▸ hsurp21 hY3
    · have hD1 : D_max = 1 := by clear * - hDmax_eq hY2 hY3; omega
      clear * - hgt hD1; omega
  have hops_P1 : ∀ op ∈ (P1.map S5Item.ops).flatten, s5OpDF op ≤ D_max := by
    intro op hop; rcases List.mem_flatten.mp hop with ⟨l, hl, hopl⟩
    rcases List.mem_map.mp hl with ⟨it, hit, rfl⟩
    have hit_b : it ∈ b_cur := by
      rw [← Multiset.mem_coe, ← hb_cons_ms, ← hP_ms]
      exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hit)))
    exact hDmax_eq ▸ (hops_bd it hit_b op hopl).2
  have hops_P3 : ∀ op ∈ (P3.map S5Item.ops).flatten, s5OpDF op ≤ D_max := by
    intro op hop; rcases List.mem_flatten.mp hop with ⟨l, hl, hopl⟩
    rcases List.mem_map.mp hl with ⟨it, hit, rfl⟩
    have hit_b : it ∈ b_cur := by
      rw [← Multiset.mem_coe, ← hb_cons_ms, ← hP_ms]
      exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hit)))
    exact hDmax_eq ▸ (hops_bd it hit_b op hopl).2
  have hops0_pos : ∀ op ∈ b0.ops, 1 ≤ s5OpDF op := fun op hop => (hops_bd b0 hb0_mem op hop).1
  have hops0_bd : ∀ op ∈ b0.ops, s5OpDF op ≤ D_max := fun op hop => hDmax_eq ▸ (hops_bd b0 hb0_mem op hop).2
  rcases s5_place_ops_2 (P1.map S5Item.ops).flatten (f_pref := 1) (f_alt := 0) (by decide)
    hDmax1 hops_P1 (cap_pref := p - l₁) (cap_alt := t - M)
    (by rw [s5_list_map_s5OpDF, s5_flatten_ops_dF_eq]; clear * - hO1_strict hO_sum_D hB0U_sum hU2_le h2Dmax_S hDmax1; omega) with
    ⟨pl1, hpl1_m, hpl1_f, hs1_1, hs0_1, hsp1⟩
  obtain ⟨s1_1, hs1_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_1, hs0_1e⟩ : ∃ x, x = (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs2_1 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl1 2 (fun z hz => by rcases hpl1_f z hz with h | h <;> simp [h])
  have htot1 : s1_1 + s0_1 = (P1.map S5Item.dF).sum := by
    have h := s5_placed_sum_tot pl1; rw [hpl1_m, hs2_1, s5_flatten_ops_dF_eq] at h
    rw [hs1_1e, hs0_1e]; clear * - h; omega
  have hfit3 : (((P3.map S5Item.ops).flatten).map s5OpDF).sum + (D_max - 1) ≤ (q - l₃) + ((t - M) - s0_1) := by
    rw [s5_list_map_s5OpDF, s5_flatten_ops_dF_eq]
    rcases hsp1 with h0 | hsp
    · rw [← hs0_1e] at h0; rw [h0, Nat.sub_zero]; exact hO3_and_r1.1
    · rw [← hs1_1e] at hsp; clear * - hB0U_sum hO_sum_D hsp htot1 hs1_1 hs1_1e hs0_1 hs0_1e h2Dmax_S hDmax1; omega
  rcases s5_place_ops_2 (P3.map S5Item.ops).flatten (f_pref := 2) (f_alt := 0) (by decide)
    hDmax1 hops_P3 (cap_pref := q - l₃) (cap_alt := (t - M) - s0_1) hfit3 with
    ⟨pl3, hpl3_m, hpl3_f, hs2_3, hs0_3, hsp3⟩
  obtain ⟨s2_3, hs2_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  obtain ⟨s0_3, hs0_3e⟩ : ∃ x, x = (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
  have hs1_3 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    s5_placed_zero_of_ne pl3 1 (fun z hz => by rcases hpl3_f z hz with h | h <;> simp [h])
  have htot3 : s2_3 + s0_3 = (P3.map S5Item.dF).sum := by
    have h := s5_placed_sum_tot pl3; rw [hpl3_m, hs1_3, s5_flatten_ops_dF_eq] at h
    rw [hs2_3e, hs0_3e]; clear * - h; omega
  obtain ⟨r0, hr0⟩ : ∃ x, x = (t - M) - s0_1 - s0_3 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, x = (p - l₁) - s1_1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = (q - l₃) - s2_3 := ⟨_, rfl⟩
  have hr_sum : r0 + r1 + r2 = b0.dF + (b₁ + c₁ + co.length) := by
    clear * - hr0 hr1 hr2 htot1 htot3 hs0_1 hs0_1e hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e hB0U_sum hO_sum_D; omega
  have hf1' : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1 := fun z hz => (hpl1_f z hz).symm
  have hf3' : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2 := fun z hz => (hpl3_f z hz).symm
  by_cases hboth_sm : r1 ≤ D_max - 1 ∧ r2 ≤ D_max - 1
  · let pl0 : List (S5Op × Fin 3) := b0.ops.map (fun op => (op, (0 : Fin 3)))
    have hpl0_s0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = b0.dF := by
      simpa [pl0, S5Item.dF] using s5_const_face_sum b0.ops 0 0
    have hpl0_s1 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hpl0_s2 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hb0_le_r0 : b0.dF ≤ r0 := by clear * - hr_sum hboth_sm h2Dmax_S hDmax1; omega
    rcases s5_originB_hub0_allC0 (m0 := r0 - b0.dF) (m1 := r1) (m2 := r2) hM3 hl1_bounds.1 hl1_bounds.2.2.2.2.1 hc1 hY2 hYco2 hYco_le hDmax_eq
      c_in co ec_p1 ec_p3 hclen hc_ge_Y hcopw hco_bd hecp1_l hecp3_l hecp_ms heb_sum_tot
      (by clear * - hec_sum_S hr_sum hb0_le_r0; omega) hboth_sm.1 hboth_sm.2 with
      ⟨C0, C1, C2, hCms, hS0, hS1, hS2, hk2, hk1, he1, he3, hM1, hM3_ok⟩
    have hm0_eq : (t - M) - (b0.dF + s0_1 + s0_3) = r0 - b0.dF := by
      clear * - hr0 hb0_le_r0 hs0_1 hs0_1e hs0_3 hs0_3e; omega
    exact s5_originB_finish_bal hM3 (by clear * - hl1_bounds; omega) (by clear * - hl1_bounds; omega)
      hl1_bounds.2.2.2.2.2.2.2 hMt hl1_bounds.2.1 hl1_bounds.2.2.2.2.2.2.1 hc1 hYco2 b_cur c_in co
      hblen hclen hb_all hc_all hcpw hc0 hcopw hco_bd hsum1 hsum2 hsum_f b0 P1 P3 hP1l hP3l
      (by rw [hP_ms]; exact hb_cons_ms) hb0 pl0 pl1 pl3 (by simp [pl0, List.map_map, Function.comp_def]) hpl1_m hpl3_m
      hf1' hf3' (s0 := b0.dF + s0_1 + s0_3) (s1 := s1_1) (s2 := s2_3)
      (by rw [hpl0_s0, hs0_1e, hs0_3e]) (by rw [hpl0_s1, hs1_1e, hs1_3, zero_add, add_zero])
      (by rw [hpl0_s2, hs2_1, hs2_3e, zero_add, zero_add])
      (by clear * - hr0 hb0_le_r0 hs0_1 hs0_1e hs0_3 hs0_3e; omega)
      (by clear * - hs1_1 hs1_1e; omega) (by clear * - hs2_3 hs2_3e; omega)
      hec_tot_eq hec_drop.1 hec_drop.2 C0 C1 C2 hCms
      (by rw [hm0_eq]; exact hS0)
      (by rw [← hr1]; exact hS1) (by rw [← hr2]; exact hS2) hk2 hk1
      (by rw [hm0_eq, ← hr1]; exact he1)
      (by rw [hm0_eq, ← hr2]; exact he3)
      (by rw [hm0_eq, ← hr1]; exact hM1)
      (by rw [hm0_eq, ← hr2]; exact hM3_ok) hd
  · have hr0_Dmax : D_max ≤ r0 := by
      rcases hsp1 with h01 | hsp1'
      · rcases hsp3 with h03 | hsp3'
        · rw [← hs0_1e] at h01; rw [← hs0_3e] at h03; clear * - hr0 h01 h03 hB0_Dmax; omega
        · rw [← hs0_1e] at h01; rw [← hs2_3e] at hsp3'
          by_cases hY3 : 3 ≤ Y
          · have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
            by_cases hl1_lt : l₁ < (M + 1) / 2
            · have := hO3_and_r1.2.2 hY3 hl1_lt
              clear * - hr0 hr2 h01 hsp3' htot3 this hs2_3 hs2_3e hs0_3 hs0_3e hD hY3; omega
            · have hO3_le := hO3_bal (Or.inl (by clear * - hl1_lt hl1_bounds; omega))
              by_cases hM4 : 4 ≤ M
              · have hS4 : 4 * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
                  have := hS_MY_lb hY3; have hmul := Nat.mul_le_mul_right (Y - 2) hM4; clear * - this hmul; omega
                have hU1 := hU1_le hgt
                clear * - hr0 hr2 h01 hsp3' htot3 hO3_le hO_sum_D hB0U_sum hU1 hS4 hD hY3 hs2_3 hs2_3e hs0_3 hs0_3e; omega
              · have hM_eq3 : M = 3 := by clear * - hM3 hM4; omega
                have hS3 : 3 * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
                  have := hS_MY_lb hY3; rw [hM_eq3] at this; exact this
                have hl_eq2 : l₁ = 2 ∧ l₃ = 2 := by clear * - hM_eq3 hl1_bounds; omega
                clear * - hr0 hr2 h01 hsp3' htot3 hO3_le hO_sum_D hB0U_sum hS3 hM_eq3 hl_eq2 hD hY3 hpq hqt hq3 hMt hs2_3 hs2_3e hs0_3 hs0_3e; omega
          · have hD1 : D_max = 1 := by clear * - hDmax_eq hY2 hY3; omega
            have hS4 : 4 ≤ b₁ + c₁ + co.length := by
              have hYco_eq2 : Y_co = 2 := by clear * - hYco2 hYco_le hY2 hY3; omega
              have hlen := (hsurp222 hYco_eq2).2
              have hco_p : 1 ≤ co.length := List.length_pos_of_ne_nil hco_ne
              clear * - hlen hco_p; omega
            clear * - hr0 hr2 h01 hsp3' htot3 hO3_r1_gt hB0U_sum hO_sum_D hS4 hD1 hs2_3 hs2_3e hs0_3 hs0_3e; omega
      · rcases hsp3 with h03 | hsp3'
        · rw [← hs0_3e] at h03; rw [← hs1_1e] at hsp1'
          by_cases hY3 : 3 ≤ Y
          · have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
            by_cases hM4 : 4 ≤ M
            · have hS4 : 4 * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
                have := hS_MY_lb hY3; have hmul := Nat.mul_le_mul_right (Y - 2) hM4; clear * - this hmul; omega
              clear * - hr0 hr1 h03 hsp1' htot1 hO1_strict hO_sum_D hB0U_sum hU2_le hS4 hD hY3 hs1_1 hs1_1e hs0_1 hs0_1e; omega
            · have hM_eq3 : M = 3 := by clear * - hM3 hM4; omega
              have hS3 : 3 * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
                have := hS_MY_lb hY3; rw [hM_eq3] at this; exact this
              have hl_eq2 : l₁ = 2 ∧ l₃ = 2 := by clear * - hM_eq3 hl1_bounds; omega
              clear * - hr0 hr1 h03 hsp1' htot1 hO1_strict hO_sum_D hB0U_sum hS3 hM_eq3 hl_eq2 hD hY3 hp2 hpq hqt hq3 hMt hs1_1 hs1_1e hs0_1 hs0_1e; omega
          · have hD1 : D_max = 1 := by clear * - hDmax_eq hY2 hY3; omega
            have hS4 : 4 ≤ b₁ + c₁ + co.length := by
              have hYco_eq2 : Y_co = 2 := by clear * - hYco2 hYco_le hY2 hY3; omega
              have hlen := (hsurp222 hYco_eq2).2
              have hco_p : 1 ≤ co.length := List.length_pos_of_ne_nil hco_ne
              clear * - hlen hco_p; omega
            clear * - hr0 hr1 h03 hsp1' htot1 hO1_strict hO_sum_D hB0U_sum hU2_le hS4 hD1 hs1_1 hs1_1e hs0_1 hs0_1e; omega
        · rw [← hs1_1e] at hsp1'; rw [← hs2_3e] at hsp3'
          exfalso; apply hboth_sm; exact ⟨by clear * - hr1 hsp1'; omega, by clear * - hr2 hsp3'; omega⟩
    have hr1_le : r1 ≤ r0 + r2 + b0.dF := by
      rcases hsp1 with h01 | hsp1'
      · rw [← hs0_1e] at h01
        clear * - hr0 hr1 hr2 h01 htot1 htot3 hO3_r1_gt hr_sum hs1_1 hs1_1e hs0_1 hs0_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
      · rw [← hs1_1e] at hsp1'; clear * - hr1 hsp1' hr0_Dmax; omega
    have hr2_le : r2 ≤ r0 + r1 + b0.dF := by
      rcases hsp3 with h03 | hsp3'
      · rw [← hs0_3e] at h03
        clear * - hr0 hr1 hr2 h03 htot1 htot3 hO1_strict hU2_le hs1_1 hs1_1e hs0_1 hs0_1e hs2_3 hs2_3e; omega
      · rw [← hs2_3e] at hsp3'; clear * - hr2 hsp3' hr0_Dmax; omega
    rcases s5_place_ops_3_keep_bal b0.ops hDmax1 hops0_pos hops0_bd hr0_Dmax
      (r1 := r1) (r2 := r2)
      (by rw [s5_list_map_s5OpDF]; change b0.dF + _ ≤ _; clear * - hr_sum h2Dmax_S; omega)
      (by rw [s5_list_map_s5OpDF]; exact hr1_le)
      (by rw [s5_list_map_s5OpDF]; exact hr2_le) with
      ⟨pl0, hpl0_m, hs0_0, hs1_0, hs2_0, hkeep⟩
    obtain ⟨s0_0, hs0_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    obtain ⟨s1_0, hs1_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    obtain ⟨s2_0, hs2_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    have htot0 : s0_0 + s1_0 + s2_0 = b0.dF := by
      have := s5_placed_sum_tot pl0; rw [hpl0_m] at this; rw [hs0_0e, hs1_0e, hs2_0e]; exact this
    obtain ⟨m0, hm0_e⟩ : ∃ x, x = r0 - s0_0 := ⟨_, rfl⟩
    obtain ⟨m1, hm1_e⟩ : ∃ x, x = r1 - s1_0 := ⟨_, rfl⟩
    obtain ⟨m2, hm2_e⟩ : ∃ x, x = r2 - s2_0 := ⟨_, rfl⟩
    have hm_sum : m0 + m1 + m2 = b₁ + c₁ + co.length := by
      clear * - hr_sum htot0 hs0_0 hs0_0e hs1_0 hs1_0e hs2_0 hs2_0e hm0_e hm1_e hm2_e; omega
    have hfin : ∀ C0 C1 C2 : Multiset ℕ,
        C0 + C1 + C2 = (co : Multiset ℕ) → C0.sum ≤ m0 → C1.sum ≤ m1 → C2.sum ≤ m2 →
        (P1.map (fun it : S5Item => it.deg - 2)).sum + C2.card ≤ co.length + c₁ →
        (P3.map (fun it : S5Item => it.deg - 2)).sum + C1.card ≤ co.length + c₁ →
        ec_p1.sum ≤ (m0 - C0.sum) + (m1 - C1.sum) →
        ec_p3.sum ≤ (m2 - C2.sum) + (m0 - C0.sum) →
        (P1.map (fun it : S5Item => it.deg - 2)).sum + ec_p1.sum ≤ (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)) →
        (P3.map (fun it : S5Item => it.deg - 2)).sum + ec_p3.sum ≤ (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)) →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
          fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
            Multiset.replicate b₁ 1 ∧
          fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
            (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro C0 C1 C2 hCms hS0 hS1 hS2 hk2 hk1 he1 he3 hM1 hM3_ok
      have hm0_eq : (t - M) - (s0_0 + s0_1 + s0_3) = m0 := by
        clear * - hm0_e hr0 hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega
      have hm1_eq : (p - l₁) - (s1_0 + s1_1) = m1 := by clear * - hm1_e hr1 hs1_0 hs1_0e hs1_1 hs1_1e; omega
      have hm2_eq : (q - l₃) - (s2_0 + s2_3) = m2 := by clear * - hm2_e hr2 hs2_0 hs2_0e hs2_3 hs2_3e; omega
      exact s5_originB_finish_bal hM3 (by clear * - hl1_bounds; omega) (by clear * - hl1_bounds; omega)
        hl1_bounds.2.2.2.2.2.2.2 hMt hl1_bounds.2.1 hl1_bounds.2.2.2.2.2.2.1 hc1 hYco2 b_cur c_in co
        hblen hclen hb_all hc_all hcpw hc0 hcopw hco_bd hsum1 hsum2 hsum_f b0 P1 P3 hP1l hP3l
        (by rw [hP_ms]; exact hb_cons_ms) hb0 pl0 pl1 pl3 hpl0_m hpl1_m hpl3_m hf1' hf3'
        (s0 := s0_0 + s0_1 + s0_3) (s1 := s1_0 + s1_1) (s2 := s2_0 + s2_3)
        (by rw [hs0_0e, hs0_1e, hs0_3e]) (by rw [hs1_0e, hs1_1e, hs1_3, add_zero])
        (by rw [hs2_0e, hs2_1, hs2_3e, add_zero])
        (by clear * - hr0 hs0_0 hs0_0e hs0_1 hs0_1e hs0_3 hs0_3e; omega)
        (by clear * - hr1 hs1_0 hs1_0e hs1_1 hs1_1e; omega)
        (by clear * - hr2 hs2_0 hs2_0e hs2_3 hs2_3e; omega)
        hec_tot_eq hec_drop.1 hec_drop.2 C0 C1 C2 hCms
        (by rw [hm0_eq]; exact hS0) (by rw [hm1_eq]; exact hS1) (by rw [hm2_eq]; exact hS2)
        hk2 hk1 (by rw [hm0_eq, hm1_eq]; exact he1) (by rw [hm0_eq, hm2_eq]; exact he3)
        (by rw [hm0_eq, hm1_eq]; exact hM1) (by rw [hm0_eq, hm2_eq]; exact hM3_ok) hd
    rcases hkeep with ⟨hm0_D, hm1_bal, hm2_bal, hm1_str⟩ | ⟨hm1_sm, hm2_sm⟩
    · let bon1 : ℕ := if co.sum + 2 ≤ m0 + m1 + m2 ∧ m1 + 1 ≤ m0 + m2 then 2 else 1
      have hsp := s5_originB_hub0_split_bounds (m1 := m1) (bonus := bon1) hM3 hl1_bounds.1 hl1_bounds.2.2.2.2.2.2.2
        hl1_bounds.2.2.2.2.1 hc1 (by dsimp only [bon1]; split_ifs <;> (clear * -; omega)) b0 hb0 tail_s P1 P3 c_in co
        ec_p1 ec_p3 hclen hcpw hc0 hP1l htl_deg_pw heb1_bal heb3_bal (fun _ => hP1_tk) heb_sum_tot
        hecp_fle hecp_1le hecp_3le hecp_str hecp_eq hecp_lb
        (fun hlt => by have := hU1_le_lt hlt; clear * - this hm1_e hr1; omega)
        (fun hl3p hall_eq _ => Or.inl (by
          have hcin3 : 3 * M ≤ (c_in.map S5Item.deg).sum := by
            have : ∀ L : List S5Item, (∀ z ∈ L, 3 ≤ z.deg) → 3 * L.length ≤ (L.map S5Item.deg).sum := by
              intro L; induction L with | nil => intro _; simp | cons u us ih =>
                intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
                have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
            simpa [hclen] using this c_in (fun z hz => by rw [hall_eq z hz]; exact hc0)
          have hco2 : 2 ≤ co.sum := by
            cases co with | nil => exact (hco_ne rfl).elim | cons u us =>
              have h1 := (hco_bd u (by simp)).1; simp only [List.sum_cons]; clear * - h1; omega
          have hS_big : co.sum + M ≤ b₁ + c₁ + co.length := by
            clear * - hsum1 hsum2 hcin3 hc1 hM3; omega
          have hB0_2 : 2 ≤ t - M := by
            have h3t : (2 * M + 1) + s5ItemsDF b_cur + (b₁ + c₁ + co.length) ≤ 3 * t := by
              clear * - hsum_f hpq hqt; omega
            clear * - h3t hDpos hS_big hco2 hM3; omega
          have hr1_lt : r1 < r0 + r2 + (b0.ops.map s5OpDF).sum := by
            rw [s5_list_map_s5OpDF]; change r1 < r0 + r2 + b0.dF
            rcases hsp1 with h01 | hsp1'
            · rw [← hs0_1e] at h01
              have h3b := hO3_bal (Or.inl (by clear * - hl3p hl1_bounds; omega))
              clear * - hr0 hr1 hr2 h01 htot1 htot3 h3b hB0_2 hl3p hpq hMt hl1_bounds hs1_1 hs1_1e hs0_3 hs0_3e hs2_3 hs2_3e; omega
            · rw [← hs1_1e] at hsp1'; clear * - hr1 hsp1' hr0_Dmax hDmax1; omega
          have hm1s : m1 + 1 ≤ m0 + m2 := by
            have := hm1_str hr1_lt
            clear * - this hm0_e hm1_e hm2_e hs0_0e hs1_0e hs2_0e; omega
          dsimp only [bon1]; rw [if_pos ⟨by clear * - hm_sum hS_big hM3; omega, hm1s⟩]))
      dsimp only at hsp
      rcases s5_pack_co_balanced (Y := Y_co) (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
        (eb0 := b0.deg - 3) (eb1 := (P1.map (fun it : S5Item => it.deg - 2)).sum)
        (eb3 := (P3.map (fun it : S5Item => it.deg - 2)).sum)
        (ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) (ec1 := ec_p1.sum) (ec3 := ec_p3.sum)
        hcopw hco_bd hYco2 hc1 heb_sum_tot (by clear * - hec_sum_S hm_sum; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by clear * - hm0_D hDmax_Yco hm0_e hs0_0e; omega,
            by clear * - hm1_bal hm0_e hm1_e hm2_e hs0_0e hs1_0e hs2_0e; omega,
            by clear * - hm2_bal hm0_e hm1_e hm2_e hs0_0e hs1_0e hs2_0e; omega,
            hpack3 m0 m1 m2 hm_sum, hsp.2.1, Or.inl hsp.1, hsp.2.2.2.1,
            Or.inl (by clear * - hsp; split_ifs <;> omega),
            by rcases hsp.2.2.2.2.2.2.1 with ⟨hA, hB⟩ | ⟨hA, hB⟩
               · exact Or.inl ⟨hA, Or.inl hB⟩
               · exact Or.inr ⟨Or.inl hA, hB⟩⟩))))) with
        ⟨C0, C1, C2, hCms, hS0, hS1, hS2, hk2, hk1, he1, he3, hM1, hM3_ok⟩
      exact hfin C0 C1 C2 hCms hS0 hS1 hS2 hk2 hk1 he1 he3 hM1 hM3_ok
    · rcases s5_originB_hub0_allC0 (m0 := m0) (m1 := m1) (m2 := m2) hM3 hl1_bounds.1 hl1_bounds.2.2.2.2.1 hc1 hY2 hYco2 hYco_le hDmax_eq
        c_in co ec_p1 ec_p3 hclen hc_ge_Y hcopw hco_bd hecp1_l hecp3_l hecp_ms heb_sum_tot
        (by clear * - hec_sum_S hm_sum; omega)
        (by clear * - hm1_sm hm1_e hs1_0e; omega) (by clear * - hm2_sm hm2_e hs2_0e; omega) with
        ⟨C0, C1, C2, hCms, hS0, hS1, hS2, hk2, hk1, he1, he3, hM1, hM3_ok⟩
      exact hfin C0 C1 C2 hCms hS0 hS1 hS2 hk2 hk1 he1 he3 hM1 hM3_ok

private lemma s5_originB_hub0_dom {d M p q t b₁ c₁ Y Y_co : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hY2 : 2 ≤ Y) (hYco2 : 2 ≤ Y_co) (hYco_le : Y_co ≤ Y)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).deg)
    (hb0_deg_dom : ∀ it ∈ b_cur.tail, it.deg ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).deg)
    (hb0_dom : ∀ it ∈ b_cur.tail, it.dF ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_ge_Y : ∀ z ∈ c_in, Y ≤ z.deg)
    (hc_nu3 : 4 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg ∨ 3 ≤ (c_in[1]'(by clear * - hM3 hclen; omega)).deg)
    (hcopw : List.Pairwise (· ≥ ·) co) (hco_ne : co ≠ [])
    (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_co) (hYco_mem : Y_co ∈ co)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁ + co.length)
    (hDpos : 0 < s5ItemsDF b_cur)
    (hops_bd : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ max 1 (Y - 1))
    (hnot_m3y3 : ¬ (M = 3 ∧ Y_co = 3 ∧ c₁ = 1 ∧ (c_in.map S5Item.deg).sum = 9))
    (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc0 : 3 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg := by
    have h01 : (c_in[1]'(by clear * - hM3 hclen; omega)).deg ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg := by
      cases c_in with | nil => simp at hclen; clear * - hM3 hclen; omega | cons a tl =>
        cases tl with | nil => simp at hclen; clear * - hM3 hclen; omega | cons b _ =>
          exact (List.pairwise_cons.mp hcpw).1 b (by simp)
    clear * - hc_nu3 h01; omega
  have hsurp := s5_originB_surplus_bounds hM3 hp2 hpq hqt hMt hb1 hc1 hY2 hYco2 hYco_le
    b_cur c_in co hblen hclen hcpw hc_ge_Y hc_nu3 hco_ne hco_bd hYco_mem hsum1 hsum2 hsum_f hDpos hnot_m3y3
  dsimp only at hsurp
  obtain ⟨D_max, hDmax_eq⟩ : ∃ x, x = max 1 (Y - 1) := ⟨_, rfl⟩
  have hDmax1 : 1 ≤ D_max := hDmax_eq ▸ le_max_left _ _
  have hDmax_Yco : Y_co - 1 ≤ D_max := by
    have : Y - 1 ≤ D_max := hDmax_eq ▸ le_max_right _ _; clear * - this hYco_le; omega
  have h2Dmax_S : 2 * D_max ≤ b₁ + c₁ + co.length := hDmax_eq ▸ hsurp.1
  have hpack3 : ∀ m0 m1 m2 : ℕ, m0 + m1 + m2 = b₁ + c₁ + co.length →
      (3 ≤ Y_co ∧ co.sum + 2 * Y_co ≤ m0 + m1 + m2 + 2) ∨
      (Y_co = 2 ∧ co.length ≤ m0 / 2 + m1 / 2 + m2 / 2) := by
    intro m0 m1 m2 hms; rw [hms]
    by_cases h3 : 3 ≤ Y_co
    · exact Or.inl ⟨h3, hsurp.2.2.1 h3⟩
    · have h2 : Y_co = 2 := by clear * - hYco2 h3; omega
      have hlen2 := (hsurp.2.2.2 h2).2
      exact Or.inr ⟨h2, by clear * - hlen2 hms; omega⟩
  obtain ⟨l₁, hl1_eq⟩ : ∃ x, x = min p (min ((M + 1) / 2) ((t + p - q + 2) / 2)) := ⟨_, rfl⟩
  obtain ⟨l₃, hl3_eq⟩ : ∃ x, x = M + 1 - l₁ := ⟨_, rfl⟩
  have hl1_bounds : 2 ≤ l₁ ∧ l₁ ≤ p ∧ l₁ ≤ (M + 1) / 2 ∧ 2 * l₁ ≤ t + p - q + 2 ∧
      l₁ ≤ l₃ ∧ 2 ≤ l₃ ∧ l₃ ≤ q ∧ l₁ + l₃ = M + 1 := by
    have h1 : l₁ ≤ p := hl1_eq ▸ Nat.min_le_left _ _
    have h2 : l₁ ≤ (M + 1) / 2 := le_trans (hl1_eq ▸ Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have h3 : l₁ ≤ (t + p - q + 2) / 2 := le_trans (hl1_eq ▸ Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hge : 2 ≤ l₁ ∧ M + 1 - q ≤ l₁ := by
      have hlo1 : M + 1 - q ≤ p := by clear * - hMpq hM3 hp2 hq3; omega
      have hlo2 : M + 1 - q ≤ (M + 1) / 2 := by clear * - hMpq hpq hM3 hp2 hq3; omega
      have hlo3 : M + 1 - q ≤ (t + p - q + 2) / 2 := by clear * - hsum_f hMt hpq hqt; omega
      rw [hl1_eq]
      exact ⟨le_min hp2 (le_min (by clear * - hM3; omega) (by clear * - hp2 hqt; omega)),
        le_min hlo1 (le_min hlo2 hlo3)⟩
    refine ⟨hge.1, h1, h2, (by clear * - h3; omega), (by clear * - h2 hl3_eq hM3; omega),
      (by clear * - h2 hl3_eq hM3; omega), (by clear * - hge hl3_eq hM3; omega),
      (by clear * - h2 hl3_eq hM3; omega)⟩
  have hB0U_sum : (t - M) + (p - l₁) + (q - l₃) = s5ItemsDF b_cur + (b₁ + c₁ + co.length) := by
    clear * - hsum_f hMt hl1_bounds; omega
  have hU2_le : q - l₃ ≤ (t - M) + (p - l₁) + 1 := by
    clear * - hl1_bounds hMt hqt; omega
  have hU1_le_lt : l₁ < (M + 1) / 2 → p - l₁ ≤ l₁ - 1 := by
    intro hlt
    have hor : l₁ = p ∨ l₁ = (t + p - q + 2) / 2 := by
      rcases le_total p (min ((M + 1) / 2) ((t + p - q + 2) / 2)) with h | h
      · exact Or.inl (by rw [hl1_eq, min_eq_left h])
      · rcases le_total ((M + 1) / 2) ((t + p - q + 2) / 2) with h2 | h2
        · exfalso; have h1' : l₁ = (M + 1) / 2 := by rw [hl1_eq, min_eq_right h, min_eq_left h2]
          clear * - hlt h1'; omega
        · exact Or.inr (by rw [hl1_eq, min_eq_right h, min_eq_right h2])
    rcases hor with h | h <;> (clear * - h hl1_bounds hqt; omega)
  have hU1_le : t > M → p - l₁ ≤ (t - M) + (q - l₃) := by
    intro hgt
    have hor : l₁ = p ∨ l₁ = (M + 1) / 2 ∨ l₁ = (t + p - q + 2) / 2 := by
      rcases le_total p (min ((M + 1) / 2) ((t + p - q + 2) / 2)) with h | h
      · exact Or.inl (by rw [hl1_eq, min_eq_left h])
      · rcases le_total ((M + 1) / 2) ((t + p - q + 2) / 2) with h2 | h2
        · exact Or.inr (Or.inl (by rw [hl1_eq, min_eq_right h, min_eq_left h2]))
        · exact Or.inr (Or.inr (by rw [hl1_eq, min_eq_right h, min_eq_right h2]))
    rcases hor with h | h | h <;> (clear * - h hgt hl1_bounds hMt hpq hqt; omega)
  have hb_ne : b_cur ≠ [] := by intro h; rw [h] at hblen; simp at hblen; clear * - hM3 hblen; omega
  let b0 := b_cur[0]'(by clear * - hM3 hblen; omega)
  have hb0_mem : b0 ∈ b_cur := List.getElem_mem (by clear * - hM3 hblen; omega)
  let tail_s := s5SortItems b_cur.tail
  rcases s5SortItems_props b_cur.tail with ⟨htl_len, htl_ms, _⟩
  have htl_pw := s5SortItems_lex_pw b_cur.tail
  have htl_len' : tail_s.length = M - 1 := by rw [htl_len, List.length_tail, hblen]
  have hb_cons_ms : b0 ::ₘ (tail_s : Multiset S5Item) = (b_cur : Multiset S5Item) := by
    rw [htl_ms]; cases b_cur with | nil => exact (hb_ne rfl).elim | cons u us => rfl
  have htl_mem : ∀ it ∈ tail_s, it ∈ b_cur.tail := fun it hit => by
    rw [← Multiset.mem_coe, htl_ms, Multiset.mem_coe] at hit; exact hit
  have htl_deg_pw : List.Pairwise (fun a b : S5Item => (a.deg - 2) ≥ (b.deg - 2)) tail_s :=
    htl_pw.imp (fun h => by rcases h with h | ⟨h, _⟩ <;> (clear * - h; omega))
  have htl_eb_le : ∀ it ∈ tail_s, it.deg - 2 ≤ (b0.deg - 3) + 1 := by
    intro it hit
    have hle : it.deg ≤ b0.deg := hb0_deg_dom it (htl_mem it hit)
    have hb0' : 3 ≤ b0.deg := hb0
    clear * - hle hb0'; omega
  have htl_df_le : ∀ it ∈ tail_s, it.dF ≤ b0.dF := fun it hit => hb0_dom it (htl_mem it hit)
  have hb0_df_pos : 1 ≤ b0.dF := by
    by_contra h0; have hz : b0.dF = 0 := by clear * - h0; omega
    have htl0 : (tail_s.map S5Item.dF).sum = 0 := by
      have : ∀ L : List S5Item, (∀ it ∈ L, it.dF = 0) → (L.map S5Item.dF).sum = 0 := by
        intro L; induction L with | nil => intro _; simp | cons u us ih =>
          intro h; simp [h u (by simp), ih (fun z hz => h z (by simp [hz]))]
      exact this tail_s (fun it hit => by have h1 := htl_df_le it hit; clear * - h1 hz; omega)
    have hall : b0.dF + (tail_s.map S5Item.dF).sum = s5ItemsDF b_cur := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hb_cons_ms
      simpa [s5ItemsDF, S5Item.dF, Multiset.sum_coe] using this
    clear * - hDpos hall hz htl0; omega
  rcases s5_pair_bal_split (fun it : S5Item => it.deg - 2) S5Item.dF tail_s (l₁ - 1) (l₃ - 1)
    (X := (b0.deg - 3) + 1) (V := b0.dF) (by clear * - hl1_bounds; omega)
    (by clear * - htl_len' hl1_bounds; omega) htl_deg_pw htl_eb_le htl_df_le with
    ⟨P1, P3, hP1l, hP3l, hP_ms, heb1_bal, heb3_bal, hO1_bal, hO1_str, hO3_bal, hP1_tk, hP1_lb⟩
  have hO1_strict : (P1.map S5Item.dF).sum + 1 ≤ (P3.map S5Item.dF).sum + b0.dF := hO1_str hb0_df_pos
  let ec_int : List ℕ := c_in.tail.map (fun it : S5Item => it.deg - 2)
  have hec_len : ec_int.length = M - 1 := by simp [ec_int, hclen]
  have hec_pw : List.Pairwise (· ≥ ·) ec_int := by
    have : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in.tail := by
      cases c_in with | nil => simp | cons _ _ => exact (List.pairwise_cons.mp hcpw).2
    exact (List.pairwise_map.mpr (this.imp (fun h => by clear * - h; omega)))
  have hec_le : ∀ x ∈ ec_int, x ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    have hle : it.deg ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).deg := by
      cases c_in with | nil => simp at hclen; clear * - hM3 hclen; omega | cons u us =>
        exact (List.pairwise_cons.mp hcpw).1 it hit
    clear * - hle hc0; omega
  let big_ec : Bool := decide ((P1.map (fun it : S5Item => it.deg - 2)).sum ≤ (P3.map (fun it : S5Item => it.deg - 2)).sum)
  rcases s5_ec_alt_split_le ec_int (l₁ - 1) (l₃ - 1) big_ec
    (X := ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + 1) (by clear * - hl1_bounds; omega)
    (by clear * - hec_len hl1_bounds; omega) hec_pw hec_le with
    ⟨ec_p1, ec_p3, hecp1_l, hecp3_l, hecp_ms, hecp_fle, hecp_1le, hecp_3le, hecp_str, hecp_eq, hecp_lb⟩
  have hec_drop := s5_desc_drop_le_split hec_pw hecp1_l hecp3_l hecp_ms
  have hec_tot_eq : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum =
      ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_int.sum := by
    have h := congrArg Multiset.sum hecp_ms; simp only [Multiset.sum_add, Multiset.sum_coe] at h
    dsimp only [ec_int] at h ⊢; clear * - h; omega
  have hec_sum_S : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum + co.sum + c₁ =
      b₁ + c₁ + co.length := by
    have hcsum : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_int.sum + (2 * M + 1) = (c_in.map S5Item.deg).sum := by
      have h2 : ∀ z ∈ c_in.tail, 2 ≤ z.deg := fun z hz => le_trans hY2 (hc_ge_Y z (List.mem_of_mem_tail hz))
      have htl_s : ec_int.sum + 2 * (M - 1) = (c_in.tail.map S5Item.deg).sum := by
        have haux : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg) →
            (L.map (fun it : S5Item => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
          intro L; induction L with | nil => intro _; simp | cons u us ih =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); clear * - hu hr; omega
        simpa [ec_int, hclen] using haux c_in.tail h2
      cases c_in with | nil => simp at hclen; clear * - hM3 hclen; omega | cons u us =>
        simp only [List.map_cons, List.sum_cons, List.tail_cons, List.getElem_cons_zero] at htl_s hc0 ⊢
        clear * - htl_s hc0 hM3; omega
    clear * - hec_tot_eq hcsum hsum1 hsum2; omega
  have heb_sum_tot : (b0.deg - 3) + (P1.map (fun it : S5Item => it.deg - 2)).sum +
      (P3.map (fun it : S5Item => it.deg - 2)).sum = co.length + c₁ := by
    have h2 : ∀ z ∈ tail_s, 2 ≤ z.deg := fun z hz => (hb_all z (List.mem_of_mem_tail (htl_mem z hz))).1
    have htl_s : (tail_s.map (fun it : S5Item => it.deg - 2)).sum + 2 * (M - 1) = (tail_s.map S5Item.deg).sum := by
      have haux : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg) →
          (L.map (fun it : S5Item => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
        intro L; induction L with | nil => intro _; simp | cons u us ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); clear * - hu hr; omega
      simpa [htl_len'] using haux tail_s h2
    have hms_b : (P1.map (fun it : S5Item => it.deg - 2)).sum + (P3.map (fun it : S5Item => it.deg - 2)).sum =
        (tail_s.map (fun it : S5Item => it.deg - 2)).sum := by
      have := congrArg (fun M : Multiset S5Item => (M.map (fun it : S5Item => it.deg - 2)).sum) hP_ms
      simpa [Multiset.sum_coe] using this
    have hb_s : b0.deg + (tail_s.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
      have := congrArg (fun M : Multiset S5Item => (M.map S5Item.deg).sum) hb_cons_ms
      simpa [Multiset.sum_coe] using this
    have hb0' : 3 ≤ b0.deg := hb0
    clear * - htl_s hms_b hb_s hsum1 hb0' hM3; omega
  have hO_sum_D : b0.dF + (P1.map S5Item.dF).sum + (P3.map S5Item.dF).sum = s5ItemsDF b_cur := by
    have h1 := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hP_ms
    have h2 := congrArg (fun M : Multiset S5Item => (M.map S5Item.dF).sum) hb_cons_ms
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_coe, Multiset.sum_coe] at h1 h2
    simpa [s5ItemsDF, S5Item.dF] using (by clear * - h1 h2; omega :
      b0.dF + (P1.map S5Item.dF).sum + (P3.map S5Item.dF).sum = (b_cur.map S5Item.dF).sum)
  have hcin_ge_MY : M * Y ≤ (c_in.map S5Item.deg).sum := by
    have : ∀ L : List S5Item, (∀ z ∈ L, Y ≤ z.deg) → L.length * Y ≤ (L.map S5Item.deg).sum := by
      intro L; induction L with | nil => intro _; simp | cons u us ih =>
        intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); rw [Nat.succ_mul]; clear * - h1 h2; omega
    simpa [hclen] using this c_in hc_ge_Y
  have hS_MY_lb : 3 ≤ Y → M * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
    intro hY3
    have hco2 : 2 ≤ co.sum := by
      cases co with | nil => exact (hco_ne rfl).elim | cons u us =>
        have h1 := (hco_bd u (by simp)).1; simp only [List.sum_cons]; clear * - h1; omega
    have hMY : M * Y = 2 * M + M * (Y - 2) := by
      have h : Y = 2 + (Y - 2) := by clear * - hY3; omega
      (conv_lhs => rw [h]); rw [Nat.mul_add, Nat.mul_comm M 2]
    clear * - hsum1 hsum2 hcin_ge_MY hco2 hMY hc1; omega
  have hO3_and_r1 :
      (P3.map S5Item.dF).sum + (D_max - 1) ≤ (q - l₃) + (t - M) ∧
      2 * (p - l₁) ≤ (b₁ + c₁ + co.length) + 2 * (b0.dF + (P1.map S5Item.dF).sum) + (if t = M then 1 else 0) ∧
      (3 ≤ Y → l₁ < (M + 1) / 2 → (P3.map S5Item.dF).sum + (2 * D_max - 1) ≤ (q - l₃) + (t - M)) := by
    by_cases hdrop0 : l₃ - 1 ≤ (l₁ - 1) + 1 ∨ ∀ a ∈ tail_s.drop (2 * (l₁ - 1)), a.dF = 0
    · have h3le := hO3_bal hdrop0
      have hgt_or : (p - l₁ ≤ (t - M) + (q - l₃)) ∨ (t = M ∧ D_max = 1 ∧ p - l₁ ≤ (q - l₃) + 1) := by
        by_cases hgt : t > M
        · exact Or.inl (hU1_le hgt)
        · have htM : t = M := by clear * - hMt hgt; omega
          have hYeq2 : Y = 2 := by
            by_contra hne; have h3 : 3 ≤ Y := by clear * - hY2 hne; omega
            have := hsurp.2.1 h3; rw [htM] at this; clear * - this hDmax1 hDmax_eq h3; omega
          have hD1 : D_max = 1 := by clear * - hDmax_eq hYeq2; omega
          have hor : l₁ = p ∨ l₁ = (M + 1) / 2 ∨ l₁ = (t + p - q + 2) / 2 := by
            rcases le_total p (min ((M + 1) / 2) ((t + p - q + 2) / 2)) with h | h
            · exact Or.inl (by rw [hl1_eq, min_eq_left h])
            · rcases le_total ((M + 1) / 2) ((t + p - q + 2) / 2) with h2 | h2
              · exact Or.inr (Or.inl (by rw [hl1_eq, min_eq_right h, min_eq_left h2]))
              · exact Or.inr (Or.inr (by rw [hl1_eq, min_eq_right h, min_eq_right h2]))
          exact Or.inr ⟨htM, hD1, by rcases hor with h | h | h <;> (clear * - h htM hl1_bounds hpq hqt; omega)⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hgt_or with h | ⟨htM, hD1, h⟩ <;> (clear * - h3le hO_sum_D hB0U_sum h h2Dmax_S hDmax1; omega)
      · rcases hgt_or with h | ⟨htM, hD1, h⟩
        · clear * - h3le hO_sum_D hB0U_sum h h2Dmax_S hDmax1; omega
        · rw [if_pos htM]; clear * - h3le hO_sum_D hB0U_sum htM hD1 h h2Dmax_S hDmax1; omega
      · intro hY3 hlt
        have hM4 : 4 ≤ M := by clear * - hlt hl1_bounds; omega
        have hS4 : 4 * (Y - 2) + 2 ≤ b₁ + c₁ + co.length := by
          have := hS_MY_lb hY3; have hmul := Nat.mul_le_mul_right (Y - 2) hM4; clear * - this hmul; omega
        have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
        have hU1 := hU1_le (by have := hsurp.2.1 hY3; clear * - this hD hY3; omega)
        clear * - h3le hO_sum_D hB0U_sum hU1 hS4 hD hY3; omega
    · have hl1_lt : l₁ < (M + 1) / 2 := by clear * - hdrop0 hl1_bounds; omega
      have hU1_le_l1 : p - l₁ ≤ l₁ - 1 := hU1_le_lt hl1_lt
      by_cases hY3 : 3 ≤ Y
      · have hS_ge := hS_MY_lb hY3
        have hM4 : 4 ≤ M := by clear * - hl1_lt hl1_bounds; omega
        have hD : D_max = Y - 1 := by clear * - hDmax_eq hY3; omega
        have hMY_ge : (M - 2) * (Y - 2) + 2 * (Y - 2) = M * (Y - 2) := by
          have h : M = (M - 2) + 2 := by clear * - hM4; omega
          (conv_rhs => rw [h]); rw [Nat.add_mul]
        have hm2_ge : M - 2 ≤ (M - 2) * (Y - 2) := by
          simpa using Nat.mul_le_mul_left (M - 2) (by clear * - hY3; omega : 1 ≤ Y - 2)
        refine ⟨by clear * - hB0U_sum hO_sum_D hU1_le_l1 hS_ge hMY_ge hm2_ge hl1_lt hM4 hD hY3; omega,
          by clear * - hU1_le_l1 hS_ge hMY_ge hm2_ge hl1_lt hM4 hY3; omega,
          fun _ _ => by clear * - hB0U_sum hO_sum_D hU1_le_l1 hS_ge hMY_ge hm2_ge hl1_lt hM4 hD hY3 hb0_df_pos; omega⟩
      · have hYeq2 : Y = 2 := by clear * - hY2 hY3; omega
        have hD1 : D_max = 1 := by clear * - hDmax_eq hYeq2; omega
        by_cases heb_big : 2 * (l₁ - 1) ≤ co.length + c₁
        · exact ⟨by clear * - hB0U_sum hO_sum_D hU1_le_l1 heb_big hb1 hD1; omega,
            by clear * - hU1_le_l1 heb_big hb1 hb0_df_pos; omega, fun h3 _ => by clear * - hYeq2 h3; omega⟩
        · have hex_pos : ∃ a ∈ tail_s.drop (2 * (l₁ - 1)), 1 ≤ a.dF := by
            by_contra hnone; apply hdrop0; right; intro a ha; by_contra hne0
            exact hnone ⟨a, ha, by clear * - hne0; omega⟩
          rcases hex_pos with ⟨a_tail, ha_mem, ha_df⟩
          let k := (co.length + c₁ + 1) / 2
          have hk_le : k ≤ l₁ - 1 := by clear * - heb_big; omega
          have hk_lb : co.length + c₁ ≤ 2 * k := by dsimp only [k]; clear * -; omega
          have hk_ub : 2 * k ≤ co.length + c₁ + 1 := by dsimp only [k]; clear * -; omega
          have hdeg2_after : ∀ z ∈ tail_s.drop (2 * k), z.deg = 2 := by
            intro z hz
            have hcnt_le : (tail_s.filter (fun it => 3 ≤ it.deg)).length ≤ co.length + c₁ := by
              have haux : ∀ L : List S5Item, (L.filter (fun it => 3 ≤ it.deg)).length ≤
                  (L.map (fun it : S5Item => it.deg - 2)).sum := by
                intro L; induction L with | nil => simp | cons u us ih =>
                  simp only [List.filter_cons, List.map_cons, List.sum_cons]
                  by_cases hu : 3 ≤ u.deg <;> simp [hu] <;> (clear * - hu ih; omega)
              have hms_s : (P1.map (fun it : S5Item => it.deg - 2)).sum + (P3.map (fun it : S5Item => it.deg - 2)).sum =
                  (tail_s.map (fun it : S5Item => it.deg - 2)).sum := by
                have := congrArg (fun M : Multiset S5Item => (M.map (fun it : S5Item => it.deg - 2)).sum) hP_ms
                simpa [Multiset.sum_coe] using this
              have := haux tail_s; clear * - this hms_s heb_sum_tot; omega
            have hz2 : 2 ≤ z.deg := (hb_all z (List.mem_of_mem_tail (htl_mem z (List.mem_of_mem_drop hz)))).1
            by_contra hne2; have hz3 : 3 ≤ z.deg := by clear * - hz2 hne2; omega
            have hall_tk : ∀ u ∈ tail_s.take (2 * k), 3 ≤ u.deg := by
              intro u hu
              have hpw_app : List.Pairwise (fun x y => x.deg ≥ y.deg) (tail_s.take (2 * k) ++ tail_s.drop (2 * k)) := by
                rw [List.take_append_drop]; exact htl_pw.imp (fun h => by rcases h with h | ⟨h, _⟩ <;> (clear * - h; omega))
              have h1 := (List.pairwise_append.mp hpw_app).2.2 u hu z hz; clear * - h1 hz3; omega
            have hfilt_ge : (tail_s.take (2 * k)).length + 1 ≤ (tail_s.filter (fun it => 3 ≤ it.deg)).length := by
              have hts : tail_s = tail_s.take (2 * k) ++ tail_s.drop (2 * k) := (List.take_append_drop _ _).symm
              (conv_rhs => rw [hts]); rw [List.filter_append, List.length_append]
              have h1 : (tail_s.take (2 * k)).filter (fun it => 3 ≤ it.deg) = tail_s.take (2 * k) :=
                List.filter_eq_self.mpr (fun u hu => by simpa using hall_tk u hu)
              have h2 : 1 ≤ ((tail_s.drop (2 * k)).filter (fun it => 3 ≤ it.deg)).length :=
                List.length_pos_of_mem (List.mem_filter.mpr ⟨hz, by simpa using hz3⟩)
              rw [h1]; clear * - h2; omega
            have htk_l : (tail_s.take (2 * k)).length = 2 * k := by
              rw [List.length_take]; clear * - htl_len' hk_le hl1_bounds; omega
            clear * - hcnt_le hfilt_ge htk_l hk_lb; omega
          have hge1 : ∀ u ∈ tail_s.drop (2 * k), u ∈ tail_s.take (2 * (l₁ - 1)) → 1 ≤ u.dF := by
            intro u hu_d hu_t
            have hu2 : u.deg = 2 := hdeg2_after u hu_d
            have ha2 : a_tail.deg = 2 := hdeg2_after a_tail (by
              have hsub : tail_s.drop (2 * (l₁ - 1)) = (tail_s.drop (2 * k)).drop (2 * (l₁ - 1) - 2 * k) := by
                rw [List.drop_drop]; congr 1; clear * - hk_le; omega
              rw [hsub] at ha_mem; exact List.mem_of_mem_drop ha_mem)
            have hpw_split := List.pairwise_append.mp (by rw [List.take_append_drop]; exact htl_pw :
              List.Pairwise (fun x y => x.deg > y.deg ∨ (x.deg = y.deg ∧ x.dF ≥ y.dF))
                (tail_s.take (2 * (l₁ - 1)) ++ tail_s.drop (2 * (l₁ - 1))))
            rcases hpw_split.2.2 u hu_t a_tail ha_mem with hlt | ⟨_, hge⟩
            · clear * - hu2 ha2 hlt; omega
            · clear * - ha_df hge; omega
          have hO1_lb := hP1_lb k hk_le 1 hge1
          simp only [mul_one] at hO1_lb
          exact ⟨by clear * - hB0U_sum hO_sum_D hU1_le_l1 hO1_lb hb0_df_pos hb1 hD1 hk_le hk_lb; omega,
            by clear * - hU1_le_l1 hO1_lb hb0_df_pos hb1 hk_le hk_ub; omega, fun h3 _ => by clear * - hYeq2 h3; omega⟩
  by_cases hB0_zero : t = M
  · have hYeq2 : Y = 2 := by
      by_contra hne; have h3 : 3 ≤ Y := by clear * - hY2 hne; omega
      have := hsurp.2.1 h3; rw [hB0_zero] at this; clear * - this hDmax1 hDmax_eq h3; omega
    have hYco_eq2 : Y_co = 2 := by clear * - hYco2 hYco_le hYeq2; omega
    have hD1 : D_max = 1 := by clear * - hDmax_eq hYeq2; omega
    have hU12_bal : p - l₁ ≤ (q - l₃) + 1 ∧ q - l₃ ≤ (p - l₁) + 1 := by
      have hor : l₁ = p ∨ l₁ = (M + 1) / 2 ∨ l₁ = (t + p - q + 2) / 2 := by
        rcases le_total p (min ((M + 1) / 2) ((t + p - q + 2) / 2)) with h | h
        · exact Or.inl (by rw [hl1_eq, min_eq_left h])
        · rcases le_total ((M + 1) / 2) ((t + p - q + 2) / 2) with h2 | h2
          · exact Or.inr (Or.inl (by rw [hl1_eq, min_eq_right h, min_eq_left h2]))
          · exact Or.inr (Or.inr (by rw [hl1_eq, min_eq_right h, min_eq_right h2]))
      rcases hor with h | h | h <;> (clear * - h hB0_zero hl1_bounds hpq hqt; omega)
    have hO1_le_U1 : (P1.map S5Item.dF).sum ≤ p - l₁ := by
      clear * - hO1_strict hO_sum_D hB0U_sum hB0_zero hU12_bal h2Dmax_S hD1; omega
    have hO3_le_U2 : (P3.map S5Item.dF).sum ≤ q - l₃ := by
      have := hO3_and_r1.1; rw [hB0_zero, Nat.sub_self, add_zero] at this; clear * - this hD1; omega
    let pl1 : List (S5Op × Fin 3) := (P1.map S5Item.ops).flatten.map (fun op => (op, (1 : Fin 3)))
    let pl3 : List (S5Op × Fin 3) := (P3.map S5Item.ops).flatten.map (fun op => (op, (2 : Fin 3)))
    have hpl1_s1 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = (P1.map S5Item.dF).sum := by
      simpa [pl1, s5_flatten_ops_dF_eq] using s5_const_face_sum (P1.map S5Item.ops).flatten 1 1
    have hpl3_s2 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = (P3.map S5Item.dF).sum := by
      simpa [pl3, s5_flatten_ops_dF_eq] using s5_const_face_sum (P3.map S5Item.ops).flatten 2 2
    have hpl1_s0 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hpl1_s2 : (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hpl3_s0 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hpl3_s1 : (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 := by
      rw [s5_const_face_sum, if_neg (by decide)]
    have hb0_ops1 : ∀ op ∈ b0.ops, s5OpDF op ≤ 1 := fun op hop => by
      have := (hops_bd b0 hb0_mem op hop).2
      clear * - this hDmax_eq hD1; omega
    have hO3_r1_eq : 2 * (p - l₁) ≤ (b₁ + c₁ + co.length) + 2 * (b0.dF + (P1.map S5Item.dF).sum) + 1 := by
      have h := hO3_and_r1.2.1; rw [if_pos hB0_zero] at h; exact h
    rcases s5_place_ops_2_d1_bal b0.ops hb0_ops1 (r1 := (p - l₁) - (P1.map S5Item.dF).sum)
      (r2 := (q - l₃) - (P3.map S5Item.dF).sum)
      (by rw [s5_list_map_s5OpDF]; change b0.dF ≤ _; clear * - hB0U_sum hB0_zero hO_sum_D hO1_le_U1 hO3_le_U2; omega)
      (by rw [s5_list_map_s5OpDF]; change _ ≤ _ + b0.dF + 1; clear * - hO3_r1_eq hB0U_sum hB0_zero hO_sum_D hO1_le_U1 hO3_le_U2; omega)
      (by rw [s5_list_map_s5OpDF]; change _ ≤ _ + b0.dF + 1; clear * - hO1_strict hU12_bal hO1_le_U1 hO3_le_U2; omega) with
      ⟨pl0, hpl0_m, hpl0_f, hs1_0, hs2_0, hm12, hm21⟩
    have hpl0_s0 : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 0 :=
      s5_placed_zero_of_ne pl0 0 (fun z hz => by rcases hpl0_f z hz with h | h <;> simp [h])
    obtain ⟨s1_0, hs1_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    obtain ⟨s2_0, hs2_0e⟩ : ∃ x, x = (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum := ⟨_, rfl⟩
    have htot0 : s1_0 + s2_0 = b0.dF := by
      have := s5_placed_sum_tot pl0; rw [hpl0_m, hpl0_s0, zero_add] at this; rw [hs1_0e, hs2_0e]; exact this
    obtain ⟨m1, hm1_e⟩ : ∃ x, x = (p - l₁) - (s1_0 + (P1.map S5Item.dF).sum) := ⟨_, rfl⟩
    obtain ⟨m2, hm2_e⟩ : ∃ x, x = (q - l₃) - (s2_0 + (P3.map S5Item.dF).sum) := ⟨_, rfl⟩
    have hm_sum0 : 0 + m1 + m2 = b₁ + c₁ + co.length := by
      clear * - hB0U_sum hB0_zero hO_sum_D htot0 hs1_0 hs1_0e hs2_0 hs2_0e hO1_le_U1 hO3_le_U2 hm1_e hm2_e; omega
    have hM_ec_small : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_int.sum + 5 ≤ M := by
      have hS_ge : 2 * co.length + 2 ≤ b₁ + c₁ + co.length := (hsurp.2.2.2 hYco_eq2).2
      have hco_p : 1 ≤ co.length := List.length_pos_of_ne_nil hco_ne
      have h3M : (2 * M + 1) + s5ItemsDF b_cur + (b₁ + c₁ + co.length) ≤ 3 * M := by
        clear * - hsum_f hB0_zero hpq hqt; omega
      clear * - h3M hDpos hec_sum_S hec_tot_eq hco_p hc1 hsurp hYco_eq2; omega
    have hsp := s5_originB_hub0_split_bounds (m1 := m1) (bonus := 1) hM3 hl1_bounds.1 hl1_bounds.2.2.2.2.2.2.2
      hl1_bounds.2.2.2.2.1 hc1 le_rfl b0 hb0 tail_s P1 P3 c_in co ec_p1 ec_p3 hclen hcpw hc0
      hP1l htl_deg_pw heb1_bal heb3_bal (fun _ => hP1_tk) heb_sum_tot hecp_fle hecp_1le hecp_3le hecp_str
      hecp_eq hecp_lb (fun hlt => by have := hU1_le_lt hlt; clear * - this hm1_e; omega)
      (fun hl3p _ _ => Or.inr (by
        intro x hx; by_contra hne0; have hx1 : 1 ≤ x := by clear * - hne0; omega
        have hpw_sp := List.pairwise_append.mp (by rw [List.take_append_drop]; exact hec_pw :
          List.Pairwise (· ≥ ·) (ec_int.take (2 * (l₁ - 1)) ++ ec_int.drop (2 * (l₁ - 1))))
        have hall1 : ∀ u ∈ ec_int.take (2 * (l₁ - 1)), 1 ≤ u := fun u hu => le_trans hx1 (hpw_sp.2.2 u hu x hx)
        have hsum_ge : (ec_int.take (2 * (l₁ - 1))).length + 1 ≤ ec_int.sum := by
          have hts : ec_int = ec_int.take (2 * (l₁ - 1)) ++ ec_int.drop (2 * (l₁ - 1)) := (List.take_append_drop _ _).symm
          (conv_rhs => rw [hts]); rw [List.sum_append]
          have h1 : ∀ L : List ℕ, (∀ u ∈ L, 1 ≤ u) → L.length ≤ L.sum := by
            intro L; induction L with | nil => intro _; simp | cons u us ih =>
              intro h; simp only [List.length_cons, List.sum_cons]
              have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz])); clear * - hu hr; omega
          have h2 : 1 ≤ (ec_int.drop (2 * (l₁ - 1))).sum := le_trans hx1 (List.le_sum_of_mem hx)
          have h3 := h1 _ hall1; clear * - h2 h3; omega
        have htk_l : (ec_int.take (2 * (l₁ - 1))).length = 2 * (l₁ - 1) := by
          rw [List.length_take]; clear * - hec_len hl3p hl1_bounds; omega
        clear * - hM_ec_small hsum_ge htk_l hl3p hl1_bounds; omega))
    dsimp only at hsp
    have hec_tot1 : 1 ≤ ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1.sum + ec_p3.sum := by
      rcases hc_nu3 with h4 | h3
      · clear * - h4; omega
      · have h0 : ec_int[0]'(by rw [hec_len]; clear * - hM3; omega) = (c_in[1]'(by clear * - hM3 hclen; omega)).deg - 2 := by
          dsimp only [ec_int]; rw [List.getElem_map, List.getElem_tail]
        have hm := List.le_sum_of_mem (h0 ▸ List.getElem_mem (l := ec_int) (n := 0) (by rw [hec_len]; clear * - hM3; omega))
        clear * - hm hec_tot_eq h3; omega
    have hm12' : m1 ≤ m2 + 1 := by clear * - hm12 hm1_e hm2_e hs1_0 hs1_0e hs2_0 hs2_0e hO1_le_U1 hO3_le_U2; omega
    have hm21' : m2 ≤ m1 + 1 := by clear * - hm21 hm1_e hm2_e hs1_0 hs1_0e hs2_0 hs2_0e hO1_le_U1 hO3_le_U2; omega
    rcases s5_ec_adj_m0z (na := l₁ - 1) (nb := l₃ - 1) (m1 := m1) (m2 := m2) (co_len := co.length) (c1 := c₁)
      (eb0 := b0.deg - 3) (eb1 := (P1.map (fun it : S5Item => it.deg - 2)).sum)
      (eb3 := (P3.map (fun it : S5Item => it.deg - 2)).sum)
      (ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3)
      (by clear * - hl1_bounds; omega) (by clear * - hl1_bounds; omega) (List.length_pos_of_ne_nil hco_ne) hc1
      heb_sum_tot ec_p1 ec_p3 hecp1_l hecp3_l
      (fun x hx => hec_le x (Multiset.mem_coe.mp (hecp_ms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
      (fun x hx => hec_le x (Multiset.mem_coe.mp (hecp_ms ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
      hec_tot1 (Or.inl hsp.1) hsp.2.1 (Or.inl hsp.2.2.1) hsp.2.2.2.1
      (fun _ _ => hsp.2.2.2.2.1)
      (fun _ hni => by rcases hsp.2.2.2.2.2.2.2 with h | h; exact h; exact (hni h).elim)
      (fun _ => Or.inl (by clear * - hM_ec_small hec_tot_eq hl1_bounds; omega))
      (fun _ => by
        by_cases hmid : l₁ = (M + 1) / 2
        · exact Or.inl (by clear * - hM_ec_small hec_tot_eq hmid hl1_bounds; omega)
        · exact Or.inr (by have h := hU1_le_lt (by clear * - hmid hl1_bounds; omega); clear * - h hm1_e; omega)) with
      ⟨ec_p1', ec_p3', h1l', h3l', hms_adj, he1_a, he3_a, hM1_a, hM3_a⟩
    have hecp_ms' : (ec_p1' : Multiset ℕ) + (ec_p3' : Multiset ℕ) = (ec_int : Multiset ℕ) := hms_adj.trans hecp_ms
    have hec_sum_eq' : ec_p1'.sum + ec_p3'.sum = ec_p1.sum + ec_p3.sum := by
      have h := congrArg Multiset.sum hms_adj; simpa [Multiset.sum_coe] using h
    have hec_tot_eq' : ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + ec_p1'.sum + ec_p3'.sum =
        ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) + (c_in.tail.map (fun it : S5Item => it.deg - 2)).sum := by
      dsimp only [ec_int] at hec_tot_eq; clear * - hec_tot_eq hec_sum_eq'; omega
    have hec_drop' := s5_desc_drop_le_split hec_pw h1l' h3l' hecp_ms'
    rcases s5_pack_co_balanced (Y := 2) (m0 := 0) (m1 := m1) (m2 := m2) (c1 := c₁)
      (eb0 := b0.deg - 3) (eb1 := (P1.map (fun it : S5Item => it.deg - 2)).sum)
      (eb3 := (P3.map (fun it : S5Item => it.deg - 2)).sum)
      (ec0 := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) (ec1 := ec_p1'.sum) (ec3 := ec_p3'.sum)
      hcopw (fun y hy => by have h := hco_bd y hy; clear * - h hYco_eq2; omega) le_rfl hc1 heb_sum_tot
      (by clear * - hec_sum_S hec_sum_eq' hm_sum0; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hm12', hm21',
          by have := (hsurp.2.2.2 hYco_eq2).2; clear * - this hm_sum0 hm12' hm21'; omega,
          by simpa only [add_zero] using he1_a,
          by simpa only [add_zero] using he3_a,
          by simpa only [add_zero] using hM1_a,
          by simpa only [add_zero] using hM3_a,
          Or.inl hsp.2.2.2.2.1, hsp.2.2.2.2.2.1⟩))))))) with
      ⟨C0, C1, C2, hCms, hS0, hS1, hS2, hk2, hk1, he1, he3, hM1, hM3_ok⟩
    exact s5_originB_finish_bal hM3 (by clear * - hl1_bounds; omega) (by clear * - hl1_bounds; omega)
      hl1_bounds.2.2.2.2.2.2.2 hMt hl1_bounds.2.1 hl1_bounds.2.2.2.2.2.2.1 hc1 hYco2 b_cur c_in co
      hblen hclen hb_all hc_all hcpw hc0 hcopw hco_bd hsum1 hsum2 hsum_f b0 P1 P3 hP1l hP3l
      (by rw [hP_ms]; exact hb_cons_ms) hb0 pl0 pl1 pl3 hpl0_m
      (by simp [pl1, List.map_map, Function.comp_def]) (by simp [pl3, List.map_map, Function.comp_def])
      (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
      (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inr rfl)
      (s0 := 0) (s1 := s1_0 + (P1.map S5Item.dF).sum) (s2 := s2_0 + (P3.map S5Item.dF).sum)
      (by rw [hpl0_s0, hpl1_s0, hpl3_s0])
      (by rw [hs1_0e, hpl1_s1, hpl3_s1, add_zero])
      (by rw [hs2_0e, hpl1_s2, hpl3_s2, add_zero])
      (Nat.zero_le _) (by clear * - hs1_0 hs1_0e hO1_le_U1; omega) (by clear * - hs2_0 hs2_0e hO3_le_U2; omega)
      hec_tot_eq' hec_drop'.1 hec_drop'.2 C0 C1 C2 hCms
      (by rw [hB0_zero]; simpa using hS0) (by rw [← hm1_e]; exact hS1) (by rw [← hm2_e]; exact hS2)
      hk2 hk1 (by rw [hB0_zero, ← hm1_e]; simpa using he1) (by rw [hB0_zero, ← hm2_e]; simpa using he3)
      (by rw [hB0_zero, ← hm1_e]; simpa using hM1) (by rw [hB0_zero, ← hm2_e]; simpa using hM3_ok) hd
  · exact s5_originB_hub0_dom_gt hM3 hp2 hpq hq3 hqt hMt hc1 hY2 hYco2 hYco_le
      b_cur c_in co hblen hclen hb_all hc_all hcpw hc_ge_Y hc0 hcopw hco_ne hco_bd
      hsum1 hsum2 hsum_f hDpos hops_bd hDmax_eq hDmax1 hDmax_Yco h2Dmax_S hsurp.2.1 hsurp.2.2.2
      hpack3 hl1_bounds hB0U_sum hU2_le hU1_le_lt hU1_le b0 hb0 hb0_mem tail_s P1 P3 hb_cons_ms
      htl_deg_pw hP1l hP3l hP_ms heb1_bal heb3_bal hO1_strict hO3_bal hP1_tk ec_p1 ec_p3 hecp1_l
      hecp3_l hecp_ms hecp_fle hecp_1le hecp_3le hecp_str hecp_eq hecp_lb hec_drop hec_tot_eq
      hec_sum_S heb_sum_tot hO_sum_D hS_MY_lb hO3_and_r1 hB0_zero hd

private lemma s5_originB_D0 {d M p q t b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMpq : M ≤ p + q - 2) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = []) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hc_ge_Y : ∀ z ∈ c_in, (c_in[M - 1]'(by omega)).deg ≤ z.deg)
    (hcopw : List.Pairwise (· ≥ ·) co)
    (hco_bd : ∀ y ∈ co, 2 ≤ y ∧ y ≤ (c_in[M - 1]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁ + co.length)
    (hops_bd : ∀ it ∈ b_cur, ∀ op ∈ it.ops,
      1 ≤ s5OpDF op ∧ s5OpDF op ≤ max 1 ((c_in[M - 1]'(by omega)).deg - 1))
    (hD0 : s5ItemsDF b_cur = 0)
    (hd : d = p + q + t + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_ops0 : ∀ it ∈ b_cur, it.ops = [] := fun it hit => by
    cases ho : it.ops with
    | nil => rfl
    | cons op _ =>
      have h1 := (hops_bd it hit op (by rw [ho]; simp)).1
      have h2 : s5OpDF op ≤ it.dF := by simp [S5Item.dF, s5OpsDF, ho]
      have h3 : it.dF ≤ s5ItemsDF b_cur := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit)
      omega
  have hds0 : s5ItemsDS b_cur = 0 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = []) → s5ItemsDS L = 0 := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hru := ih (fun z hz => h z (by simp [hz]))
        rw [s5ItemsDS, List.map_cons, List.sum_cons, ← s5ItemsDS, hru, add_zero]
        simp [S5Item.ds, s5OpsDS, h u (by simp)]
    exact haux b_cur hb_ops0
  have hbe0 : s5ItemsBExt b_cur = 0 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = []) → s5ItemsBExt L = 0 := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hru := ih (fun z hz => h z (by simp [hz]))
        rw [s5ItemsBExt, List.map_cons, List.sum_cons, ← s5ItemsBExt, hru, add_zero]
        simp [S5Item.bExt, s5OpsBExt, h u (by simp)]
    exact haux b_cur hb_ops0
  have hce0 : s5ItemsCExt b_cur = 0 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = []) → s5ItemsCExt L = 0 := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hru := ih (fun z hz => h z (by simp [hz]))
        rw [s5ItemsCExt, List.map_cons, List.sum_cons, ← s5ItemsCExt, hru, add_zero]
        simp [S5Item.cExt, s5OpsCExt, h u (by simp)]
    exact haux b_cur hb_ops0
  have hce_c0 : s5ItemsCExt c_in = 0 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = []) → s5ItemsCExt L = 0 := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hru := ih (fun z hz => h z (by simp [hz]))
        rw [s5ItemsCExt, List.map_cons, List.sum_cons, ← s5ItemsCExt, hru, add_zero]
        simp [S5Item.cExt, s5OpsCExt, h u (by simp)]
    exact haux c_in (fun z hz => (hc_all z hz).2)
  have hbe_c0 : s5ItemsBExt c_in = 0 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = []) → s5ItemsBExt L = 0 := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hru := ih (fun z hz => h z (by simp [hz]))
        rw [s5ItemsBExt, List.map_cons, List.sum_cons, ← s5ItemsBExt, hru, add_zero]
        simp [S5Item.bExt, s5OpsBExt, h u (by simp)]
    exact haux c_in (fun z hz => (hc_all z hz).2)
  have hcons : ∀ (L : List S5Item) (h : 0 < L.length), L = (L[0]'h) :: L.tail := fun L h => by
    cases L with | nil => simp at h | cons _ _ => rfl
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := hcons b_cur (by omega)
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := hcons c_in (by omega)
  let eb_int := b_cur.tail.map (fun it : S5Item => it.deg - 2)
  let ec_int := c_in.tail.map (fun it : S5Item => it.deg - 2)
  have hms_b : s5ItemsWMs b_cur =
      (3 + ((b_cur[0]'(by omega)).deg - 3)) ::ₘ (eb_int.map (· + 2) : Multiset ℕ) := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = [] ∧ 2 ≤ it.deg) →
        s5ItemsWMs L = ((L.map (fun it : S5Item => it.deg - 2)).map (· + 2) : Multiset ℕ) := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz]))
        dsimp only [s5ItemsWMs]; simp only [List.map_cons, ← Multiset.cons_coe]
        rw [show (us.map (fun it => it.deg + it.dbw) : Multiset ℕ) = _ from hr]
        congr 1; rw [S5Item.dbw, hu.1]; simp only [s5OpsDBW, add_zero]; clear * - hu; omega
    have hu0 := hb_ops0 _ (List.getElem_mem (n := 0) (by omega))
    have htl := haux b_cur.tail (fun z hz => ⟨hb_ops0 z (List.mem_of_mem_tail hz), (hb_all z (List.mem_of_mem_tail hz)).1⟩)
    (conv_lhs => rw [hb_cons])
    dsimp only [s5ItemsWMs, eb_int]; simp only [List.map_cons, ← Multiset.cons_coe]
    rw [show (b_cur.tail.map (fun it => it.deg + it.dbw) : Multiset ℕ) = _ from htl]
    congr 1; rw [S5Item.dbw, hu0]; simp only [s5OpsDBW, add_zero]; clear * - hb0; omega
  have hms_c : s5ItemsCMs c_in =
      (3 + ((c_in[0]'(by omega)).deg - 3)) ::ₘ (ec_int.map (· + 2) : Multiset ℕ) := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.ops = [] ∧ 2 ≤ it.deg) →
        s5ItemsCMs L = ((L.map (fun it : S5Item => it.deg - 2)).map (· + 2) : Multiset ℕ) := by
      intro L; induction L with | nil => intro _; rfl | cons u us ih =>
        intro h; have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz]))
        dsimp only [s5ItemsCMs]; simp only [List.map_cons, ← Multiset.cons_coe]
        rw [show (us.map (fun it => it.deg + it.dbc) : Multiset ℕ) = _ from hr]
        congr 1; rw [S5Item.dbc, hu.1]; simp only [s5OpsDBC, add_zero]; clear * - hu; omega
    have hu0 := (hc_all _ (List.getElem_mem (n := 0) (by omega))).2
    have htl := haux c_in.tail (fun z hz => ⟨(hc_all z (List.mem_of_mem_tail hz)).2, (hc_all z (List.mem_of_mem_tail hz)).1.1⟩)
    (conv_lhs => rw [hc_cons])
    dsimp only [s5ItemsCMs, ec_int]; simp only [List.map_cons, ← Multiset.cons_coe]
    rw [show (c_in.tail.map (fun it => it.deg + it.dbc) : Multiset ℕ) = _ from htl]
    congr 1; rw [S5Item.dbc, hu0]; simp only [s5OpsDBC, add_zero]; clear * - hc0; omega
  have heb_sum : ((b_cur[0]'(by omega)).deg - 3) + eb_int.sum = co.length + c₁ := by
    have haux : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg) →
        (L.map (fun it : S5Item => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
      intro L; induction L with | nil => intro _; simp | cons u us ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := h u (by simp); have := ih (fun z hz => h z (by simp [hz])); omega
    have htl := haux b_cur.tail (fun z hz => (hb_all z (List.mem_of_mem_tail hz)).1)
    have hsum_sp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      (conv_lhs => rw [hb_cons]); simp
    have htllen : b_cur.tail.length = M - 1 := by simp [hblen]
    dsimp only [eb_int]; clear * - htl hsum_sp htllen hsum1 hb0 hM3; omega
  have hec_sum : ((c_in[0]'(by omega)).deg - 3) + ec_int.sum + c₁ + co.sum = (t + p + q) - (2 * M + 1) := by
    have haux : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg) →
        (L.map (fun it : S5Item => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
      intro L; induction L with | nil => intro _; simp | cons u us ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := h u (by simp); have := ih (fun z hz => h z (by simp [hz])); omega
    have htl := haux c_in.tail (fun z hz => (hc_all z (List.mem_of_mem_tail hz)).1.1)
    have hsum_sp : (c_in.map S5Item.deg).sum = (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      (conv_lhs => rw [hc_cons]); simp
    have htllen : c_in.tail.length = M - 1 := by simp [hclen]
    dsimp only [ec_int]; clear * - htl hsum_sp htllen hsum1 hsum2 hsum_f hD0 hc0 hM3; omega
  have hbpw_tl : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b_cur.tail := by
    cases b_cur with | nil => simp | cons _ _ => exact (List.pairwise_cons.mp hbpw).2
  have hcpw_tl : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in.tail := by
    cases c_in with | nil => simp | cons _ _ => exact (List.pairwise_cons.mp hcpw).2
  rcases s3_thetaWB_s0 (d := d) hM3 hp2 hpq hq3 hqt hc1 (by intro h; clear * - h hMpq hp2 hq3; omega)
    (eb_int := eb_int) (ec_int := ec_int) (co := co)
    (by simp [eb_int, hblen]) (by simp [ec_int, hclen])
    (List.pairwise_map.mpr (hbpw_tl.imp (fun h => by omega)))
    (List.pairwise_map.mpr (hcpw_tl.imp (fun h => by omega)))
    hcopw
    (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      have hle : z.deg ≤ (b_cur[0]'(by omega)).deg := by
        rw [hb_cons] at hbpw; exact (List.pairwise_cons.mp hbpw).1 z hz
      clear * - hle hb0; omega)
    (fun y hy => by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hle : z.deg ≤ (c_in[0]'(by omega)).deg := by
        rw [hc_cons] at hcpw; exact (List.pairwise_cons.mp hcpw).1 z hz
      clear * - hle hc0; omega)
    (fun y hy => (hco_bd y hy).1)
    (fun y hy => by
      have h1 := (hco_bd y hy).2
      have h2 := hc_ge_Y (c_in[0]'(by omega)) (List.getElem_mem (by omega))
      clear * - h1 h2 hc0; omega)
    (fun y hy z hz => by
      rcases List.mem_map.mp hz with ⟨it, hit, rfl⟩
      have h1 := (hco_bd y hy).2; have hle := hc_ge_Y it (List.mem_of_mem_tail hit)
      have h2 := (hc_all it (List.mem_of_mem_tail hit)).1.1; clear * - h1 hle h2; omega)
    heb_sum hec_sum (by clear * - hsum_f hD0; omega) (by clear * - hd hds0; omega) with
    ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  have hb1_eq : (t + p + q) - (2 * M + 1) - co.length - c₁ = b₁ := by clear * - hsum_f hD0; omega
  rw [hds0, hbe0, hce0, hbe_c0, hce_c0, hms_b, hms_c]
  simp only [add_zero]
  rw [hb1_eq] at hy
  exact ⟨x, y, z, hx, hy, hz, hxyz, htr⟩

private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)

private noncomputable instance instDecEqS5Item : DecidableEq S5Item :=
  Classical.decEq S5Item

private def stage1Step (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ :=
  if acc.2.2 > 0 then (acc.1, acc.2.1, acc.2.2 + 1)
  else if acc.2.1 = 0 then (acc.1, 0, 1)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0)
    | _ => (acc.1, acc.2.1, 1)

private lemma stage1Step_foldl_stopped (L : List ℕ) (b : List (ℕ × ℕ)) (sr r : ℕ) (hr : 0 < r) :
    L.foldl stage1Step (b, sr, r) = (b, sr, r + L.length) := by
  induction L generalizing r with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, stage1Step, show r > 0 by omega, if_pos, List.length_cons]
    rw [ih (r + 1) (by omega)]; congr 1; congr 1; omega

private lemma s5InsertDesc_map_eq_takeWhile_dropWhile (item : ℕ × List (ℕ × ℕ))
    (L : List (ℕ × List (ℕ × ℕ))) :
    let nw : ℕ × ℕ := (item.1, attDF item.2)
    let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
    (s5InsertDesc item L).map (fun r => (r.1, attDF r.2)) =
      (L.map (fun r => (r.1, attDF r.2))).takeWhile pr ++ nw :: (L.map (fun r => (r.1, attDF r.2))).dropWhile pr := by
  intro nw pr
  induction L with
  | nil => simp [s5InsertDesc, nw]
  | cons hd tl ih =>
    simp only [s5InsertDesc, List.map_cons]
    by_cases h : item.1 > hd.1 ∨ (item.1 = hd.1 ∧ attDF item.2 ≤ attDF hd.2)
    · rw [if_pos h]
      have hpr : pr (hd.1, attDF hd.2) = false := by
        dsimp only [pr, nw]; rw [decide_eq_false_iff_not]; omega
      simp [hpr, nw]
    · rw [if_neg h]
      have hpr : pr (hd.1, attDF hd.2) = true := by
        dsimp only [pr, nw]; rw [decide_eq_true_eq]; omega
      simp only [List.map_cons, List.takeWhile_cons, List.dropWhile_cons, hpr, ite_true, List.cons_append]
      exact congrArg ((hd.1, attDF hd.2) :: ·) ih

private lemma s5_attach_first_loop_sim :
    ∀ (n : ℕ) {M c₁ Y_top c_in_sum : ℕ}
      (b_cur : List (ℕ × List (ℕ × ℕ))) (co : List ℕ) (b₁ sr : ℕ),
      co.length = n → 3 ≤ M → 1 ≤ c₁ →
      b_cur.length = M →
      List.Pairwise s5LexStage1 b_cur →
      (∀ it ∈ b_cur, 2 ≤ it.1 ∧ attValid it.2) →
      (∀ hne : b_cur ≠ [], 3 ≤ (b_cur.head hne).1) →
      List.Pairwise (· ≥ ·) co →
      (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_top) →
      M * Y_top ≤ c_in_sum →
      (b_cur.map Prod.fst).sum = (2 * M + 1) + sr + co.length + c₁ →
      (b_cur.map Prod.fst).sum + b₁ = c_in_sum + co.sum + c₁ →
      (∀ hne : b_cur ≠ [], (b_cur.head hne).1 ≤ Y_top ∨ sr + 3 ≤ M + b₁) →
      sr + 3 ≤ M + co.length + c₁ →
      (Y_top ≤ 3 → sr + 3 ≤ M + b₁) →
      (∀ it ∈ b_cur, ∀ p ∈ it.2,
        p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr = 0 ∨
          ((∀ z ∈ b_cur, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_cur, z.1 ≤ 3)))) →
      (∀ it ∈ b_cur, it.1 = 2 → attDF it.2 = 0 ∨
        ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_cur.map (fun z => attDF z.2)).sum + (p.1 - p.2)) →
      ∃ (b_fin : List (ℕ × List (ℕ × ℕ))) (co_fin : List ℕ) (b₁_fin sr_fin : ℕ),
        b_fin.length = M ∧
        List.Pairwise s5LexStage1 b_fin ∧
        (∀ it ∈ b_fin, 2 ≤ it.1 ∧ attValid it.2) ∧
        (∀ hne : b_fin ≠ [], 3 ≤ (b_fin.head hne).1) ∧
        List.Pairwise (· ≥ ·) co_fin ∧
        (∀ y ∈ co_fin, 2 ≤ y ∧ y ≤ Y_top) ∧
        (b_fin.map Prod.fst).sum = (2 * M + 1) + sr_fin + co_fin.length + c₁ ∧
        (b_fin.map Prod.fst).sum + b₁_fin = c_in_sum + co_fin.sum + c₁ ∧
        (b_fin.map (fun it => it.1 + attB it.2) : Multiset ℕ) =
          (b_cur.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
        b₁_fin + (b_fin.map (fun it => attB1 it.2)).sum =
          b₁ + (b_cur.map (fun it => attB1 it.2)).sum ∧
        sr_fin + (b_fin.map (fun it => attS it.2)).sum =
          sr + (b_cur.map (fun it => attS it.2)).sum ∧
        (co_fin : Multiset ℕ) + (b_fin.map (fun it => attC it.2)).sum =
          (co : Multiset ℕ) + (b_cur.map (fun it => attC it.2)).sum ∧
        (∀ hne : b_fin ≠ [], (b_fin.head hne).1 ≤ Y_top ∨ sr_fin + 3 ≤ M + b₁_fin) ∧
        sr_fin + 3 ≤ M + co_fin.length + c₁ ∧
        (Y_top ≤ 3 → sr_fin + 3 ≤ M + b₁_fin) ∧
        (∀ it ∈ b_fin, ∀ p ∈ it.2,
          p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr_fin = 0 ∨
            ((∀ z ∈ b_fin, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_fin, z.1 ≤ 3)))) ∧
        (∀ it ∈ b_fin, it.1 = 2 → attDF it.2 = 0 ∨
          ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_fin.map (fun z => attDF z.2)).sum + (p.1 - p.2)) ∧
        co_fin.length ≤ co.length ∧
        (1 ≤ b₁ → 1 ≤ b₁_fin) ∧
        (co_fin = [] ∨ sr_fin = 0 ∨
          ∀ hne : b_fin ≠ [],
            (b_fin.head hne).1 = 3 ∨
            ((b_fin.head hne).1 = 4 ∧ (∀ z ∈ b_fin.tail, z.1 ≤ 3) ∧
              0 < attDF (b_fin.head hne).2 ∧
              (∀ z ∈ b_fin.tail, z.1 = 3 → attDF z.2 ≤ attDF (b_fin.head hne).2))) ∧
        co.foldl stage1Step (b_cur.map (fun r => (r.1, attDF r.2)), sr, 0) =
          (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length) := by
  intro n; induction n with
  | zero =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr hlen _ _ hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, le_rfl, id, Or.inl rfl, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv
    cases co with
    | nil => simp at hlen
    | cons y co_tl =>
      by_cases hsr0 : sr = 0
      · subst hsr0
        have hfold : (y :: co_tl).foldl stage1Step (b_cur.map (fun r => (r.1, attDF r.2)), 0, 0) =
            (b_cur.map (fun r => (r.1, attDF r.2)), 0, (y :: co_tl).length) := by
          simp only [List.foldl_cons, stage1Step, Nat.not_lt_zero, ite_false, ite_true]
          rw [stage1Step_foldl_stopped co_tl _ 0 1 (Nat.zero_lt_one)]; simp [Nat.add_comm]
        exact ⟨b_cur, y :: co_tl, b₁, 0, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, le_rfl, id,
          Or.inr (Or.inl rfl), hfold⟩
      · cases b_cur with
        | nil => simp at hb_len; omega
        | cons it0 b_tl =>
          cases b_tl with
          | nil => simp at hb_len; omega
          | cons it1 b_tl2 =>
            have h0_ge3 : 3 ≤ it0.1 := hb0 (by simp)
            have hall_iff : ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true ↔
                ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2 := by
              rw [List.all_eq_true]; constructor
              · intro h z hz h3; exact of_decide_eq_true (h (z.1, attDF z.2) (List.mem_map_of_mem hz)) h3
              · intro h w hw; rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
                exact decide_eq_true (h z hz)
            by_cases hstop34 : it0.1 = 3 ∨
                (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                  ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)
            · have hstop_b : it0.1 = 3 ∨
                  (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                    ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                      (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true) := by
                rcases hstop34 with h3 | ⟨h4, h13, hpos, hdom⟩
                · exact Or.inl h3
                · exact Or.inr ⟨h4, h13, hpos, hall_iff.mpr hdom⟩
              have hfold : (y :: co_tl).foldl stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) =
                  (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, (y :: co_tl).length) := by
                simp only [List.foldl_cons, stage1Step, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_pos (by simpa only [List.map_cons] using hstop_b)]
                rw [stage1Step_foldl_stopped co_tl _ sr 1 (Nat.zero_lt_one)]
                simp [Nat.add_comm]
              refine ⟨it0 :: it1 :: b_tl2, y :: co_tl, b₁, sr, hb_len, hbpw, hb_all, hb0,
                hcopw, hco_bd, hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv,
                hdeg2_inv, le_rfl, id, Or.inr (Or.inr fun _ => ?_), hfold⟩
              rcases hstop34 with h3 | ⟨h4, h13, hpos, hdom⟩
              · exact Or.inl h3
              · refine Or.inr ⟨h4, fun z hz => ?_, hpos, hdom⟩
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact h13
                · have := ((List.pairwise_cons.mp (List.pairwise_cons.mp hbpw).2).1 z hzr)
                  dsimp only [s5LexStage1] at this; omega
            · have hstop_nb : ¬ (it0.1 = 3 ∨
                  (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                    ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                      (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true)) := by
                intro h; apply hstop34
                rcases h with h3 | ⟨h4, h13, hpos, hdom⟩
                · exact Or.inl h3
                · exact Or.inr ⟨h4, h13, hpos, hall_iff.mp hdom⟩
              have h0_ge4 : 4 ≤ it0.1 := by have : it0.1 ≠ 3 := fun h => hstop34 (Or.inl h); omega
              have hpw_tl : List.Pairwise s5LexStage1 (it1 :: b_tl2) := (List.pairwise_cons.mp hbpw).2
              have h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1 := fun z hz => by
                have := (List.pairwise_cons.mp hbpw).1 z hz; dsimp only [s5LexStage1] at this; omega
              have h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1 := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact le_rfl
                · have := (List.pairwise_cons.mp hpw_tl).1 z hzr; dsimp only [s5LexStage1] at this; omega
              have hy_bd : 2 ≤ y ∧ y ≤ Y_top := hco_bd y (by simp)
              have hco_tl_bd : ∀ z ∈ co_tl, 2 ≤ z ∧ z ≤ Y_top := fun z hz => hco_bd z (by simp [hz])
              have hco_tl_sum : 2 * co_tl.length ≤ co_tl.sum := by
                have haux : ∀ L : List ℕ, (∀ z ∈ L, 2 ≤ z) → 2 * L.length ≤ L.sum := by
                  intro L; induction L with | nil => intro _; simp | cons a r ihr =>
                    intro ha; simp only [List.length_cons, List.sum_cons]
                    have := ha a (by simp); have := ihr (fun z hz => ha z (by simp [hz])); omega
                exact haux co_tl (fun z hz => (hco_tl_bd z hz).1)
              rcases s5_stage1_stop4_props hM3 hc1 hb_len hbpw hb_all h0_ge4 y co_tl b₁ sr
                hy_bd hco_tl_sum hcin (by simpa using hsum1) (by simpa using hsum2)
                (hinv (by simp)) (by clear * - hsr0; omega) with ⟨hit1_eq2_sr, hmk_pos, hk1, hneed_b1, hlt_b1⟩
              let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
              let k := min sr (min (y - 1) max_k)
              have hky : k ≤ y - 1 := by dsimp only [k]; omega
              have hksr : k ≤ sr := by dsimp only [k]; omega
              have hkmk : k ≤ max_k := by dsimp only [k]; omega
              let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
              let b_next := s5InsertDesc it0' (it1 :: b_tl2)
              rcases s5InsertDesc_props it0' (it1 :: b_tl2) hpw_tl with ⟨hbn_len, hbn_ms, hbn_pw⟩
              change b_next.length = _ at hbn_len
              have hit0'_ge2 : 2 ≤ it0'.1 := by
                dsimp only [it0', max_k] at hkmk ⊢; split_ifs at hkmk <;> omega
              have hit0'_att : attValid it0'.2 := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact ⟨hk1, hky⟩
                · exact (hb_all it0 (by simp)).2 q hqr
              have hbn_all : ∀ it ∈ b_next, 2 ≤ it.1 ∧ attValid it.2 := fun it hit => by
                have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
                rw [hbn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | htl
                · exact ⟨hit0'_ge2, hit0'_att⟩
                · exact hb_all it (by simp [Multiset.mem_coe.mp htl])
              have hbn_head : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).1 := fun hne => by
                have hmem1 : it1 ∈ b_next := Multiset.mem_coe.mp (by rw [hbn_ms]; simp)
                have hmem0 : it0' ∈ b_next := Multiset.mem_coe.mp (by rw [hbn_ms]; simp)
                have hhd_ge : ∀ z ∈ b_next, (b_next.head hne).1 ≥ z.1 := fun z hz => by
                  rcases list_head_rel_of_pairwise hbn_pw hne hz with rfl | hrel
                  · exact le_rfl
                  · dsimp only [s5LexStage1, b_next] at hrel ⊢; rcases hrel with hgt | ⟨heq, _⟩ <;> omega
                by_cases h13 : 3 ≤ it1.1
                · have := hhd_ge it1 hmem1; omega
                · have h12 : it1.1 = 2 := by have := (hb_all it1 (by simp)).1; omega
                  have := hhd_ge it0' hmem0
                  dsimp only [max_k] at hkmk; rw [if_pos (Or.inr h12)] at hkmk
                  dsimp only [it0'] at this; omega
              have hsum_map : (b_next.map Prod.fst).sum + (k + 1) =
                  ((it0 :: it1 :: b_tl2).map Prod.fst).sum := by
                have h1 : (b_next.map Prod.fst : Multiset ℕ) =
                    it0'.1 ::ₘ ((it1 :: b_tl2).map Prod.fst : Multiset ℕ) := by
                  rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
                have h2 := congrArg Multiset.sum h1
                simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
                dsimp only [it0'] at h2 hit0'_ge2; omega
              have hsum1' : (b_next.map Prod.fst).sum = (2 * M + 1) + (sr - k) + co_tl.length + c₁ := by
                simp only [List.length_cons] at hsum1; clear * - hsum1 hsum_map hksr hk1; omega
              have hsum2' : (b_next.map Prod.fst).sum + (b₁ - (y - 1 - k)) = c_in_sum + co_tl.sum + c₁ := by
                simp only [List.sum_cons] at hsum2; clear * - hsum2 hsum_map hky hk1 hneed_b1; omega
              have hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1 := fun hne => by
                have hm : b_next.head hne ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr (List.head_mem hne)
                rw [hbn_ms] at hm; rcases Multiset.mem_cons.mp hm with heq | htl
                · rw [heq]; dsimp only [it0']; omega
                · exact h0_dom _ (Multiset.mem_coe.mp htl)
              have hinv' := s5_attach_first_step_inv hM3 hy_bd hk1 hksr hneed_b1 hit1_eq2_sr
                h1_dom hhd_le0 (hinv (by simp)) rfl hbn_ms
              have hsrc' : (sr - k) + 3 ≤ M + co_tl.length + c₁ := by
                simp only [List.length_cons] at hsrc; clear * - hsrc hk1 hksr; omega
              have hY3' : Y_top ≤ 3 → (sr - k) + 3 ≤ M + (b₁ - (y - 1 - k)) := fun hY3le => by
                have h0 := hY3 hY3le; clear * - h0 hY3le hy_bd hk1 hksr hky hneed_b1; omega
              have hatt_inv' := s5_attach_first_step_att h0_ge4 hy_bd.2 h0_dom h1_dom rfl hbn_ms hatt_inv
              have hdeg2_inv' := s5_attach_first_step_deg2 h0_ge4 hbpw h0_dom hstop34 hkmk hbn_ms hdeg2_inv
              rcases ih b_next co_tl (b₁ - (y - 1 - k)) (sr - k) (by simp at hlen; omega)
                hM3 hc1 (by simp at hb_len hbn_len; omega) hbn_pw hbn_all hbn_head
                (List.pairwise_cons.mp hcopw).2 hco_tl_bd hcin hsum1' hsum2' hinv'
                hsrc' hY3' hatt_inv' hdeg2_inv' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                 hf_cl, hf_b1pos, hf_term, hf_fold⟩
              rcases s5_attach_first_step_ms it0 (it1 :: b_tl2) y k co_tl b_next
                  (by dsimp only [it0'] at hit0'_ge2; omega) hbn_ms with
                ⟨hms_b, hms_b1, hms_s, hms_c⟩
              have hstep_eq : stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) y =
                  (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0) := by
                have h_att : attDF it0'.2 = attDF it0.2 + (y - k) := by
                  simp only [it0', attDF, List.map_cons, List.sum_cons]; omega
                have hins := s5InsertDesc_map_eq_takeWhile_dropWhile it0' (it1 :: b_tl2)
                simp only [stage1Step, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_neg (by simpa only [List.map_cons] using hstop_nb)]
                change (((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).takeWhile _ ++
                    (it0.1 - (k + 1), attDF it0.2 + (y - k)) :: ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).dropWhile _,
                  sr - k, 0) = (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0)
                congr 1; dsimp only [b_next]; rw [hins, ← h_att]
              have hfold : (y :: co_tl).foldl stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) =
                  (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length) := by
                rw [List.foldl_cons, hstep_eq]; exact hf_fold
              exact ⟨b_fin, co_fin, b₁_fin, sr_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                hf_s1, hf_s2, hf_b.trans hms_b,
                by clear * - hf_b1 hms_b1 hneed_b1; omega,
                by clear * - hf_s hms_s hksr; omega,
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                le_trans hf_cl (Nat.le_succ _), fun hb1 => hf_b1pos (Nat.sub_pos_of_lt (hlt_b1 hb1)), hf_term, hfold⟩

private def s5S1ToItem (it : ℕ × List (ℕ × ℕ)) : S5Item :=
  ⟨it.1, it.2.map (fun p => S5Op.partC p.1 p.2)⟩

private lemma s5S1ToItem_props (it : ℕ × List (ℕ × ℕ)) :
    (s5S1ToItem it).deg = it.1 ∧
    ((s5S1ToItem it).ops = [] ↔ it.2 = []) ∧
    ((s5S1ToItem it).valid true ↔ 2 ≤ it.1 ∧ attValid it.2) ∧
    (s5S1ToItem it).dF = attDF it.2 ∧
    (s5S1ToItem it).ds = attS it.2 ∧
    (s5S1ToItem it).dbw = attB it.2 ∧
    (s5S1ToItem it).dbc = 0 ∧
    (s5S1ToItem it).bExt = Multiset.replicate (attB1 it.2) 1 ∧
    (s5S1ToItem it).cExt = attC it.2 := by
  have hops : ∀ L : List (ℕ × ℕ),
      (s5OpsValid true (L.map (fun p => S5Op.partC p.1 p.2)) ↔ attValid L) ∧
      s5OpsDF (L.map (fun p => S5Op.partC p.1 p.2)) = attDF L ∧
      s5OpsDS (L.map (fun p => S5Op.partC p.1 p.2)) = attS L ∧
      s5OpsDBW (L.map (fun p => S5Op.partC p.1 p.2)) = attB L ∧
      s5OpsDBC (L.map (fun p => S5Op.partC p.1 p.2)) = 0 ∧
      s5OpsBExt (L.map (fun p => S5Op.partC p.1 p.2)) = Multiset.replicate (attB1 L) 1 ∧
      s5OpsCExt (L.map (fun p => S5Op.partC p.1 p.2)) = attC L := by
    intro L; induction L with
    | nil => simp [s5OpsValid, attValid, s5OpsDF, attDF, s5OpsDS, attS, s5OpsDBW, attB,
        s5OpsDBC, s5OpsBExt, attB1, s5OpsCExt, attC]
    | cons a r ih =>
      rcases ih with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, s5OpsValid, S5Op.isW, s5OpValid, true_and, hval, attValid,
          List.mem_cons, forall_eq_or_imp]
      · simp only [List.map_cons, s5OpsDF, s5OpDF, hdf, attDF, List.sum_cons]
      · simp only [List.map_cons, s5OpsDS, s5OpDS, hds, attS, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBW, s5OpDBW, hdbw, attB, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBC, s5OpDBC, hdbc, zero_add]
      · simp only [List.map_cons, s5OpsBExt, s5OpBExt, hbext, attB1, List.sum_cons, Multiset.replicate_add]
      · simp only [List.map_cons, s5OpsCExt, s5OpCExt, hcext, attC, Multiset.singleton_add]; rfl
  rcases hops it.2 with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext⟩
  exact ⟨rfl, by simp [s5S1ToItem], by simp only [S5Item.valid, s5S1ToItem, hval], hdf, hds, hdbw, hdbc, hbext, hcext⟩

private lemma s5S1ToItems_agg (L : List (ℕ × List (ℕ × ℕ))) :
    (L.map s5S1ToItem).length = L.length ∧
    ((L.map s5S1ToItem).map S5Item.deg) = L.map Prod.fst ∧
    s5ItemsDF (L.map s5S1ToItem) = (L.map (fun it => attDF it.2)).sum ∧
    s5ItemsDS (L.map s5S1ToItem) = (L.map (fun it => attS it.2)).sum ∧
    s5ItemsWMs (L.map s5S1ToItem) = (L.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    s5ItemsBExt (L.map s5S1ToItem) = Multiset.replicate ((L.map (fun it => attB1 it.2)).sum) 1 ∧
    s5ItemsCExt (L.map s5S1ToItem) = (L.map (fun it => attC it.2)).sum := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih with ⟨hlen, hdeg, hdf, hds, hwms, hbext, hcext⟩
    rcases s5S1ToItem_props a with ⟨ha_deg, _, _, ha_df, ha_ds, ha_dbw, _, ha_bext, ha_cext⟩
    refine ⟨by simp [hlen], by simp [ha_deg, hdeg], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, s5ItemsDF, List.sum_cons, ha_df]; dsimp only [s5ItemsDF] at hdf; rw [hdf]
    · simp only [List.map_cons, s5ItemsDS, List.sum_cons, ha_ds]; dsimp only [s5ItemsDS] at hds; rw [hds]
    · simp only [List.map_cons, s5ItemsWMs, ha_deg, ha_dbw, ← Multiset.cons_coe]; dsimp only [s5ItemsWMs] at hwms; rw [hwms]
    · simp only [List.map_cons, s5ItemsBExt, List.sum_cons, ha_bext, Multiset.replicate_add]; dsimp only [s5ItemsBExt] at hbext; rw [hbext]
    · simp only [List.map_cons, s5ItemsCExt, List.sum_cons, ha_cext]; dsimp only [s5ItemsCExt] at hcext; rw [hcext]

private lemma s5SortItems_agg_and_u0 (L : List S5Item) (hne : L ≠ [])
    (hdeg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    let Ls := s5SortItems L
    let d0 := (L.head hne).deg
    Ls.length = L.length ∧
    (Ls : Multiset S5Item) = (L : Multiset S5Item) ∧
    List.Pairwise s5LexItems Ls ∧
    (Ls.map S5Item.deg).sum = (L.map S5Item.deg).sum ∧
    s5ItemsDF Ls = s5ItemsDF L ∧
    s5ItemsDS Ls = s5ItemsDS L ∧
    s5ItemsWMs Ls = s5ItemsWMs L ∧
    s5ItemsCMs Ls = s5ItemsCMs L ∧
    s5ItemsBExt Ls = s5ItemsBExt L ∧
    s5ItemsCExt Ls = s5ItemsCExt L ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).deg = d0 ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).dF =
      (L.map (fun it => (it.deg, it.dF))).foldl (fun m x => if x.1 = d0 then max m x.2 else m) 0 := by
  rcases s5SortItems_props L with ⟨hlen, hms, _⟩
  have hlex := s5SortItems_lex_pw L
  have hpos : 0 < (s5SortItems L).length := by rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hms_sum : ∀ f : S5Item → ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hms_map : ∀ f : S5Item → ℕ, ((s5SortItems L).map f : Multiset ℕ) = (L.map f : Multiset ℕ) := fun f => by
    have := congrArg (fun m : Multiset S5Item => m.map f) hms; simpa using this
  have hms_sumM : ∀ f : S5Item → Multiset ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hmem_L : ∀ x, x ∈ s5SortItems L ↔ x ∈ L := fun x => by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe]
  have hs0_mem : (s5SortItems L)[0]'hpos ∈ L := (hmem_L _).mp (List.getElem_mem hpos)
  have hle1 : ((s5SortItems L)[0]'hpos).deg ≤ (L.head hne).deg := by
    rcases list_head_rel_of_pairwise hdeg_pw hne hs0_mem with heq | hrel
    · rw [heq]
    · exact hrel
  have hge_all : ∀ x ∈ L, ((s5SortItems L)[0]'hpos).deg ≥ x.deg ∧
      (x.deg = ((s5SortItems L)[0]'hpos).deg → x.dF ≤ ((s5SortItems L)[0]'hpos).dF) := fun x hx => by
    have hx' : x ∈ s5SortItems L := (hmem_L x).mpr hx
    rcases list_head_rel_of_pairwise hlex (List.ne_nil_of_length_pos hpos) hx' with heq | hrel
    · rw [List.head_eq_getElem] at heq; rw [heq]; exact ⟨le_rfl, fun _ => le_rfl⟩
    · rw [List.head_eq_getElem] at hrel
      rcases hrel with hgt | ⟨heq, hle⟩
      · exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨by omega, fun _ => by omega⟩
  have hhd_deg : ((s5SortItems L)[0]'hpos).deg = (L.head hne).deg :=
    le_antisymm hle1 (hge_all _ (List.head_mem hne)).1
  have hfold_props : ∀ (xs : List (ℕ × ℕ)) (init d0 : ℕ),
      init ≤ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init ∧
      (∀ x ∈ xs, x.1 = d0 → x.2 ≤ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init) ∧
      (xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init = init ∨
        ∃ x ∈ xs, x.1 = d0 ∧ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init = x.2) := by
    intro xs; induction xs with
    | nil => intro init d0; exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
    | cons a r ih =>
      intro init d0
      simp only [List.foldl_cons]
      by_cases ha : a.1 = d0
      · rw [if_pos ha]
        rcases ih (max init a.2) d0 with ⟨h1, h2, h3⟩
        refine ⟨le_trans (le_max_left _ _) h1, fun x hx hx0 => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxr
          · exact le_trans (le_max_right _ _) h1
          · exact h2 x hxr hx0
        · rcases h3 with heq | ⟨x, hxr, hx0, heq⟩
          · rcases le_total init a.2 with hle | hle
            · exact Or.inr ⟨a, by simp, ha, by rw [heq, max_eq_right hle]⟩
            · exact Or.inl (by rw [heq, max_eq_left hle])
          · exact Or.inr ⟨x, by simp [hxr], hx0, heq⟩
      · rw [if_neg ha]
        rcases ih init d0 with ⟨h1, h2, h3⟩
        refine ⟨h1, fun x hx hx0 => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxr
          · exact absurd hx0 ha
          · exact h2 x hxr hx0
        · rcases h3 with heq | ⟨x, hxr, hx0, heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨x, by simp [hxr], hx0, heq⟩
  have hu0_eq : ((s5SortItems L)[0]'hpos).dF =
      (L.map (fun it => (it.deg, it.dF))).foldl (fun m x => if x.1 = (L.head hne).deg then max m x.2 else m) 0 := by
    rcases hfold_props (L.map (fun it => (it.deg, it.dF))) 0 (L.head hne).deg with ⟨_, hge_f, hmem_f⟩
    apply le_antisymm
    · exact hge_f _ (List.mem_map_of_mem hs0_mem) hhd_deg
    · rcases hmem_f with h0 | ⟨p, hp, hp0, hfeq⟩
      · rw [h0]; exact Nat.zero_le _
      · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        rw [hfeq]; exact (hge_all x hx).2 (hp0.trans hhd_deg.symm)
  exact ⟨hlen, hms, hlex, hms_sum S5Item.deg, hms_sum S5Item.dF, hms_sum S5Item.ds,
    hms_map (fun it => it.deg + it.dbw), hms_map (fun it => it.deg + it.dbc),
    hms_sumM S5Item.bExt, hms_sumM S5Item.cExt, hhd_deg, hu0_eq⟩

private lemma s5_desc_branch_facts {d : ℕ} {m : Multiset ℕ} {L : List ℕ}
    (hm : Branch d m) (hL_ms : (L : Multiset ℕ) = m.filter (2 ≤ ·)) :
    L.length = (m.filter (2 ≤ ·)).card ∧
    (∀ x ∈ L, 2 ≤ x) ∧
    m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 ∧
    L.sum + m.count 1 = d ∧
    m.card = L.length + m.count 1 := by
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (by rw [← hL_ms]; exact Multiset.mem_coe.mpr hx)).2
  have hm_split : m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 := by
    rw [hL_ms]; apply Multiset.ext.mpr; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : 2 ≤ k
      · simp [hk2, Ne.symm hk1]
      · simp [hk2, Ne.symm hk1]; intro hkm; have := hm.1 k hkm; omega
  have hsum := congrArg Multiset.sum hm_split
  rw [hm.2.1, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  have hcard := congrArg Multiset.card hm_split
  rw [Multiset.card_add, Multiset.coe_card, Multiset.card_replicate] at hcard
  exact ⟨by have := congrArg Multiset.card hL_ms; simpa using this, hL_ge2, hm_split, hsum.symm, hcard⟩

private lemma s5_stage1_setup {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card) (hrc : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3)
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·)) :
    let M := bL.length
    let st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
    let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
    ∃ (b1 c_in : List S5Item) (co1 : List ℕ) (b₁_fin sr1 : ℕ),
      3 ≤ M ∧
      b1.length = M ∧ c_in.length = M ∧
      c_in.map S5Item.deg = cL.take M ∧
      List.Pairwise s5LexItems b1 ∧ (∀ it ∈ b1, it.valid true) ∧
      (∀ hne : b1 ≠ [], 3 ≤ (b1.head hne).deg) ∧
      List.Pairwise s5LexItems c_in ∧ (∀ it ∈ c_in, it.valid false ∧ it.ops = []) ∧
      (∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg) ∧
      (∀ h2 : 1 < c_in.length, 4 ≤ (c_in[0]'(by omega)).deg ∨ 3 ≤ (c_in[1]'h2).deg) ∧
      List.Pairwise (· ≥ ·) co1 ∧
      (∀ y ∈ co1, 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg) ∧
      1 ≤ b₁_fin ∧ 1 ≤ c.count 1 ∧
      (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + co1.length + c.count 1 ∧
      (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + co1.sum + c.count 1 ∧
      p + q + t = (2 * M + 1) + s5ItemsDF b1 + b₁_fin + c.count 1 + co1.length ∧
      d = p + q + t + sr1 + s5ItemsDS b1 ∧
      s5ItemsDF c_in = 0 ∧ s5ItemsDS c_in = 0 ∧
      (∀ it ∈ b1, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧
        ∀ z ∈ c_in, s5OpDF op ≤ z.deg - 1) ∧
      (∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨
        ∀ hne : c_in ≠ [], 2 * it.dF ≤ s5ItemsDF b1 + ((c_in.getLast hne).deg - 1)) ∧
      sr1 + 3 ≤ M + co1.length + c.count 1 ∧
      ((∀ hne : c_in ≠ [], (c_in.getLast hne).deg ≤ 3) → sr1 + 3 ≤ M + b₁_fin) ∧
      (co1 = [] ∨ sr1 = 0 ∨
        ∀ hne : b1 ≠ [],
          ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
          (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
          ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
          (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF)) ∧
      st.2.1 = sr1 ∧ st.2.2 = co1.length ∧
      (∀ z, z ∈ st.1 ↔ ∃ it ∈ b1, z = (it.deg, it.dF)) ∧
      (∀ hne : b1 ≠ [], (b1.head hne).dF = u0) ∧
      ((∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr1 + s5ItemsDS b1 + s5ItemsDS c_in) 1 ∧
        fullCycleType y = s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + Multiset.replicate b₁_fin 1 ∧
        fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + (co1 : Multiset ℕ) + Multiset.replicate (c.count 1) 1 ∧
        x * y * z = 1 ∧ Transitive x y z) →
       ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) := by
  intro M st u0
  rcases s5_desc_branch_facts hb hbL_ms with ⟨hbL_len, hbL_ge2, hb_split, hbL_sum, hb_card⟩
  rcases s5_desc_branch_facts hc hcL_ms with ⟨hcL_len, hcL_ge2, hc_split, hcL_sum, hc_card⟩
  have hM3 : 3 ≤ M := by dsimp only [M]; rw [hbL_len]; exact hbr3
  have hMcL : M ≤ cL.length := by dsimp only [M]; rw [hbL_len, hcL_len]; exact hrc
  set b₁ := b.count 1
  set c₁ := c.count 1
  have hb1 : 1 ≤ b₁ := Multiset.count_pos.mpr h1b
  have hc1 : 1 ≤ c₁ := Multiset.count_pos.mpr h1c
  have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
  let c_in_nat := cL.take M
  let co_init := cL.drop M
  have hc_sp_list : c_in_nat ++ co_init = cL := List.take_append_drop M cL
  have hc_in_len : c_in_nat.length = M := by simp [c_in_nat, hMcL]
  have hc_in_pw : List.Pairwise (· ≥ ·) c_in_nat := by
    have := hcL_pw; rw [← hc_sp_list] at this; exact (List.pairwise_append.mp this).1
  have hco_pw : List.Pairwise (· ≥ ·) co_init := by
    have := hcL_pw; rw [← hc_sp_list] at this; exact (List.pairwise_append.mp this).2.1
  let Y_top := c_in_nat[M - 1]'(by clear * - hM3 hc_in_len; omega)
  have hc_in_geY : ∀ y ∈ c_in_nat, Y_top ≤ y := fun y hy => by
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1
    · subst he; exact le_rfl
    · exact list_pairwise_ge_getElem hc_in_pw (i := i) (j := M - 1)
        (by clear * - hi he hc_in_len; omega) (by clear * - hM3 hc_in_len; omega)
  have hco_bd : ∀ y ∈ co_init, 2 ≤ y ∧ y ≤ Y_top := fun y hy => by
    have hy_in : y ∈ cL := by rw [← hc_sp_list]; exact List.mem_append_right _ hy
    refine ⟨hcL_ge2 y hy_in, ?_⟩
    have hpw_app := (List.pairwise_append.mp (hc_sp_list.symm ▸ hcL_pw)).2.2
    exact hpw_app Y_top (List.getElem_mem _) y hy
  have hcin_lb : M * Y_top ≤ c_in_nat.sum := by
    simpa [hc_in_len] using list_length_mul_le_sum (L := c_in_nat) (a := Y_top) hc_in_geY
  have hc_sum_sp : cL.sum = c_in_nat.sum + co_init.sum := by rw [← hc_sp_list, List.sum_append]
  have hc_len_sp : cL.length = M + co_init.length := by
    have := congrArg List.length hc_sp_list; rw [List.length_append, hc_in_len] at this; exact this.symm
  have hsum1_init : bL.sum = (2 * M + 1) + s + co_init.length + c₁ := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hbL_sum; dsimp only [M] at hc_len_sp ⊢; omega
  have hsum2_init : bL.sum + b₁ = c_in_nat.sum + co_init.sum + c₁ := by
    clear * - hbL_sum hcL_sum hc_sum_sp; omega
  have hsum_f_init : p + q + t = (2 * M + 1) + b₁ + c₁ + co_init.length := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hdA; dsimp only [M] at hc_len_sp ⊢; omega
  have hsrb_init : s + 3 ≤ M + b₁ := by clear * - hab ha_card hb_card; dsimp only [M]; omega
  have hsrc_init : s + 3 ≤ M + co_init.length + c₁ := by clear * - hac ha_card hc_card hc_len_sp; omega
  have hbL0_ge3 : 3 ≤ bL[0]'(by clear * - hM3; exact Nat.lt_of_lt_of_le (by omega) hM3) := by
    rcases hb_ge3 with ⟨x, hx, hx3⟩
    have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx3; omega⟩)
    rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
    cases i with | zero => exact hx3 | succ m =>
      exact le_trans hx3 (list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
  have hc_in_nu3 : 4 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) ∨
      3 ≤ c_in_nat[1]'(by clear * - hM3 hc_in_len; omega) := by
    have h0 : c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = cL[0]'(by clear * - hM3 hMcL; omega) := by simp [c_in_nat]
    have h1 : c_in_nat[1]'(by clear * - hM3 hc_in_len; omega) = cL[1]'(by clear * - hM3 hMcL; omega) := by simp [c_in_nat]
    rw [h0, h1]
    rcases hc_nu3 with ⟨y, hy, hy4⟩ | h3
    · left
      have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      cases i with | zero => exact hy4 | succ m =>
        exact le_trans hy4 (list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
    · right
      have hcnt : 2 ≤ cL.count 3 := by
        have h1' : (cL : Multiset ℕ).count 3 = cL.count 3 := Multiset.coe_count 3 cL
        rw [← h1', hcL_ms, Multiset.count_filter]; simp [h3]
      by_contra hlt
      have hdrop_lt : ∀ z ∈ cL.drop 1, z < 3 := fun z hz => by
        rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        cases j with
        | zero => simpa using hlt
        | succ m =>
          have hle := list_pairwise_ge_getElem hcL_pw (i := 1) (j := 1 + (m + 1)) (by omega)
            (by rw [List.length_drop] at hj; omega)
          omega
      have hcl_ne : cL ≠ [] := by intro h; rw [h] at hMcL; simp at hMcL; omega
      have hcnt_d : cL.tail.count 3 = 0 := by
        rw [← List.drop_one, List.count_eq_zero]; intro hm; exact absurd (hdrop_lt 3 hm) (by omega)
      have hsp : cL.count 3 = (cL.head hcl_ne :: cL.tail).count 3 := by rw [List.cons_head_tail hcl_ne]
      rw [hsp, List.count_cons, hcnt_d] at hcnt
      split_ifs at hcnt <;> omega
  have hc_in0_ge3 : 3 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
    rcases hc_in_nu3 with h4 | h3
    · omega
    · exact le_trans h3 (list_pairwise_ge_getElem hc_in_pw (i := 0) (j := 1) (by omega) (by clear * - hM3 hc_in_len; omega))
  let b_s1_init : List (ℕ × List (ℕ × ℕ)) := bL.map (fun x => (x, []))
  have hbs1_len : b_s1_init.length = M := by simp [b_s1_init, M]
  have hbs1_pw : List.Pairwise s5LexStage1 b_s1_init := by
    dsimp only [b_s1_init]; rw [List.pairwise_map]
    exact hbL_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, attDF]; omega)
  have hbs1_map1 : b_s1_init.map Prod.fst = bL := by simp [b_s1_init, Function.comp_def]
  have hbs1_zero_att : ∀ it ∈ b_s1_init, it.2 = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, _, rfl⟩; rfl
  rcases s5_attach_first_loop_sim co_init.length (M := M) (c₁ := c₁) (Y_top := Y_top) (c_in_sum := c_in_nat.sum)
      b_s1_init co_init b₁ s rfl hM3 hc1 hbs1_len hbs1_pw
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hbL_ge2 x hx, fun _ hp => by simp at hp⟩)
      (fun hne => by rw [List.head_eq_getElem hne]; simp only [b_s1_init, List.getElem_map]; exact hbL0_ge3)
      hco_pw hco_bd hcin_lb (by rw [hbs1_map1]; exact hsum1_init) (by rw [hbs1_map1]; exact hsum2_init)
      (fun _ => Or.inr hsrb_init) hsrc_init (fun _ => hsrb_init)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF])) with
    ⟨b_fin_raw, co1, b₁_fin, sr1, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, _, hf_src, hf_Y3, hf_att, hf_d2, _, hf_b1pos, hf_term, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by
    simp [b_s1_init, attDF]
  have hst_eq : st = (b_fin_raw.map (fun r => (r.1, attDF r.2)), sr1, co1.length) := by
    dsimp only [st]; change co_init.foldl stage1Step (bL.map (·, 0), s, 0) = _
    rw [← hmap_init]; exact hf_fold
  let c_in : List S5Item := c_in_nat.map (fun x => ⟨x, []⟩)
  let b1_unsort : List S5Item := b_fin_raw.map s5S1ToItem
  let b1 : List S5Item := s5SortItems b1_unsort
  have hcin_len : c_in.length = M := by simp [c_in, hc_in_len]
  have hcin_deg : c_in.map S5Item.deg = c_in_nat := by simp [c_in, Function.comp_def]
  have hcin_lex : List.Pairwise s5LexItems c_in := by
    dsimp only [c_in]; rw [List.pairwise_map]
    exact hc_in_pw.imp (fun {x y} h => by dsimp only [s5LexItems, S5Item.dF, s5OpsDF]; omega)
  have hcin_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
    have hx_in : x ∈ cL := by rw [← hc_sp_list]; exact List.mem_append_left _ hx
    exact ⟨⟨hcL_ge2 x hx_in, trivial⟩, rfl⟩
  have hcin_hd : ∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg := fun hne => by
    rw [List.head_eq_getElem hne]; simp only [c_in, List.getElem_map]; exact hc_in0_ge3
  have hcin_last : ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = Y_top := fun hne => by
    rw [List.getLast_eq_getElem hne]; simp only [c_in, List.getElem_map, Y_top, hcin_len]
  have hcin_df0 : s5ItemsDF c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hcin_all it hit).2, s5OpsDF])
  have hcin_ds0 : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hcin_all it hit).2, s5OpsDS])
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hcin_cms : s5ItemsCMs c_in = (c_in_nat : Multiset ℕ) := by
    dsimp only [s5ItemsCMs, c_in]; rw [List.map_map]; congr 1
    simp [Function.comp_def, S5Item.dbc, s5OpsDBC]
  have hbf_raw_ne : b_fin_raw ≠ [] := by intro h; rw [h] at hf_len; simp at hf_len; omega
  have hb1u_ne : b1_unsort ≠ [] := by simp [b1_unsort, hbf_raw_ne]
  have hb1u_deg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b1_unsort := by
    dsimp only [b1_unsort]; rw [List.pairwise_map]
    exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, s5S1ToItem] at h ⊢; omega)
  rcases s5S1ToItems_agg b_fin_raw with ⟨hb1u_len, hb1u_deg, hb1u_df, hb1u_ds, hb1u_wms, hb1u_bext, hb1u_cext⟩
  rcases s5SortItems_agg_and_u0 b1_unsort hb1u_ne hb1u_deg_pw with
    ⟨hb1_len_u, hb1_ms_u, hb1_lex, hb1_dsum, hb1_df, hb1_ds, hb1_wms, _, hb1_bext, hb1_cext, hb1_hd_deg, hb1_hd_u0⟩
  have hb1_len : b1.length = M := by dsimp only [b1]; rw [hb1_len_u, hb1u_len, hf_len]
  have hb1_mem : ∀ it, it ∈ b1 ↔ ∃ raw ∈ b_fin_raw, it = s5S1ToItem raw := fun it => by
    dsimp only [b1]; rw [← Multiset.mem_coe, hb1_ms_u, Multiset.mem_coe]
    simp only [b1_unsort, List.mem_map, eq_comm]
  have hb1_all : ∀ it ∈ b1, it.valid true := fun it hit => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; exact (s5S1ToItem_props r).2.2.1.mpr (hf_all r hr)
  have hb1u_hd_eq : b1_unsort.head hb1u_ne = s5S1ToItem (b_fin_raw.head hbf_raw_ne) := by
    dsimp only [b1_unsort]; exact List.head_map hb1u_ne
  have hb1_hd_deg_raw : ∀ hne : b1 ≠ [], (b1.head hne).deg = (b_fin_raw.head hbf_raw_ne).1 := fun hne => by
    rw [List.head_eq_getElem hne]
    simpa [b1, hb1u_hd_eq, (s5S1ToItem_props _).1] using hb1_hd_deg
  have hb1_hd : ∀ hne : b1 ≠ [], 3 ≤ (b1.head hne).deg := fun hne => by
    rw [hb1_hd_deg_raw hne]; exact hf_hd hbf_raw_ne
  have hinit_b : (b_s1_init.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ) := by
    dsimp only [b_s1_init]; rw [List.map_map]; congr 1; simp [Function.comp_def, attB]
  have hinit_b1 : (b_s1_init.map (fun it => attB1 it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attB1])
  have hinit_s : (b_s1_init.map (fun it => attS it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attS])
  have hinit_c : (b_s1_init.map (fun it => attC it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attC])
  have hsr_ds_eq : sr1 + s5ItemsDS b1 = s := by
    rw [hb1_ds, hb1u_ds]; rw [hinit_s, add_zero] at hf_s; exact hf_s
  have hb_ms_back : s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + Multiset.replicate b₁_fin 1 = b := by
    rw [hb1_wms, hb1_bext, hb1u_wms, hb1u_bext, hcin_bext0, add_zero, hf_b, hinit_b, hb_split]
    rw [add_assoc, ← Multiset.replicate_add]
    have hb1_eq : (b_fin_raw.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1; omega
    rw [hb1_eq]
  have hc_ms_back : s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + (co1 : Multiset ℕ) + Multiset.replicate c₁ 1 = c := by
    rw [hcin_cms, hb1_cext, hb1u_cext, hcin_cext0, add_zero, hc_split, ← hc_sp_list, ← Multiset.coe_add]
    have hco_eq : (b_fin_raw.map (fun it => attC it.2)).sum + (co1 : Multiset ℕ) = (co_init : Multiset ℕ) := by
      rw [hinit_c, add_zero] at hf_c; rw [add_comm]; exact hf_c
    rw [add_assoc (c_in_nat : Multiset ℕ), hco_eq]
  have hsum1_1 : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + co1.length + c₁ := by
    rw [hb1_dsum, hb1u_deg]; exact hf_s1
  have hsum2_1 : (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + co1.sum + c₁ := by
    rw [hb1_dsum, hb1u_deg, hcin_deg]; exact hf_s2
  have hdf_b1_eq : s5ItemsDF b1 + b₁_fin + co1.length = b₁ + co_init.length := by
    have haux_df : ∀ L : List (ℕ × ℕ), attValid L → attDF L = attB1 L + L.length := fun L hL => by
      induction L with | nil => simp [attDF, attB1] | cons p r ihr =>
        have hp := hL p (by simp); have hr := ihr (fun q hq => hL q (by simp [hq]))
        simp only [attDF, attB1, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢; clear * - hp hr; omega
    have hsum_df : (b_fin_raw.map (fun it => attDF it.2)).sum =
        (b_fin_raw.map (fun it => attB1 it.2)).sum + (b_fin_raw.map (fun it => it.2.length)).sum := by
      have h1 : ∀ it ∈ b_fin_raw, attDF it.2 = attB1 it.2 + it.2.length := fun it hit => haux_df it.2 (hf_all it hit).2
      clear * - h1; induction b_fin_raw with | nil => simp | cons a r ih =>
        have ha := h1 a (by simp); have hr := ih (fun x hx => h1 x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons]; clear * - ha hr; omega
    have hcard_c : co1.length + (b_fin_raw.map (fun it => it.2.length)).sum = co_init.length := by
      have h1 := congrArg Multiset.card hf_c
      rw [hinit_c, add_zero, Multiset.card_add, Multiset.coe_card, Multiset.coe_card] at h1
      have h2 : ((b_fin_raw.map (fun it => attC it.2)).sum).card = (b_fin_raw.map (fun it => it.2.length)).sum := by
        clear * - ; induction b_fin_raw with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      rw [h2] at h1; exact h1
    rw [hb1_df, hb1u_df, hsum_df]; rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1 hcard_c; omega
  have hsum_f_1 : p + q + t = (2 * M + 1) + s5ItemsDF b1 + b₁_fin + c₁ + co1.length := by
    clear * - hsum_f_init hdf_b1_eq; omega
  have hd_1 : d = p + q + t + sr1 + s5ItemsDS b1 := by clear * - hdA hsr_ds_eq; omega
  have hcin_geY_item : ∀ z ∈ c_in, Y_top ≤ z.deg := fun z hz => by
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hc_in_geY x hx
  have hops_bd : ∀ it ∈ b1, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ ∀ z ∈ c_in, s5OpDF op ≤ z.deg - 1 := fun it hit op hop => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hop with ⟨pr, hpr, rfl⟩
    have hval := (hf_all r hr).2 pr hpr
    have hle := (hf_att r hr pr hpr).1
    refine ⟨by simp only [s5OpDF]; omega, fun z hz => ?_⟩
    have hzY := hcin_geY_item z hz
    simp only [s5OpDF]; omega
  have hdeg2_Y : ∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨
      ∀ hne : c_in ≠ [], 2 * it.dF ≤ s5ItemsDF b1 + ((c_in.getLast hne).deg - 1) := fun it hit hd2 => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    have hr1 : r.1 = 2 := hd2
    rcases hf_d2 r hr hr1 with h0 | ⟨pr, hpr, h2le⟩
    · left; rw [(s5S1ToItem_props r).2.2.2.1]; exact h0
    · right; intro hne
      have hval := (hf_all r hr).2 pr hpr
      have hle := (hf_att r hr pr hpr).1
      rw [(s5S1ToItem_props r).2.2.2.1, hb1_df, hb1u_df, hcin_last hne]
      omega
  have hstop_cond : co1 = [] ∨ sr1 = 0 ∨
      ∀ hne : b1 ≠ [],
        ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
        (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
        ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
        (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF) := by
    rcases hf_term with hnil | h0 | hstop
    · exact Or.inl hnil
    · exact Or.inr (Or.inl h0)
    · right; right; intro hne
      have hhd_deg := hb1_hd_deg_raw hne
      have hterm := hstop hbf_raw_ne
      rcases hterm with h3 | ⟨h4, htl3, hpos, hdom⟩
      · have hb1_le3 : ∀ z ∈ b1, z.deg ≤ 3 := fun z hz => by
          rcases (hb1_mem z).mp hz with ⟨r, hr, rfl⟩
          rw [(s5S1ToItem_props r).1]
          rcases list_head_rel_of_pairwise hf_pw hbf_raw_ne hr with heq | hrel
          · rw [heq, h3]
          · dsimp only [s5LexStage1] at hrel; omega
        refine ⟨Or.inl (by rw [hhd_deg, h3]), fun z hz => hb1_le3 z (List.mem_of_mem_tail hz),
          fun h => by omega, fun z hz hz3 => ?_⟩
        rcases List.exists_cons_of_ne_nil hne with ⟨a, tl, hb1eq⟩
        have hb1_lex' : List.Pairwise s5LexItems b1 := hb1_lex
        rw [hb1eq] at hb1_lex' hz
        have hrel := (List.pairwise_cons.mp hb1_lex').1 z hz
        simp only [hb1eq, List.head_cons] at hhd_deg ⊢
        dsimp only [s5LexItems] at hrel; omega
      · have huniq4 : ∀ r ∈ b_fin_raw, r.1 = 4 → r = b_fin_raw.head hbf_raw_ne := fun r hr hr4 => by
          rcases List.exists_cons_of_ne_nil hbf_raw_ne with ⟨a, tl, hbeq⟩
          have hhd_a : b_fin_raw.head hbf_raw_ne = a := by simp [hbeq]
          rw [hhd_a]; rw [hbeq] at hr htl3; rcases List.mem_cons.mp hr with rfl | hmem
          · rfl
          · have := htl3 r hmem; omega
        have hhd_eq_raw : b1.head hne = s5S1ToItem (b_fin_raw.head hbf_raw_ne) := by
          rcases (hb1_mem (b1.head hne)).mp (List.head_mem hne) with ⟨r, hr, heq⟩
          have hr4 : r.1 = 4 := by rw [← (s5S1ToItem_props r).1, ← heq, hhd_deg, h4]
          rw [heq, huniq4 r hr hr4]
        have htl_mem_raw : ∀ z ∈ b1.tail, ∃ r ∈ b_fin_raw.tail, z = s5S1ToItem r := fun z hz => by
          have hms : (b1.tail : Multiset S5Item) = (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by
            have h1 : (b1.head hne) ::ₘ (b1.tail : Multiset S5Item) = (b1 : Multiset S5Item) := by
              simpa only [Multiset.cons_coe] using congrArg ((↑) : List S5Item → Multiset S5Item) (List.cons_head_tail hne)
            have h2 : s5S1ToItem (b_fin_raw.head hbf_raw_ne) ::ₘ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) =
                (b1_unsort : Multiset S5Item) := by
              have hcons : s5S1ToItem (b_fin_raw.head hbf_raw_ne) :: b_fin_raw.tail.map s5S1ToItem = b1_unsort := by
                dsimp only [b1_unsort]; rw [← List.map_cons, List.cons_head_tail hbf_raw_ne]
              simpa only [Multiset.cons_coe] using congrArg ((↑) : List S5Item → Multiset S5Item) hcons
            rw [← hhd_eq_raw] at h2
            have h3 : (b1.head hne) ::ₘ (b1.tail : Multiset S5Item) =
                (b1.head hne) ::ₘ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by
              rw [h1, hb1_ms_u, h2]
            exact (Multiset.cons_inj_right _).mp h3
          have hm : z ∈ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by rw [← hms]; exact Multiset.mem_coe.mpr hz
          rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨r, hr, rfl⟩
          exact ⟨r, hr, rfl⟩
        refine ⟨Or.inr (by rw [hhd_deg, h4]),
          fun z hz => by rcases htl_mem_raw z hz with ⟨r, hr, rfl⟩; rw [(s5S1ToItem_props r).1]; exact htl3 r hr,
          fun _ => by rw [hhd_eq_raw, (s5S1ToItem_props _).2.2.2.1]; exact hpos,
          fun z hz hz3 => by
            rcases htl_mem_raw z hz with ⟨r, hr, rfl⟩
            rw [hhd_eq_raw, (s5S1ToItem_props r).2.2.2.1, (s5S1ToItem_props (b_fin_raw.head hbf_raw_ne)).2.2.2.1]
            exact hdom r hr hz3⟩
  have hst1_eq : st.1 = b1_unsort.map (fun it => (it.deg, it.dF)) := by
    rw [hst_eq]; dsimp only [b1_unsort]; rw [List.map_map]
    exact List.map_congr_left (fun r _ => by simp only [Function.comp_apply, (s5S1ToItem_props r).1, (s5S1ToItem_props r).2.2.2.1])
  have hst1_mem : ∀ z, z ∈ st.1 ↔ ∃ it ∈ b1, z = (it.deg, it.dF) := fun z => by
    rw [hst1_eq, List.mem_map]; constructor
    · rintro ⟨it, hit, rfl⟩
      exact ⟨it, Multiset.mem_coe.mp (hb1_ms_u.symm ▸ Multiset.mem_coe.mpr hit), rfl⟩
    · rintro ⟨it, hit, rfl⟩
      exact ⟨it, Multiset.mem_coe.mp (hb1_ms_u ▸ Multiset.mem_coe.mpr hit), rfl⟩
  have hu0_eq : ∀ hne : b1 ≠ [], (b1.head hne).dF = u0 := fun hne => by
    rw [List.head_eq_getElem hne]
    have hhd_d : (st.1.headD (3, 0)).1 = (b1_unsort.head hb1u_ne).deg := by
      rw [hst1_eq]
      rcases List.exists_cons_of_ne_nil hb1u_ne with ⟨a, r, hbu⟩
      simp [hbu]
    dsimp only [u0]; rw [hhd_d, hst1_eq]; exact hb1_hd_u0
  refine ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, hcin_deg, hb1_lex, hb1_all, hb1_hd,
    hcin_lex, hcin_all, hcin_hd, fun h2 => by simpa [c_in] using hc_in_nu3,
    hcf_pw, fun y hy => ⟨(hcf_bd y hy).1, fun z hz => le_trans (hcf_bd y hy).2 (hcin_geY_item z hz)⟩,
    hf_b1pos hb1, hc1, hsum1_1, hsum2_1, hsum_f_1, hd_1, hcin_df0, hcin_ds0,
    hops_bd, hdeg2_Y, hf_src, fun hY => hf_Y3 (by
      have hne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
      have := hY hne; rw [hcin_last hne] at this; exact this),
    hstop_cond, by rw [hst_eq], by rw [hst_eq], hst1_mem, hu0_eq, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hcin_ds0, add_zero, hsr_ds_eq] at hx
  rw [hx, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]

private lemma h3_r1_h1_r1_h2_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 _ hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1
  rcases s5_stage1_setup hb hc heuler hab hac ha_eq hdA hbr3 hrc h1b h1c hb_ge3 hc_nu3
      hbL_pw hbL_ms hcL_pw hcL_ms with
    ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, _, hb1_lex, hb1_all, hb1_hd,
     hcin_lex, hcin_all, hcin_hd, hcin_nu3, hcopw, hco_bd, hb1_pos, hc1, hsum1, hsum2, hsum_f, hd1,
     _, hcin_ds0, hops_bd, hdeg2_Y, _, _, _, hst_sr, hst_co, hst_mem, hu0_eq, hwrap⟩
  dsimp only at hcond hst_sr hst_co hst_mem hu0_eq
  change let st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
    let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
    0 < st.2.2 ∧ st.2.1 = 0 ∧ bL.length ≤ t ∧ bL.length ≤ p + q - 2 ∧ ∀ z ∈ st.1, z.2 ≤ u0 at hcond
  rcases hcond with ⟨hco_pos_st, hsr0_st, hMt, hMpq, hdom_st⟩
  have hsr1_0 : sr1 = 0 := by rw [← hst_sr]; exact hsr0_st
  subst hsr1_0
  have hco_ne : co1 ≠ [] := by intro h; rw [h] at hst_co; simp at hst_co; omega
  have hcl1 : 1 ≤ co1.length := List.length_pos_of_ne_nil hco_ne
  have hb1_ne : b1 ≠ [] := by intro h; rw [h] at hb1_len; simp at hb1_len; omega
  have hcin_ne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
  have hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b1 :=
    hb1_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in :=
    hcin_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hb0 : 3 ≤ (b1[0]'(by omega)).deg := by simpa [List.head_eq_getElem hb1_ne] using hb1_hd hb1_ne
  have hc0 : 3 ≤ (c_in[0]'(by omega)).deg := by simpa [List.head_eq_getElem hcin_ne] using hcin_hd hcin_ne
  let M := bL.length
  let Y := (c_in[M - 1]'(by omega)).deg
  let Y_co := co1[0]'(by omega)
  have hY2 : 2 ≤ Y := (hcin_all _ (List.getElem_mem (by omega))).1.1
  have hYco_mem : Y_co ∈ co1 := List.getElem_mem (by omega)
  have hYco2 : 2 ≤ Y_co := (hco_bd Y_co hYco_mem).1
  have hYco_le : Y_co ≤ Y := (hco_bd Y_co hYco_mem).2 _ (List.getElem_mem (by omega))
  have hc_ge_Y : ∀ z ∈ c_in, Y ≤ z.deg := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
    by_cases hje : j = M - 1
    · subst hje; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hcpw j (M - 1) hj (by omega) (by omega)
  have hco_bd' : ∀ y ∈ co1, 2 ≤ y ∧ y ≤ Y_co := fun y hy => by
    refine ⟨(hco_bd y hy).1, ?_⟩
    cases hco : co1 with
    | nil => exact (hco_ne hco).elim
    | cons a r =>
      rw [hco] at hy hcopw; rcases List.mem_cons.mp hy with rfl | hr
      · simp [Y_co, hco]
      · simpa [Y_co, hco] using (List.pairwise_cons.mp hcopw).1 y hr
  have hsum1' : (b1.map S5Item.deg).sum = (2 * M + 1) + co1.length + c.count 1 := by
    simpa [M] using hsum1
  have hd1' : d = p + q + t + s5ItemsDS b1 := by simpa using hd1
  have hops_bd' : ∀ it ∈ b1, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ max 1 (Y - 1) := fun it hit op hop =>
    ⟨(hops_bd it hit op hop).1, le_trans ((hops_bd it hit op hop).2 _ (List.getElem_mem (by omega))) (le_max_right _ _)⟩
  have hdeg2' : ∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨ 2 * it.dF ≤ s5ItemsDF b1 + (b₁_fin + c.count 1 + 1) := fun it hit hd2 => by
    rcases hdeg2_Y it hit hd2 with h0 | hle
    · exact Or.inl h0
    · right
      have hlast : (c_in.getLast hcin_ne).deg = Y := by
        rw [List.getLast_eq_getElem hcin_ne]; dsimp only [Y]; simp only [hcin_len, M]
      have hle' := hle hcin_ne; rw [hlast] at hle'
      have hY_ub : Y - 1 ≤ b₁_fin + c.count 1 + 1 := by
        by_cases hY3 : 3 ≤ Y
        · have hcin_lb : M * Y ≤ (c_in.map S5Item.deg).sum := by
            have h1 := list_length_mul_le_sum (L := c_in.map S5Item.deg) (a := Y)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hc_ge_Y z hz)
            simpa [hcin_len] using h1
          have hco_lb : 2 * co1.length ≤ co1.sum := by
            have h1 := list_length_mul_le_sum (L := co1) (a := 2) (fun y hy => (hco_bd y hy).1)
            simpa [Nat.mul_comm] using h1
          have h3Y : 3 * (Y - 2) ≤ M * (Y - 2) := Nat.mul_le_mul_right _ hM3
          have hMsub : M * (Y - 2) + 2 * M = M * Y := by
            rw [Nat.mul_comm 2 M, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          clear * - hcin_lb hco_lb hsum1' hsum2 h3Y hMsub hcl1 hc1 hY3; omega
        · clear * - hY2 hY3 hc1; omega
      clear * - hle' hY_ub; omega
  have hb0_dom : ∀ it ∈ b1.tail, it.dF ≤ (b1[0]'(by omega)).dF := fun it hit => by
    have hmem : (it.deg, it.dF) ∈ ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).1 :=
      (hst_mem _).mpr ⟨it, List.mem_of_mem_tail hit, rfl⟩
    have hle := hdom_st _ hmem
    have hu := hu0_eq hb1_ne
    rw [List.head_eq_getElem hb1_ne] at hu
    rw [← hu] at hle; exact hle
  apply hwrap
  rw [hcin_ds0, zero_add, add_zero]
  by_cases hD0 : s5ItemsDF b1 = 0
  · exact s5_originB_D0 hM3 hp2 hpq hq3 hqt hMpq hc1 b1 c_in co1 hb1_len hcin_len hbpw hb1_all hb0
      hcpw hcin_all hc0 hc_ge_Y hcopw (fun y hy => ⟨(hco_bd y hy).1, (hco_bd y hy).2 _ (List.getElem_mem (by omega))⟩)
      hsum1' hsum2 hsum_f hops_bd' hD0 hd1'
  have hDpos : 0 < s5ItemsDF b1 := by omega
  by_cases hm3y3 : M = 3 ∧ Y_co = 3 ∧ c.count 1 = 1 ∧ (c_in.map S5Item.deg).sum = 9
  · rcases hm3y3 with ⟨hM_3, hYco_3, hc1_1, hcs9⟩
    have hc_l3 : c_in.length = 3 := hcin_len.trans hM_3
    have hb_l3 : b1.length = 3 := hb1_len.trans hM_3
    have hMt3 : 3 ≤ t := by change M ≤ t at hMt; omega
    have hY_3 : Y = 3 := by
      have hc_ge3 : 3 ≤ Y := by clear * - hYco_3 hYco_le; omega
      rcases List.length_eq_three.mp hc_l3 with ⟨u, v, w, heq⟩
      have hu := hc_ge_Y u (by rw [heq]; simp); have hv := hc_ge_Y v (by rw [heq]; simp)
      have hw := hc_ge_Y w (by rw [heq]; simp)
      simp [heq] at hcs9; clear * - hu hv hw hcs9 hc_ge3; omega
    have hc_degs : c_in.map S5Item.deg = [3, 3, 3] := by
      rcases List.length_eq_three.mp hc_l3 with ⟨u, v, w, heq⟩
      have hu := hc_ge_Y u (by rw [heq]; simp); have hv := hc_ge_Y v (by rw [heq]; simp)
      have hw := hc_ge_Y w (by rw [heq]; simp)
      rw [heq] at hcs9 ⊢; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcs9 ⊢
      have : u.deg = 3 ∧ v.deg = 3 ∧ w.deg = 3 := by clear * - hu hv hw hY_3 hcs9; omega
      simp [this]
    have hsum1_3 : (b1.map S5Item.deg).sum = 8 + co1.length := by clear * - hsum1' hM_3 hc1_1; omega
    have hsum2_3 : (b1.map S5Item.deg).sum + b₁_fin = 10 + co1.sum := by clear * - hsum2 hcs9 hc1_1; omega
    have hsum_f_3 : p + q + t = 8 + s5ItemsDF b1 + b₁_fin + co1.length := by clear * - hsum_f hM_3 hc1_1; omega
    rw [hc1_1]
    exact s5_originB_M3Y3 hp2 hpq hq3 hqt hMt3 hb1_pos b1 c_in co1 hb_l3 hc_l3
      hbpw hb1_all hb0 hcpw hcin_all hc_degs hco_ne (hYco_3 ▸ hco_bd') (hYco_3 ▸ hYco_mem)
      (by clear * - hsum1_3; omega) (by clear * - hsum2_3; omega) (by clear * - hsum_f_3; omega) hDpos
      (fun it hit op hop => by have := hops_bd' it hit op hop; rw [hY_3] at this; simpa using this)
      (fun it hit h2 => by rcases hdeg2' it hit h2 with h | h; exact Or.inl h; exact Or.inr (by clear * - h hc1_1; omega))
      hd1'
  · exact s5_originB_hub0_dom hM3 hp2 hpq hq3 hqt hMt hMpq hb1_pos hc1 hY2 hYco2 hYco_le
      b1 c_in co1 hb1_len hcin_len hb1_all hb0
      (fun it hit => by
        rcases List.exists_cons_of_ne_nil hb1_ne with ⟨u, us, hb⟩
        have h0 : b1[0]'(by omega) = u := by simp [hb]
        rw [h0]; rw [hb] at hbpw hit; exact (List.pairwise_cons.mp hbpw).1 it hit)
      hb0_dom hcpw hcin_all hc_ge_Y (hcin_nu3 (by omega)) hcopw hco_ne hco_bd' hYco_mem
      hsum1' hsum2 hsum_f hDpos hops_bd' hm3y3 hd1'

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2.h3_r1_h1_r1_h2_main
